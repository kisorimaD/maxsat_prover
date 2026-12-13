#include "cert_json.h"
#include "cert_logger.h"
#include "refine.h"
#include "residual_search.h"

#include <iostream>
#include <sstream>
#include <stdexcept>

namespace weighted {
namespace {
constexpr char format[] = "weighted-maxsat-local-proof-v1";
constexpr char baseline_profile[] = "sqrt2-priority-v1";
constexpr char refined_profile[] = "bounded-degree-refinement-v1";

using namespace json;
} // namespace

namespace json {
void choice(std::ostream &out, const TailChoice &value)
{
    if (value.positive)
    {
        out << "{\"degrees\":[" << value.positive << ',' << value.negative
            << "],\"placements\":";
        integers(out, value.placements);
        out << '}';
    }
    else out << "\"empty\"";
}

void expression(std::ostream &out, const Weight &weight)
{
    if (weight.kind == Weight::constant)
        out << "{\"integer\":\"" << weight.value << "\"}";
    else if (weight.kind == Weight::symbol)
        out << "{\"input\":" << weight.parameter << '}';
    else
    {
        const char *op = weight.kind == Weight::sum ? "sum" :
                         weight.kind == Weight::minimum ? "min" : "max";
        out << "{\"" << op << "\":[";
        for (std::size_t i = 0; i < weight.args.size(); ++i)
        {
            if (i) out << ',';
            expression(out, weight.args[i]);
        }
        out << "]}";
    }
}

void formula(std::ostream &out, const Formula &value)
{
    out << "{\"next_id\":" << value.next_id << ",\"clauses\":[";
    for (std::size_t i = 0; i < value.clauses.size(); ++i)
    {
        if (i) out << ',';
        const auto &clause = value.clauses[i];
        out << "{\"id\":" << clause.id << ",\"literals\":";
        integers(out, clause.literals);
        out << ",\"tails\":[";
        for (std::size_t j = 0; j < clause.tails.size(); ++j)
        {
            if (j) out << ',';
            const auto &tail = clause.tails[j];
            out << "{\"id\":" << tail.id << ",\"kind\":\""
                << (tail.nonempty ? "nonempty" : "any") << "\"}";
        }
        out << "],\"weight\":";
        expression(out, clause.weight);
        out << '}';
    }
    out << "]}";
}

} // namespace json

namespace {
void proof(std::ostream &out, const Proof &node)
{
    out << "{\"kind\":\"" << node.kind << "\",\"formula\":";
    formula(out, node.formula);
    if (node.pivot) out << ",\"pivot\":" << node.pivot;
    if (node.kind == "cover")
    {
        out << ",\"variables\":";
        integers(out, node.variables);
    }
    if (node.kind != "call")
    {
        out << ",\"alternatives\":[";
        for (std::size_t i = 0; i < node.alternatives.size(); ++i)
        {
            if (i) out << ',';
            const auto &alt = node.alternatives[i];
            out << "{\"offset\":";
            expression(out, alt.offset);
            out << ",\"decrease\":" << alt.decrease;
            if (node.kind == "cover")
            {
                out << ",\"rows\":";
                integers(out, alt.rows);
            }
            out << ",\"proof\":";
            proof(out, *alt.proof);
            out << '}';
        }
        out << ']';
    }
    out << '}';
}

void coverage(std::ostream &out, const BalancedCoverage &node)
{
    if (!node.inspected_clause)
    {
        out << "{\"kind\":\"strategy\",\"proof\":";
        proof(out, node.proof);
        out << '}';
        return;
    }
    out << "{\"kind\":\"inspect\",\"clause\":" << node.inspected_clause << ",\"children\":[";
    for (std::size_t i = 0; i < node.children.size(); ++i)
    {
        if (i) out << ',';
        const auto &child = node.children[i];
        out << "{\"choice\":";
        choice(out, child.choice);
        out << ",\"coverage\":";
        coverage(out, child);
        out << '}';
    }
    out << "]}";
}

void case_name(std::ostream &out, const TemplateCase &item)
{
    if (item.balanced) out << "(2,2)";
    else
    {
        out << "(2,1) nonunit, y+=" << item.neighbor_positive << ", placements=";
        integers(out, item.placements);
    }
}
} // namespace

int generate_certificate(std::istream &input, std::ostream &log, std::ostream &diagnostics)
{
    std::string target_text, depth_text, inspection_text, extra;
    auto count = [](const std::string &text) { return text.size() == 1 && text[0] >= '0' && text[0] <= '3'; };
    if (!(input >> target_text >> depth_text) || !count(depth_text) ||
        ((input >> inspection_text) && (!count(inspection_text) || (input >> extra))))
        throw std::invalid_argument("expected TARGET DEPTH [INSPECTIONS] (counts 0..3)");
    const auto target = parse_target(target_text);
    const auto depth = static_cast<unsigned>(depth_text[0] - '0');
    const auto inspections = inspection_text.empty() ? 0u : static_cast<unsigned>(inspection_text[0] - '0');

    const auto cases = baseline_cases();
    std::ostringstream records;
    std::size_t unresolved = 0;
    const CostTable analytic(target, 4);
    for (const Vector &vector : {Vector{3, 2}, Vector{4, 1}})
        if (!analytic.accepts(vector))
        {
            diagnostics << "Unresolved strict dispatcher case: ";
            integers(diagnostics, vector);
            diagnostics << '\n';
            ++unresolved;
        }
    for (const auto &item : cases)
    {
        if (item.balanced && inspections)
        {
            auto audit = audit_balanced(target, inspections, depth, diagnostics);
            unresolved += audit.unresolved;
            if (!audit.unresolved)
            {
                records << "{\"family\":\"balanced22\",\"coverage\":";
                coverage(records, audit.coverage);
                records << "}\n";
            }
            continue;
        }
        const CostTable costs(target, item.formula.clauses.size());
        auto strategy = search(item, costs, depth);
        const auto drops = branching_vector(strategy);
        const bool passes = costs.accepts(drops);
        diagnostics << (passes ? "Covered " : "Unresolved ");
        case_name(diagnostics, item);
        diagnostics << ": ";
        integers(diagnostics, drops);
        diagnostics << '\n';
        if (!passes)
        {
            ++unresolved;
            continue;
        }
        records << "{\"family\":\"" << (item.balanced ? "balanced22" : "minority21") << '"';
        if (!item.balanced)
        {
            records << ",\"neighbor_positive\":" << item.neighbor_positive << ",\"placements\":";
            integers(records, item.placements);
        }
        records << ",\"proof\":";
        proof(records, strategy);
        records << "}\n";
    }
    if (unresolved)
    {
        diagnostics << unresolved << " unresolved cases; no certificate emitted\n";
        return 1;
    }
    log << "{\"format\":\"" << format << "\",\"profile\":\""
        << (inspections ? refined_profile : baseline_profile) << "\",\"target\":";
    if (target.sqrt2) log << "\"sqrt2\"";
    else log << "{\"numerator\":" << target.numerator << ",\"denominator\":" << target.denominator << '}';
    log << ",\"case_count\":" << cases.size() << "}\n" << records.str();
    if (!log) throw std::runtime_error("could not write certificate log");
    return 0;
}
} // namespace weighted
