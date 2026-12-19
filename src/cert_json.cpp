#include "cert_json.h"
#include "residual_search.h"

namespace weighted::json {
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

void strategy(std::ostream &out, const Proof &node)
{
    out << "{\"kind\":\"" << node.kind << "\",\"formula\":";
    formula(out, node.formula);
    if (node.pivot) out << ",\"pivot\":" << node.pivot;
    if (node.fold)
    {
        const auto &fold = *node.fold;
        out << R"(,"internal":[)" << fold.block.x << ',' << fold.block.y << R"(],"groups":[)";
        for (std::size_t i = 0; i < fold.groups.size(); ++i)
        {
            if (i) out << ',';
            out << R"({"head":)";
            integers(out, fold.groups[i].head);
            out << R"(,"ids":)";
            integers(out, fold.groups[i].ids);
            out << '}';
        }
        out << ']';
    }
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
            strategy(out, *alt.proof);
            out << '}';
        }
        out << ']';
    }
    out << '}';
}

} // namespace weighted::json
