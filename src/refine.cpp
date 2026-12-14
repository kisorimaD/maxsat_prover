#include "refine.h"
#include "residual_search.h"

#include <array>
#include <optional>
#include <iostream>

namespace weighted {
namespace {
struct Count {
    unsigned visited = 0, covered = 0;
};

unsigned branch_depth(const Proof &proof)
{
    unsigned depth = 0;
    for (const auto &alt : proof.alternatives)
        depth = std::max(depth, branch_depth(*alt.proof));
    return depth + (proof.kind == "branch" || proof.kind == "minority" || proof.kind == "cover");
}

std::optional<std::size_t> choose_tail(const Formula &formula)
{
    std::optional<std::size_t> best;
    for (std::size_t i = 0; i < formula.clauses.size(); ++i)
    {
        const auto &clause = formula.clauses[i];
        if (clause.tails.empty()) continue;
        // Inspect the least exposed x-clause first. All four x-clauses keep
        // their original IDs. Use neighbour-only clauses as a fallback.
        if (!best || (clause.id <= 4 && formula.clauses[*best].id > 4) ||
            ((clause.id <= 4) == (formula.clauses[*best].id <= 4) &&
             clause.literals.size() < formula.clauses[*best].literals.size()))
            best = i;
    }
    return best;
}

using WitnessKey = std::array<unsigned, 4>; // count by (+,-) orientation, plus units

WitnessKey key_for(const Formula &formula)
{
    WitnessKey key{};
    for (const auto &[id, occ] : occurrences(formula))
        if (id != 1)
            ++key[occ.positive.size() == 1 ? 0 : occ.negative.size() == 1 ? 1 : 2];
    for (const auto &c : formula.clauses)
        if (c.literals.size() == 1 && c.tails.empty()) ++key[3];
    return key;
}

struct Witness {
    Formula formula;
    Vector vector;
    unsigned count = 0;
};

class Audit {
    const Target &target;
    unsigned inspections, depth;
    bool folds;
    std::vector<Count> levels;
    std::map<WitnessKey, Witness> unresolved;
    unsigned max_branch_depth = 0;

    BalancedCoverage visit(Formula formula, unsigned level)
    {
        BalancedCoverage result;
        ++levels[level].visited;
        const CostTable costs(target, formula.clauses.size());
        auto proof = search({true, 0, {}, formula}, costs, depth, folds);
        if (costs.accepts(branching_vector(proof)))
        {
            ++levels[level].covered;
            max_branch_depth = std::max(max_branch_depth, branch_depth(proof));
            result.proof = std::move(proof);
            return result;
        }
        auto selected = choose_tail(formula);
        if (level != inspections && selected)
        {
            const auto stats = occurrences(formula);
            int variable = stats.rbegin()->first + 1;
            result.inspected_clause = formula.clauses[*selected].id;
            refine_balanced_tail(formula, *selected, variable,
                                 [&](const TailChoice &choice, Formula child) {
                auto coverage = visit(std::move(child), level + 1);
                coverage.choice = choice;
                result.children.push_back(std::move(coverage));
            });
        }
        else
        {
            auto &witness = unresolved[key_for(formula)];
            if (++witness.count == 1) witness = {std::move(formula), branching_vector(proof), 1};
            result.proof = std::move(proof);
        }
        return result;
    }

public:
    Audit(const Target &target, unsigned inspections, unsigned depth, bool folds)
        : target(target), inspections(inspections), depth(depth), folds(folds), levels(inspections + 1) {}

    BalancedAudit run(std::ostream &report)
    {
        auto coverage = visit(baseline_cases().front().formula, 0);
        for (std::size_t level = 0; level < levels.size(); ++level)
        {
            const auto &count = levels[level];
            report << "inspection=" << level << " visited=" << count.visited
                   << " covered=" << count.covered << " unresolved=" << count.visited - count.covered << '\n';
        }
        report << "max branching depth of covered strategies: " << max_branch_depth << '\n';
        unsigned total = 0;
        for (const auto &[key, witness] : unresolved)
        {
            total += witness.count;
            report << "  degrees (1,2)/(2,1)/(2,2)=" << key[0] << '/' << key[1] << '/' << key[2]
                   << ", known units=" << key[3] << ": " << witness.count << " cases; example";
            for (const auto &clause : witness.formula.clauses)
            {
                report << " (";
                for (int lit : clause.literals) report << lit << ' ';
                if (!clause.tails.empty()) report << '?';
                report << ')';
            }
            report << " -> [";
            for (std::size_t i = 0; i < witness.vector.size(); ++i)
                report << (i ? "," : "") << witness.vector[i];
            report << "]\n";
        }
        report << total << " unresolved balanced leaves\n";
        return {std::move(coverage), total};
    }
};
} // namespace

BalancedAudit audit_balanced(const Target &target, unsigned inspections, unsigned depth,
                             std::ostream &report, bool folds)
{
    return Audit(target, inspections, depth, folds).run(report);
}

} // namespace weighted
