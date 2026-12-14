#include "block.h"

#include <algorithm>
#include <stdexcept>

namespace weighted {
Block extract_block(const Formula &formula, int x, int y)
{
    if (x <= 0 || y <= 0 || x == y) throw std::invalid_argument("invalid block variables");
    Block result{x, y, {}, {}};
    bool found[2]{};
    for (const auto &clause : formula.clauses)
    {
        BlockRow row{{}, {clause.id, {}, clause.tails, clause.weight}};
        for (int lit : clause.literals)
        {
            if (std::abs(lit) == x || std::abs(lit) == y)
            {
                int i = std::abs(lit) == y;
                if (row.signs[i]) throw std::invalid_argument("unnormalized block");
                row.signs[i] = lit > 0 ? 1 : -1;
                found[i] = true;
            }
            else row.remainder.literals.push_back(lit);
        }
        if (row.signs[0] || row.signs[1]) result.rows.push_back(std::move(row));
    }
    if (!found[0] || !found[1]) throw std::invalid_argument("missing block variable");

    // Compare numeric signs (-,0,+), not ASCII. Break ties by stable clause ID.
    using Variant = std::pair<std::vector<std::array<int, 2>>, std::vector<Id>>;
    Variant best;
    std::map<Id, std::size_t> index;
    for (std::size_t i = 0; i < result.rows.size(); ++i)
        index.emplace(result.rows[i].remainder.id, i);
    if (index.size() != result.rows.size()) throw std::invalid_argument("duplicate block ID");
    for (int i : {0, 1})
        for (int a : {-1, 1})
            for (int b : {-1, 1})
            {
                std::vector<std::pair<std::array<int, 2>, Id>> entries;
                for (const auto &row : result.rows)
                    entries.push_back({{a * row.signs[i], b * row.signs[1-i]}, row.remainder.id});
                std::sort(entries.begin(), entries.end());
                Variant variant;
                for (const auto &[signs, id] : entries)
                {
                    variant.first.push_back(signs);
                    variant.second.push_back(id);
                }
                if (best.first.empty() || variant < best) best = std::move(variant);
            }
    auto rows = std::move(result.rows);
    result.rows.clear();
    for (const auto &signs : best.first)
    {
        if (!result.key.empty()) result.key += ' ';
        for (int sign : signs) result.key += "-0+"[1 + sign];
    }
    for (Id id : best.second) result.rows.push_back(std::move(rows.at(index.at(id))));
    return result;
}

void restore_fold(const Block &block, Assignment &values,
                  const std::map<Id, cpp_int> &weights, const std::map<Id, bool> &tails)
{
    cpp_int best = -1;
    for (int x : {-1, 1})
        for (int y : {-1, 1})
        {
            cpp_int total = 0;
            for (const auto &row : block.rows)
            {
                bool sat = row.signs[0] == x || row.signs[1] == y;
                for (int lit : row.remainder.literals)
                    sat |= values.at(std::abs(lit)) == (lit > 0);
                for (auto tail : row.remainder.tails) sat |= tails.at(tail.id);
                if (sat) total += row.remainder.weight.evaluate(weights);
            }
            if (total > best)
            {
                best = total;
                values[block.x] = x > 0;
                values[block.y] = y > 0;
            }
        }
}
} // namespace weighted
