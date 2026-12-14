#pragma once

#include <boost/dynamic_bitset.hpp>
#include <algorithm>
#include <functional>
#include <map>
#include <optional>
#include <stdexcept>
#include <vector>

namespace cover {
using RowSet = boost::dynamic_bitset<>;

template<class Price>
struct Candidate {
    RowSet rows;
    Price price;
    int action;
};

template<class Price>
struct Solution {
    Price price;
    std::vector<int> actions;
};

// Exact overlapping set cover. Only candidates with identical masks are
// coalesced here. Profiles own row semantics and witness reconstruction.
template<class Price>
std::optional<Solution<Price>> minimum(std::size_t n, const std::vector<Candidate<Price>> &choices)
{
    std::map<RowSet, const Candidate<Price> *> cheapest;
    for (const auto &c : choices)
    {
        if (c.rows.size() != n || c.price < Price{})
            throw std::invalid_argument("invalid cover candidate");
        auto &best = cheapest[c.rows];
        if (!best || c.price < best->price) best = &c;
    }
    std::vector<std::vector<const Candidate<Price> *>> by_row(n);
    for (const auto &[rows, c] : cheapest)
        for (auto j = rows.find_first(); j != RowSet::npos; j = rows.find_next(j))
            by_row[j].push_back(c);
    // Legacy Weighted breaks ties by lexicographic lists of row IDs.
    for (auto &row : by_row)
        std::sort(row.begin(), row.end(), [](auto a, auto b) {
            auto i = a->rows.find_first(), j = b->rows.find_first();
            while (i == j && i != RowSet::npos)
            {
                i = a->rows.find_next(i);
                j = b->rows.find_next(j);
            }
            return j != RowSet::npos && (i == RowSet::npos || i < j);
        });
    struct Entry {
        std::optional<Price> price;
        const Candidate<Price> *choice = nullptr;
    };
    std::map<RowSet, Entry> memo;
    std::function<std::optional<Price>(RowSet)> solve = [&](RowSet remaining) -> std::optional<Price> {
        if (remaining.none()) return Price{};
        auto [it, fresh] = memo.try_emplace(remaining);
        auto &best = it->second;
        if (!fresh) return best.price;
        // Every transition removes the first uncovered row.
        for (auto c : by_row[remaining.find_first()])
        {
            if (best.price && !(c->price < *best.price)) continue;
            auto tail = solve(remaining - c->rows);
            if (!tail) continue;
            Price price = c->price + *tail;
            if (!best.price || price < *best.price) best = {price, c};
        }
        return best.price;
    };
    RowSet remaining(n);
    remaining.set();
    auto price = solve(remaining);
    if (!price) return std::nullopt;
    Solution<Price> result{*price, {}};
    while (remaining.any())
    {
        auto c = memo.at(remaining).choice;
        result.actions.push_back(c->action);
        remaining -= c->rows;
    }
    return result;
}
} // namespace cover
