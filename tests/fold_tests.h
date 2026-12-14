#pragma once

#include "residual_search.h"

#include <algorithm>
#include <cassert>
#include <iostream>
#include <random>
#include <sstream>

namespace fold_tests {
using namespace weighted;

inline cpp_int reward(const Formula &formula, const Assignment &values)
{
    cpp_int total = 0;
    for (const auto &c : formula.clauses)
    {
        assert(c.tails.empty());
        for (int lit : c.literals)
            if (values.at(std::abs(lit)) == (lit > 0))
            {
                total += c.weight.evaluate({});
                break;
            }
    }
    return total;
}

inline cpp_int optimum(const Formula &formula, Assignment values)
{
    for (const auto &[id, occ] : occurrences(formula))
        if (!values.count(id))
        {
            values[id] = false;
            auto left = optimum(formula, values);
            values[id] = true;
            return std::max(left, optimum(formula, values));
        }
    return reward(formula, values);
}

inline void catalog()
{
    std::mt19937 rng(228);
    std::string line;
    unsigned templates = 0, strict = 0, checked = 0;
    while (std::getline(std::cin, line))
    {
        ++templates;
        bool shorter = line.at(0) == '1';
        strict += shorter;
        const auto key = line.substr(2);
        for (int round = 0; round < (shorter ? 102 : 1); ++round)
        {
            std::istringstream input(key);
            int x = 10 + rng() % 30, y = 41 + rng() % 30;
            if (rng() % 2) std::swap(x, y);
            int signs[] = {rng() % 2 ? x : -x, rng() % 2 ? y : -y};
            Formula formula;
            std::string word;
            while (input >> word)
            {
                auto id = formula.next_id++;
                cpp_int weight = round % 3 ? 1 + rng() % 29 : 7;
                if (round % 4 == 0) weight <<= 400;
                Clause c{id, {}, {}, Weight::number(weight)};
                for (int i = 0; i < 2; ++i)
                    if (word[i] != '0') c.literals.push_back(word[i] == '+' ? signs[i] : -signs[i]);
                // Empty, identical, complementary and overlapping remainders.
                if (round == 1) c.literals.push_back(1);
                if (round == 2) c.literals.push_back(id % 2 ? -1 : 1);
                if (round > 2)
                    for (int var : {1, 2})
                        if (rng() % 2) c.literals.push_back(rng() % 2 ? var : -var);
                std::sort(c.literals.begin(), c.literals.end());
                formula.clauses.push_back(c);
            }
            formula.clauses.push_back({formula.next_id++, {-1, 2}, {}, Weight::number(17)});
            std::shuffle(formula.clauses.begin(), formula.clauses.end(), rng);
            for (std::size_t i = 0; i < formula.clauses.size(); ++i)
                formula.clauses[i].id = i + 1;
            std::shuffle(formula.clauses.begin(), formula.clauses.end(), rng);
            assert(extract_block(formula, x, y).key == key);
            auto candidates = fold_candidates(formula);
            auto chosen = std::find_if(candidates.begin(), candidates.end(), [&](const Fold &f) {
                return f.block.x == std::min(x, y) && f.block.y == std::max(x, y);
            });
            assert((chosen != candidates.end()) == shorter);
            if (!shorter) continue;
            auto step = apply_fold(formula, *chosen);
            assert(step.decrease && step.decrease == formula.clauses.size() - step.residual.clauses.size());
            for (int mask = 0; mask < 4; ++mask)
            {
                Assignment values{{1, bool(mask & 1)}, {2, bool(mask & 2)}};
                auto expected = optimum(formula, values);
                assert(expected == step.offset.evaluate({}) + optimum(step.residual, values));
                restore_fold(chosen->block, values);
                assert(reward(formula, values) == expected);
            }
            ++checked;
        }
    }
    assert(templates == 228 && strict == 99 && checked >= 10000);
    std::cout << checked << " folds checked\n";
}

inline void reductions()
{
    Formula pair{{{1, {1, 2}, {}, Weight::number(7)}, {2, {-1, 3}, {}, Weight::number(3)}}, 3};
    auto step = resolve11(pair, 1, pair.clauses[0], pair.clauses[1]);
    assert(step.offset.evaluate({}) == 7 && step.residual.clauses.size() == 1);
    assert(step.residual.clauses[0].weight.evaluate({}) == 3);
    for (bool d : {false, true})
        for (bool e : {false, true})
        {
            Assignment values{{2, d}, {3, e}};
            auto best = step.offset.evaluate({}) + reward(step.residual, values);
            assert(best == (d || e ? 10 : 7));
            values[1] = !d; // heavier clause first, otherwise satisfy the negative unit
            assert(reward(pair, values) == best);
        }

    Formula f{{{1, {-1, 2}, {}, Weight::number(3)}, {2, {-2, -1}, {}, Weight::number(6)},
               {3, {1}, {}, Weight::number(9)}}, 4};
    auto strategy = search(TemplateCase{true, 0, {}, f}, CostTable(parse_target("1.3803"), 3), 2, true);
    assert(strategy.kind == "guard_delete" && strategy.guard && strategy.alternatives[0].decrease == 0);
    auto guard = guard_delete(f, {-1, 2, 1});
    assert(guard.decrease == 0 && guard.offset.evaluate({}) == 0);
    assert(guard.residual.clauses[0].literals == std::vector<int>{2});
    assert(optimum(guard.residual, {}) == optimum(f, {}));
    assert(admissible(f, guard, [](const Formula &g) { return Rational(g.clauses.size()); }));
    assert(!admissible(f, guard, [](const Formula &g) { return Rational(1, g.clauses[0].literals.size()); }));
    assert(!admissible(f, {f, {}, 0}, [](const Formula &) { return Rational(1); }));
    assert(f.clauses[0].literals.size() == 2);
    f.clauses.push_back({4, {2}, {}, Weight::number(7)});
    try { guard_delete(f, {-1, 2, 1}); assert(false); }
    catch (const std::invalid_argument &) {}
}
} // namespace fold_tests
