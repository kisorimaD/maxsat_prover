#include "minones.h"
#include "cover_problem.h"
#include "fold_tests.h"
#include "cnf.h"
#include "group_cover.h"
#include "residual_search.h"

#include <cassert>
#include <iostream>
#include <set>
#include <random>

using namespace std;

namespace {
void test_minones()
{
    using namespace minones;
    State initial({{2,1}, {1,2}, {1,2,3}, {1,4,5}, {2,5,6}, {-3,6}}, 2);
    auto marked = initial.apply({{}, {{1,2}}});
    assert(marked.budget == 2 && marked.formula == initial.formula);
    assert(marked.working().size() == 2 && marked.height() == 1);
    auto next = marked.apply({{1}, {{5,6}}});
    assert(next.budget == 1 && next.height() == 0 && next.marks == minones::Formula({{5,6}}));
    assert(next.apply({{-3}, {}}).budget == 1);
    assert(next.apply({{3}, {}}).reject());
    assert(State({{1,2}}, 0, {{1,2}}).reject());
    assert(State({{1}}, 0).apply({{-1}, {}}).reject());
    assert(!State({}, 0).reject());
    for (const Action &a : std::vector<Action>{{{-1}, {}}, {{}, {{2,3}}}, {{}, {{3,4},{4,5}}},
                                               {{1,-1}, {}}, {{}, {}}, {{7}, {}}})
    {
        bool rejected = false;
        try { marked.apply(a); } catch (const std::invalid_argument &) { rejected = true; }
        assert(rejected);
    }
    cover::RowSet wide(130);
    wide.set();
    auto solution = cover::minimum<int>(130, {{wide, 3, 42}});
    assert(solution && solution->actions == std::vector<int>{42});
}

void test_weighted_cnf()
{
    using weighted::Weight;
    const weighted::cpp_int huge = weighted::cpp_int(1) << 600;
    using WFormula = weighted::Formula;
    WFormula raw{{{1, {1, 1, 2, 3, 4}, {}, Weight::number(huge)},
                  {2, {1, 2, 3, 4}, {}, Weight::number(huge + 1)},
                  {3, {-2, 2}, {}, Weight::number(huge + 2)},
                  {4, {}, {}, Weight::number(huge + 3)},
                  {5, {-1}, {{5, false}}, Weight::number(huge + 4)},
                  {6, {6}, {}, Weight::number(0)}}, 7};
    const auto normalized = weighted::normalize(raw);
    assert(normalized.decrease == 3 && normalized.offset.evaluate({}) == huge + 2);
    const auto &formula = normalized.residual;
    assert(formula.clauses.size() == 3 && formula.next_id == 7);
    assert(formula.clauses[0].literals == vector<int>({1, 2, 3, 4}));
    assert(formula.clauses[0].id == 1 && formula.clauses[1].id == 2);
    // Row 0 satisfies one instance, row 1 satisfies two different instances.
    // Neither row dominates the other, regardless of score or clause count.
    assert(weighted::undominated_rows(formula, {1}) == vector<int>({0, 1}));
    const auto assigned = weighted::assign(formula, {1});
    assert(assigned.decrease == 2 && assigned.offset.evaluate({}) == 2 * huge + 1);
    assert(assigned.residual.clauses.front().id == 5);
    assert(assigned.residual.clauses.front().literals.empty());
    assert(assigned.residual.clauses.front().tails.front().id == 5);
    assert(assigned.residual.clauses.front().weight.evaluate({}) == huge + 4);

    WFormula pair{{{7, {1}, {{1, false}}, Weight::input(7)},
                   {8, {-1}, {{2, false}}, Weight::input(8)}}, 9};
    auto resolved = weighted::resolve11(pair, 1, pair.clauses[0], pair.clauses[1]);
    assert(resolved.decrease == 1 && resolved.residual.next_id == 10);
    const auto &resolvent = resolved.residual.clauses.front();
    assert(resolvent.id == 9 && resolvent.literals.empty() && resolvent.tails.size() == 2);
    for (const auto &inputs : vector<map<weighted::Id, weighted::cpp_int>>{
             {{7, huge + 3}, {8, huge}}, {{7, huge}, {8, huge + 3}}})
    {
        assert(resolved.offset.evaluate(inputs) == huge + 3);
        assert(resolvent.weight.evaluate(inputs) == huge);
    }

    WFormula signed_pair{{{1, {1, 2}, {}, Weight::number(huge)},
                          {2, {-2}, {{2, false}}, Weight::number(huge + 1)}}, 3};
    auto signed_group = weighted::materialize_group_residual(signed_pair, {1, 2}, {1, 2});
    assert(signed_group.decrease == 1 && signed_group.offset.evaluate({}) == huge);
    const auto &kept = signed_group.residual.clauses.front();
    assert(kept.id == 2 && kept.literals == vector<int>({1}) && kept.tails.front().id == 2);
    assert(kept.weight.evaluate({}) == huge + 1);

    auto sqrt2 = weighted::CostTable(weighted::parse_target("sqrt2"), 4);
    assert(sqrt2.accepts({2, 2}) && sqrt2.accepts({1, 4}));
    assert(!sqrt2.accepts({2, 1}) && !sqrt2.accepts({0}));
    auto below = weighted::parse_target("14142135623730950488/10000000000000000000");
    auto above = weighted::parse_target("14142135623730950489/10000000000000000000");
    assert(!weighted::CostTable(below, 4).accepts({2, 2}));
    assert(weighted::CostTable(above, 4).accepts({2, 2}));
}

void test_expose_nonempty_tail()
{
    auto parent = weighted::root_formula(3, 1, false);
    auto rare = weighted::split_tail(parent, 3);
    assert(rare && rare->first.clauses[3].tails.empty());
    const auto both = weighted::split_tail(rare->second, 2)->second;
    int count = 0;
    weighted::refine_tail(both, 3, 2, {{3, 1}}, [&](const auto &choice, const auto &child) {
        ++count;
        assert(choice.positive == 3 && choice.negative == 1);  // no empty child for T4+
        assert(child.clauses[3].id == 4 && child.clauses[3].weight.parameter == 4);
        assert(child.clauses[3].tails.front().id == 4 && !child.clauses[3].tails.front().nonempty);
        assert(child.clauses[2].tails.front().nonempty == (choice.placements[2] == 0));
    });
    assert(count > 1);
}

void test_local_positions()
{
    using namespace weighted;
    auto root = root_formula(3, 1, false);
    auto target = parse_target("13803/10000");
    CostTable prices(target, 4);
    auto original = search_local(root, prices, 0, {});
    assert(original && !prices.accepts(branching_vector(*original)));
    assert(!search_local(root, prices, 0, {false, false, false, false}));
    for (int permutation = 0; permutation < 2; ++permutation)
    {
        auto choices = empty_divisions(root, prices, 0);
        assert(choices.size() == 4);
        for (const auto &choice : choices)
        {
            assert(choice.empty_cost < prices.weight({0}));
            assert(choice.empty_cost.a == prices.weight(choice.clause == 4 ?
                                                       Vector{4, 1} : Vector{3, 2}).a);
            assert(prices.weight({0}) < choice.nonempty_cost);
            assert(choice.empty_cost.a == prices.weight(branching_vector(choice.empty)).a);
            assert(choice.nonempty_cost.a == prices.weight(branching_vector(choice.nonempty)).a);
            for (const auto &c : choice.empty.formula.clauses)
                assert(c.weight.parameter == c.id && (c.id == choice.clause) == c.tails.empty());
        }
        // All worst costs tie here. The old command picks the first position.
        auto chosen = empty_divide(root, prices, 0);
        assert(chosen && chosen->first.clauses.front().tails.empty());
        std::map<Id, int> counts;
        neighbour_divisions(root, {{1,2}, {2,1}, {2,2}, {3,1}, {1,3}},
            [&](Id id, const TailChoice &choice, const Formula &child) {
                if (!choice.positive) return;
                ++counts[id];
                if (id == 4)
                {
                    CostTable table(target, child.clauses.size());
                    auto proof = search_local(child, table, 0, {});
                    assert(proof && table.accepts(branching_vector(*proof)));
                }
            });
        for (Id id = 1; id <= 4; ++id) assert(counts.at(id) == 66);
        auto prefix = [&](std::size_t limit) {
            std::vector<std::vector<int>> result;
            refine_tail(root, 0, 2, {{1,2}, {2,1}, {2,2}, {3,1}, {1,3}},
                [&](const TailChoice &c, Formula) {
                    result.push_back(c.placements);
                    result.back().push_back(c.positive);
                    result.back().push_back(c.negative);
                }, limit);
            return result;
        };
        auto complete = prefix(68);
        assert(complete.size() == 67);
        for (auto k : {0, 1, 21, 66, 67})
        {
            auto part = prefix(k);
            assert(part.size() == static_cast<std::size_t>(k));
            assert(equal(part.begin(), part.end(), complete.begin()));
        }
        reverse(root.clauses.begin(), root.clauses.end());
    }
}

void test_group_cover()
{
    const int expected[] = {1, 3, 11, 49, 257};
    for (int k = 0; k <= weighted::MAX_GROUP_VARIABLES; ++k)
    {
        set<vector<int>> images;
        vector<int> ids;
        for (int id = 1; id <= k; ++id) ids.push_back(id);
        enumerate_substitution_groups(k, [&](const vector<int> &rows) {
            assert(images.insert(rows).second);
            if (k) weighted::materialize_group_residual({}, ids, rows);
        });
        assert(images.size() == static_cast<size_t>(expected[k]));
    }
    vector<WeightedGroup> overlapping{
        {{0, 1}, {35, 0}}, {{0, 2}, {35, 0}}, {{0}, {50, 0}}, {{1}, {50, 0}}, {{2}, {50, 0}}};
    auto cover = minimum_group_cover(3, overlapping);
    assert(cover && cover->groups == vector<int>({0, 1}) && cover->weight.a == 70);
    assert(!minimum_group_cover(3, {}));
    assert(minimum_group_cover(0, {})->groups.empty());
    auto shorter = minimum_group_cover(1, {{{0}, {1, 0}, 6}, {{0}, {1, 0}, 3}});
    assert(shorter && shorter->groups == vector<int>({1}));
}

void test_measure()
{
    using namespace weighted;
    const Rational q(5211, 4000), b(983026, 1000000);
    Mass five{{1, {-5, 8}}, {1, {-1, 0}}};
    auto cost = evaluate(five, {q, b});
    assert(cost < 1 && cost > Rational(999995, 1000000));
    five[0].powers[1] = 7;
    assert(evaluate(five, {q, b}) > 1);
    auto product = Monomial{Rational(2, 3), {-3, 5}} * Monomial{Rational(3, 4), {-2, 3}};
    assert(product.coefficient == Rational(1, 2) && product.powers == Exponents({-5, 8}));
    assert(power(1, INT64_MIN) == 1);
    auto rejects = [](auto action) {
        try { action(); }
        catch (const std::exception &) { return true; }
        return false;
    };
    assert(rejects([] { power(0, -1); }));
    assert(rejects([] { Monomial{1, {INT64_MAX}} * Monomial{1, {1}}; }));
    assert(rejects([] { Monomial{1, {INT64_MIN}} * Monomial{1, {-1}}; }));
    assert(rejects([&] { evaluate(five, {q}); }));

    auto item = baseline_cases().front();
    auto bounds = maximum_degree(item.formula, false);
    assert(bounds.lower == 4 && !bounds.upper);
    auto proof = search(item, CostTable(parse_target("1.3803"), 4), 2);
    assert(evaluate(mass(proof, clauses), {q}) == evaluate(from_vector(branching_vector(proof)), {q}));
    auto potential = [](const Formula &f) {
        return Exponents{clauses(f)[0], static_cast<int64_t>(occurrences(f).size())};
    };
    assert(evaluate(mass(proof, potential), {q, b}) == evaluate(mass(proof, clauses), {q}) / b);
}

void test_scenarios()
{
    using weighted::Rational;
    using Costs = vector<Rational>;
    vector<ScenarioGroup> actions{
        {{0}, {{2, 10}, {7, 10}}}, {{0}, {{6, 10}, {3, 10}}}, {{1}, {{4, 10}, {7, 10}}}};
    for (int permutation = 0; permutation < 2; ++permutation)
    {
        int feasible = 0;
        for (const auto &cover : pareto_group_covers(2, 2, actions))
            if (cover.costs[0] <= 1 && cover.costs[1] <= 1)
            {
                ++feasible;
                assert(cover.costs == Costs({1, 1}));
                assert(set<int>(cover.groups.begin(), cover.groups.end()) == set<int>({1, 2}));
            }
        assert(feasible == 1);
        for (auto &a : actions) swap(a.costs[0], a.costs[1]);
    }

    mt19937 rng(17);
    for (int round = 0; round < 80; ++round)
    {
        actions.clear();
        for (int i = 0; i < 7; ++i)
        {
            ScenarioGroup group{{}, {Rational(rng() % 9, 10), Rational(rng() % 9, 10)}};
            for (int r = 0; r < 4; ++r)
                if (rng() % 2) group.coverage.push_back(r);
            actions.push_back(group);
        }
        auto sum = [&](const vector<int> &ids) {
            Costs value(2);
            set<int> rows;
            for (int id : ids)
            {
                auto &a = actions.at(id);
                rows.insert(a.coverage.begin(), a.coverage.end());
                for (int i = 0; i < 2; ++i) value[i] += a.costs[i];
            }
            return rows.size() == 4 ? value : Costs{};
        };
        set<Costs> all, expected, actual;
        for (int mask = 0; mask < 128; ++mask)
        {
            vector<int> ids;
            for (int i = 0; i < 7; ++i) if (mask & (1 << i)) ids.push_back(i);
            auto value = sum(ids);
            if (!value.empty()) all.insert(value);
        }
        for (const auto &x : all)
            if (none_of(all.begin(), all.end(), [&](const Costs &y) {
                return x != y && y[0] <= x[0] && y[1] <= x[1];
            })) expected.insert(x);
        for (const auto &cover : pareto_group_covers(4, 2, actions))
        {
            assert(sum(cover.groups) == cover.costs);
            assert(actual.insert(cover.costs).second);
        }
        assert(actual == expected);
    }
}
} // namespace

int main(int argc, char **argv)
{
    if (argc == 2 && string(argv[1]) == "--fold") { fold_tests::catalog(); return 0; }
    fold_tests::reductions();
    test_minones();
    test_weighted_cnf();
    test_expose_nonempty_tail();
    test_local_positions();
    test_group_cover();
    test_measure();
    test_scenarios();
    std::cout << "Weighted CNF and exact group cover tests passed\n";
}
