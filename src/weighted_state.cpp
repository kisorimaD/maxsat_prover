#include "weighted_state.h"
#include "cert_json.h"

#include <algorithm>
#include <climits>
#include <iostream>
#include <set>
#include <stdexcept>

namespace weighted::priority {
Exponents features(const Formula &formula)
{
    for (const auto &c : formula.clauses)
        if (!c.tails.empty()) throw std::invalid_argument("opaque degree in concrete profile");
    auto stats = occurrences(formula);
    int top = 0, triples = 0, fours = 0, units = 0;
    for (const auto &[id, occ] : stats)
    {
        int d = occ.positive.size() + occ.negative.size();
        top = std::max(top, d);
        triples += d == 3;
        fours += d == 4;
        for (auto side : {&occ.positive, &occ.negative})
            if (d == 3 || (d == 4 && side->size() >= 2))
                for (auto c : *side) units += c->literals.size() == 1;
    }
    auto m = clauses(formula).front();
    if (top >= 5) return {m, 0, 2 * triples + fours, 0, 0, units};
    return {m, triples, fours, triples > 0, units, 0};
}

namespace {
using Rows = std::vector<Clause>;
void record(State &s, Step step)
{
    s.penalty += step.penalty;
    s.trace.push_back(std::move(step));
}

void normalize_rows(State &s)
{
    auto &f = s.formula;
    Step step{"normalize", 0};
    Rows kept;
    for (auto &c : f.clauses)
    {
        if (c.weight.kind != Weight::constant || c.weight.value <= 0 || !c.tails.empty())
            throw std::invalid_argument("clean requires positive concrete clauses without opaque tails");
        std::set<int> seen;
        bool tautology = false;
        for (int lit : c.literals)
        {
            if (!lit || lit == INT_MIN) throw std::invalid_argument("invalid literal");
            tautology |= seen.count(-lit) != 0;
            seen.insert(lit);
        }
        if (seen.empty()) step.penalty += c.weight.value;
        if (tautology || seen.empty() || seen.size() != c.literals.size()) step.removed.push_back(c);
        if (tautology || seen.empty()) continue;
        c.literals.assign(seen.begin(), seen.end());
        kept.push_back(std::move(c));
    }
    f.clauses = std::move(kept);
    if (!step.removed.empty()) record(s, std::move(step));
}

bool eliminate(State &s, int v)
{
    auto &f = s.formula;
    Rows removed, kept;
    int pos = 0, neg = 0;
    for (const auto &c : f.clauses)
    {
        if (std::binary_search(c.literals.begin(), c.literals.end(), v)) ++pos;
        else if (std::binary_search(c.literals.begin(), c.literals.end(), -v)) ++neg;
        else { kept.push_back(c); continue; }
        removed.push_back(c);
    }
    if (removed.empty() || (pos && neg && pos + neg != 2)) return false;
    f.clauses = std::move(kept);
    if (!pos || !neg)
        record(s, {"pure", 0, {pos ? v : -v}, std::move(removed)});
    else
    {
        const auto &a = removed[0], &b = removed[1];
        Clause joined{f.next_id++, {}, {}, extremum(Weight::minimum, a.weight, b.weight)};
        for (const auto &c : removed)
            for (int lit : c.literals) if (std::abs(lit) != v) joined.literals.push_back(lit);
        f.clauses.push_back(std::move(joined));
        record(s, {"resolve11", 0, {v}, std::move(removed)});
        normalize_rows(s);
    }
    return true;
}

bool merge(State &s)
{
    auto &rows = s.formula.clauses;
    std::map<std::vector<int>, std::size_t> index;
    Rows kept;
    Step merged{"duplicates", 0};
    for (auto &c : rows)
    {
        auto [it, fresh] = index.emplace(c.literals, kept.size());
        if (fresh) kept.push_back(std::move(c));
        else
        {
            kept[it->second].weight.value += c.weight.value;
            merged.removed.push_back(std::move(c));
        }
    }
    rows = std::move(kept);
    if (!merged.removed.empty()) record(s, std::move(merged));
    for (const auto &a : rows)
    {
        if (a.literals.size() != 1) continue;
        auto found = index.find({-a.literals.front()});
        if (found == index.end()) continue;
        const auto &b = rows[found->second];
        auto common = std::min(a.weight.value, b.weight.value);
        Clause rest = a.weight.value > b.weight.value ? a : b;
        rest.weight.value -= common; // max - min, with both operands concrete
        record(s, {"opposite", common, {}, {a, b}});
        auto i = a.id, j = b.id;
        rows.erase(std::remove_if(rows.begin(), rows.end(), [=](const auto &c) {
            return c.id == i || c.id == j;
        }), rows.end());
        if (rest.weight.value > 0) rows.push_back(std::move(rest));
        return true;
    }
    return false;
}

bool hall(State &s)
{
    auto &rows = s.formula.clauses;
    std::map<int, std::vector<Id>> adj;
    for (auto &c : rows) for (int lit : c.literals) adj[std::abs(lit)].push_back(c.id);
    std::map<Id, int> mate;
    std::set<Id> visited;
    std::function<bool(int)> augment = [&](int v) {
        for (auto id : adj.at(v))
            if (visited.insert(id).second && (!mate.count(id) || augment(mate.at(id))))
            {
                mate[id] = v;
                return true;
            }
        return false;
    };
    std::vector<int> queue;
    for (const auto &[v, edges] : adj)
    {
        visited.clear();
        if (!augment(v)) queue.push_back(v);
    }
    if (queue.empty())
    {
        for (auto [cid, v] : mate) s.injection.emplace(v, cid);
        if (s.injection.size() != adj.size()) throw std::logic_error("incomplete injection");
        return false;
    }
    std::set<int> reached(queue.begin(), queue.end());
    std::set<Id> touched;
    for (std::size_t i = 0; i < queue.size(); ++i)
        for (auto cid : adj.at(queue[i]))
            if (touched.insert(cid).second && reached.insert(mate.at(cid)).second)
                queue.push_back(mate.at(cid));
    Step step{"autarky", 0};
    Rows kept;
    for (auto &c : rows)
    {
        if (!touched.count(c.id)) { kept.push_back(std::move(c)); continue; }
        int v = mate.at(c.id);
        int lit = std::binary_search(c.literals.begin(), c.literals.end(), v) ? v : -v;
        if (!std::binary_search(c.literals.begin(), c.literals.end(), lit) ||
            !step.matching.emplace(v, c.id).second) throw std::logic_error("invalid matching");
        step.truths.push_back(lit);
        step.removed.push_back(std::move(c));
    }
    for (auto &c : kept)
        for (int lit : c.literals)
            if (reached.count(std::abs(lit))) throw std::logic_error("external autarky occurrence");
    rows = std::move(kept);
    record(s, std::move(step));
    return true;
}

void matching(std::ostream &out, const std::map<int, Id> &pairs)
{
    out << '[';
    bool first = true;
    for (auto [v, cid] : pairs)
    {
        if (!first) out << ',';
        out << '[' << v << ',' << cid << ']';
        first = false;
    }
    out << ']';
}
} // namespace

State clean(Formula formula, const std::vector<int> &first)
{
    State s{std::move(formula)};
    normalize_rows(s);
    for (int v : first) eliminate(s, std::abs(v));
    for (;;)
    {
        if (merge(s)) continue;
        int candidate = 0;
        for (const auto &[id, occ] : occurrences(s.formula))
            if (occ.positive.empty() || occ.negative.empty() ||
                occ.positive.size() + occ.negative.size() <= 2) { candidate = id; break; }
        if (candidate) eliminate(s, candidate);
        else if (!hall(s)) return s;
    }
}

int clean_stream(std::istream &input, std::ostream &out)
{
    int m, k;
    while (input >> m)
    {
        if (m < 0 || !(input >> k) || k < 0) throw std::invalid_argument("bad clean header");
        std::vector<int> first(k);
        for (auto &v : first)
            if (!(input >> v) || !v || v == INT_MIN) throw std::invalid_argument("bad neighbour");
        Formula f;
        for (int i = 0; i < m; ++i)
        {
            cpp_int w;
            if (!(input >> w)) throw std::invalid_argument("bad weight");
            Clause c{f.next_id++, {}, {}, Weight::number(w)};
            int lit;
            while (input >> lit && lit) c.literals.push_back(lit);
            if (!input) throw std::invalid_argument("truncated clause");
            f.clauses.push_back(std::move(c));
        }
        auto s = clean(std::move(f), first);
        out << "{\"penalty\":" << s.penalty << ",\"features\":";
        json::integers(out, features(s.formula));
        out << ",\"formula\":";
        json::formula(out, s.formula);
        out << ",\"injection\":";
        matching(out, s.injection);
        out << ",\"trace\":[";
        bool comma = false;
        for (const auto &step : s.trace)
        {
            if (comma) out << ',';
            out << "{\"rule\":\"" << step.rule << "\",\"penalty\":" << step.penalty
                << ",\"literals\":";
            json::integers(out, step.truths);
            out << ",\"matching\":";
            matching(out, step.matching);
            out << ",\"block\":";
            json::formula(out, {step.removed, s.formula.next_id});
            out << '}';
            comma = true;
        }
        out << "]}" << std::endl;
    }
    if (!input.eof()) throw std::invalid_argument("invalid clean input");
    return 0;
}
} // namespace weighted::priority
