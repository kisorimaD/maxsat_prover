#include "minones.h"
#include "cover_problem.h"
#include "measure.h"
#include "cert_json.h"

#include <climits>
#include <iostream>

namespace minones {
namespace {
using weighted::Rational;
using weighted::json::integers;

void require(bool ok)
{
    if (!ok) throw std::invalid_argument("invalid Min-Ones state or action");
}

bool hits(const Clause &row, const std::set<int> &values)
{
    return std::any_of(row.begin(), row.end(), [&](int x) { return values.count(x); });
}

std::set<int> endpoints(const Formula &pairs)
{
    std::set<int> seen;
    for (const auto &p : pairs)
    {
        require(p.size() == 2 && p[0] > 0 && p[0] < p[1]);
        for (int v : p) require(seen.insert(v).second);
    }
    return seen;
}
} // namespace

State::State(Formula input, int k, Formula marked) : budget(k)
{
    for (const auto &raw : input)
    {
        std::set<int> c(raw.begin(), raw.end());
        require(!c.count(0) && !c.count(INT_MIN));
        if (std::any_of(c.begin(), c.end(), [&](int x) { return c.count(-x); })) continue;
        require(c.size() <= 3);
        formula.emplace(c.begin(), c.end());
    }
    for (auto edge : marked)
    {
        std::sort(edge.begin(), edge.end());
        require(formula.count(edge));
        marks.insert(edge);
    }
    endpoints(marks);
}

bool State::reject() const { return formula.count({}) || budget < int(marks.size()); }

Formula State::working() const
{
    Formula result;
    for (const auto &row : formula)
        if (row.size() == 3 && row.front() > 0 &&
            std::none_of(marks.begin(), marks.end(), [&](const Clause &p) {
                return std::includes(row.begin(), row.end(), p.begin(), p.end());
            })) result.insert(row);
    return result;
}

int State::height() const
{
    auto used = endpoints(marks);
    int h = 0;
    for (const auto &c : working())
        h = std::max(h, int(std::count_if(c.begin(), c.end(), [&](int x) { return used.count(x); })));
    return h;
}

State State::apply(const Action &a) const
{
    require(!reject() && (!a.pins.empty() || !a.added.empty()));
    std::set<int> free, fixed, truth;
    for (const auto &row : formula) for (int x : row) free.insert(std::abs(x));
    int k = budget;
    for (int x : a.pins)
    {
        require(x != INT_MIN && free.erase(std::abs(x)));
        fixed.insert(std::abs(x));
        truth.insert(x);
        k -= x > 0;
    }
    Formula kept, child;
    for (const auto &p : marks)
        if (!hits(p, truth))
        {
            require(!hits(p, fixed));
            kept.insert(p);
        }
    for (const auto &row : formula)
        if (!hits(row, truth))
        {
            Clause rest;
            for (int x : row) if (!truth.count(-x)) rest.push_back(x);
            child.insert(rest);
        }
    for (auto p : a.added)
    {
        std::sort(p.begin(), p.end());
        for (int v : p) require(free.count(v));
        require(kept.insert(p).second);
        child.insert(p);
    }
    return State(std::move(child), k, std::move(kept));
}

namespace {
using Rows = std::vector<std::set<int>>;
void enumerate(int v, int n, std::set<int> &ones, const Formula &f, Rows &rows)
{
    if (v > n)
    {
        if (std::all_of(f.begin(), f.end(), [&](const Clause &c) { return hits(c, ones); }))
            rows.push_back(ones);
        return;
    }
    enumerate(v+1, n, ones, f, rows);
    ones.insert(v);
    enumerate(v+1, n, ones, f, rows);
    ones.erase(v);
    // Rows use lexicographic bit order, independent of machine word size.
}

struct Search {
    const State &parent;
    int n;
    Rational beta, mu;
    Rows rows;
    Action action;
    std::vector<Action> actions;
    std::vector<cover::Candidate<Rational>> candidates;

    void match(Clause free)
    {
        if (free.empty())
        {
            if (action.pins.empty() && action.added.empty()) return;
            State child = parent.apply(action);
            Rational price = weighted::power(beta, parent.budget-child.budget) *
                weighted::power(mu, int(child.marks.size())-int(parent.marks.size()));
            if (price >= 1) return;
            cover::RowSet mask(rows.size());
            for (std::size_t j = 0; j < rows.size(); ++j)
            {
                const auto &r = rows[j];
                if (std::all_of(action.pins.begin(), action.pins.end(),
                                [&](int x) { return bool(r.count(std::abs(x))) == (x > 0); }) &&
                    std::all_of(action.added.begin(), action.added.end(),
                                [&](const Clause &p) { return hits(p, r); })) mask.set(j);
            }
            if (mask.none()) return;
            candidates.push_back({mask, price, int(actions.size())});
            actions.push_back(action);
            return;
        }
        int x = free.front();
        free.erase(free.begin());
        match(free);
        for (int y : free)
        {
            Clause rest = free;
            rest.erase(std::find(rest.begin(), rest.end(), y));
            action.added.insert({x,y});
            match(rest);
            action.added.erase({x,y});
        }
    }

    void pins(int v)
    {
        if (v <= n)
        {
            for (int x : {-v, 0, v})
            {
                if (x) action.pins.push_back(x);
                pins(v+1);
                if (x) action.pins.pop_back();
            }
            return;
        }
        std::set<int> truth(action.pins.begin(), action.pins.end()), busy;
        for (int x : truth) busy.insert(std::abs(x));
        for (const auto &p : parent.marks)
            if (!hits(p, truth))
            {
                if (hits(p, busy)) return;
                busy.insert(p.begin(), p.end());
            }
        Clause free;
        for (int i = 1; i <= n; ++i) if (!busy.count(i)) free.push_back(i);
        match(free);
    }

    void run(std::ostream &out)
    {
        std::set<int> ones;
        enumerate(1, n, ones, parent.formula, rows);
        pins(1);
        // Emit the full pre-optimization table for differential testing.
        out << "{\"rows\":" << rows.size() << ",\"candidates\":[";
        for (const auto &c : candidates)
        {
            if (c.action) out << ',';
            const auto &a = actions[c.action];
            out << "[[";
            integers(out, a.pins);
            out << ",[";
            for (const auto &p : a.added)
            {
                if (&p != &*a.added.begin()) out << ',';
                integers(out, p);
            }
            out << "]],\"" << c.rows << "\",[" << c.price.numerator() << ',' << c.price.denominator() << "]]";
        }
        std::vector<cover::Candidate<Rational>> useful;
        for (const auto &c : candidates)
            if (std::none_of(candidates.begin(), candidates.end(), [&](const auto &d) {
                return c.rows.is_proper_subset_of(d.rows) && d.price <= c.price;
            })) useful.push_back(c);
        auto best = cover::minimum(rows.size(), useful);
        require(bool(best));
        out << "],\"selected\":";
        integers(out, best->actions);
        out << ",\"cost\":[" << best->price.numerator() << ',' << best->price.denominator() << "]}\n";
    }
};
}

int synthesize(std::istream &in, std::ostream &out)
{
    int n, m, r;
    int a, b, c, d;
    require((in >> a >> b >> c >> d) && 0 < a && a < b && 0 < c && c < d);
    while (in >> n)
    {
        require((in >> m >> r) && m > 0 && m <= 2 && r >= 0 && r <= 2);
        require(n > 0 && n <= 3*m + 2*r);
        Formula f, marks;
        for (int i = 0; i < m+r; ++i)
        {
            int width;
            require((in >> width) && width >= 2 && width <= 3);
            Clause row(width);
            for (int &x : row) require((in >> x) && x > 0 && x <= n);
            f.insert(row);
            if (i >= m) marks.insert(row);
        }
        State parent(f, n, marks);
        Search search{parent, n, Rational(a,b), Rational(c,d)};
        search.run(out);
    }
    return 0;
}
} // namespace minones
