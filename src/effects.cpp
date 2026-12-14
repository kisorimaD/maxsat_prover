#include "weighted_state.h"
#include "cert_json.h"

#include <algorithm>
#include <array>
#include <iostream>
#include <set>

namespace weighted::priority {
namespace {
int size(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
using Counts = std::map<std::vector<int>, int>;

// Supports in the erased positions, after excluding fixed units.
// In mixed mode the first three slots are the positive occurrences
// of the degree-four singleton. A four touching a triple needs a unit.
void extend(Counts &hist, int n, const std::string &kind, int first,
            std::vector<int> &family, int triples)
{
    int covered = 0, repeated = 0;
    for (int mask : family)
    {
        repeated |= covered & mask;
        covered |= mask;
    }
    if (kind == "mixed")
        for (int mask : family)
            if (size(mask) == 4 && !(mask & ~(7 | repeated)) &&
                std::any_of(family.begin(), family.end(), [&](int a) {
                    return size(a) == 3 && (a & mask);
                })) return;
    ++hist[{triples, int(family.size()) - triples, size(repeated)}];
    if (int(family.size()) == n) return;
    for (int mask = first; mask < (1 << n); ++mask)
    {
        if (size(mask) != 3 && (size(mask) != 4 || kind == "cubic")) continue;
        if (kind == "cubic" && (mask & 3) == 3) continue;
        if (kind == "mixed" && size(mask) == 3 && mask == 7) continue;
        if (std::any_of(family.begin(), family.end(), [&](int a) { return size(a | mask) < 5; }))
            continue;
        family.push_back(mask);
        extend(hist, n, kind, mask + 1, family, triples + (size(mask) == 3));
        family.pop_back();
    }
}

void table(std::ostream &out, const std::string &kind, int n, const Counts &hist)
{
    out << "{\"type\":\"" << kind << "\",\"slots\":" << n << ",\"counts\":[";
    bool first = true;
    for (auto [key, count] : hist)
    {
        if (!first) out << ',';
        first = false;
        auto row = key;
        row.push_back(count);
        json::integers(out, row);
    }
    out << "]}\n";
}

Counts pairs(int n)
{
    Counts result;
    std::vector<std::vector<int>> columns;
    for (int code = 0; code < (n == 3 ? 27 : 81); ++code)
    {
        std::vector<int> col;
        int pos = 0, neg = 0;
        for (int j = 0, bits = code; j < n; ++j, bits /= 3)
        {
            col.push_back(bits % 3 - 1);
            pos += col.back() > 0;
            neg += col.back() < 0;
        }
        if (pos && neg && pos + neg >= 3) columns.push_back(col);
    }
    for (const auto &a : columns) for (const auto &b : columns)
    {
        std::set<int> masks;
        for (int x : {-1,1}) for (int y : {-1,1})
        {
            int mask = 0;
            for (int i = 0; i < n; ++i) if (a[i] != x && b[i] != y) mask |= 1 << i;
            masks.insert(mask);
        }
        std::vector<int> minimal;
        int used = 0;
        for (int m : masks)
            if (std::none_of(masks.begin(), masks.end(), [m](int a) { return a != m && !(a & ~m); }))
            {
                if (used & m) throw std::logic_error("overlapping minimal supports");
                used |= m;
                minimal.push_back(size(m));
            }
        std::sort(minimal.begin(), minimal.end());
        ++result[minimal];
    }
    return result;
}
} // namespace

int effects(std::ostream &out)
{
    for (int n : {3,4}) table(out, "pair", n, pairs(n));
    for (std::string mode : {"free", "mixed", "cubic"})
        for (int n = 0; n <= (mode == "cubic" ? 7 : 6); ++n)
        {
            Counts hist;
            std::vector<int> family;
            extend(hist, n, mode, 1, family, 0);
            table(out, mode, n, hist);
        }
    // A single shared position and two other positive positions.
    // Widths count neighbours other than the two distinguished variables.
    // Five is a saturation value: additional neighbours can only help.
    Counts widths;
    for (int a = 0; a <= 5; ++a) for (int b = 2; b <= 5; ++b)
        for (int c = 2; c <= 5; ++c) for (int old : {0, 1})
        {
            if (old && !a) continue;
            ++widths[{a+b+c, int(!a), old, int(old && a)}];
        }
    table(out, "widths", 3, widths);
    return 0;
}
} // namespace weighted::priority
