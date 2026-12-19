// Stream the exact finite bench, without materialising all 80M subsets.
// Only the assignment-only quotient may discard incidence. Other catalogues
// use clause indices into the deterministic ternary order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <new>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Count = std::uint64_t;
struct Clause {
    int width;
    std::array<int,4> sign;
    int mask;
};
using Key = std::array<int,4>;
struct Hash {
    std::size_t operator()(const Key &key) const
    {
        std::size_t h = 0;
        for (auto v : key) h = h * 1000003 + v;
        return h;
    }
};

struct Bench {
    int n, m, width, colors, repeats, flags;
    std::vector<Clause> clauses;
    int slots[6]{};
    Count unused = 0, pure = 0, resolution = 0, kept = 0;
    std::unordered_map<Key, Count, Hash> counts;

    Count multiplicity() const
    {
        // Equal clauses carry a multiset of positive weights.
        Count result = 1;
        for (int i = 0, j; i < m; i = j)
        {
            j = i + 1;
            while (j < m && slots[j] == slots[i]) ++j;
            Count choices = 1;
            for (int k = 1; k <= j-i; ++k)
                choices = choices*(colors+k-1)/k;
            result *= choices;
        }
        return result;
    }

    void ingest(int mask)
    {
        const Count ways = colors == 1 ? 1 : multiplicity();
        int reason = 3;
        for (int j = 0; j < n; ++j)
        {
            int p = (mask >> (6*j)) & 7, b = (mask >> (6*j+3)) & 7;
            reason = std::min(reason, !p && !b ? 0 : !p || !b ? 1 : p+b == 2 ? 2 : 3);
        }
        if (reason == 0) { unused += ways; return; }
        if (reason == 1) { pure += ways; return; }
        if (reason == 2) { resolution += ways; return; }
        kept += ways;
        if (flags & 8)
        {
            std::cout << "f " << ways;
            for (int k = 0; k < m; ++k) std::cout << ' ' << slots[k];
            std::cout << '\n';
            return;
        }
        Key key{};
        for (int j = 0; j < n; ++j)
        {
            int p = (mask >> (6*j)) & 7, b = (mask >> (6*j+3)) & 7;
            int up = 0, un = 0, rare = 0, binary = 0;
            for (int k = 0; k < m; ++k)
            {
                const auto &c = clauses[slots[k]];
                int s = c.sign[j];
                if (s == 0) continue;
                up += c.width == 1 && s == 1;
                un += c.width == 1 && s == -1;
                binary += c.width == 2;
                if ((s > 0 ? p : b) == 1) rare = c.width;
            }
            if (!(flags & 1) && (p < b || (p == b && up < un)))
            {
                std::swap(p, b);
                std::swap(up, un);
            }
            key[j] = p | (b << 3) | (up << 6) | (un << 9) |
                     ((flags & 2 ? rare : 0) << 12) | ((flags & 4 ? binary : 0) << 14);
        }
        counts[key] += ways;
    }

    void append(int first, int i, int mask)
    {
        if (i == m) { ingest(mask); return; }
        int last = static_cast<int>(clauses.size()) - (repeats ? 1 : m-i);
        for (int j = first; j <= last; ++j)
        {
            slots[i] = j;
            append(j + !repeats, i+1, mask+clauses[j].mask);
        }
    }

    void run()
    {
        int end = 1;
        for (int i = 0; i < n; ++i) end *= 3;
        for (int word = 1; word < end; ++word)
        {
            Clause c{};
            int u = word;
            for (int j = 0; j < n; ++j, u /= 3)
                if (int d = u%3)
                {
                    c.sign[j] = d == 1 ? 1 : -1;
                    ++c.width;
                    c.mask |= 1 << (6*j+3*(d-1));
                }
            if (c.width <= width) clauses.push_back(c);
        }
        append(0, 0, 0);
        std::vector<Key> order;
        for (const auto &entry : counts) order.push_back(entry.first);
        std::sort(order.begin(), order.end());
        for (const auto &key : order)
        {
            std::cout << "s " << counts.at(key);
            for (int j = 0; j < n; ++j) std::cout << ' ' << key[j];
            std::cout << '\n';
        }
        std::cout << "end " << unused << ' ' << pure << ' ' << resolution << ' ' << kept << '\n';
    }
};
}

int main()
{
    std::ios::sync_with_stdio(false);
    Bench b;
    if (!(std::cin >> b.n >> b.m >> b.width >> b.colors >> b.repeats >> b.flags)
        || b.n < 2 || b.n > 4 || b.m < 1 || b.m > 6 || b.width < 1 || b.width > 3
        || b.colors < 1 || b.colors > 64 || (b.repeats != 0 && b.repeats != 1)) return 1;
    try { b.run(); }
    catch (const std::bad_alloc &) { return 3; }
}
