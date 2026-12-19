// Stateless requests on input neighbourhoods. No dispatcher, catalogue of
// roots, interactive session or certificates are linked into this worker.
#include "cert_json.h"
#include "residual_search.h"

#include <iostream>
#include <new>
#include <set>
#include <stdexcept>

namespace {
using namespace weighted;

int number(int lo, int hi)
{
    int n;
    if (!(std::cin >> n) || n < lo || n > hi) throw std::invalid_argument("invalid local request");
    return n;
}

// Before the first rewrite each clause owns its tail and weight symbol.
Formula input()
{
    Formula f;
    const int m = number(1, 120);
    for (int i = 0; i < m; ++i)
    {
        int shape = number(0, 2);
        std::vector<int> head;
        std::set<int> seen;
        for (int lit; (lit = number(-4, 4)); )
        {
            if (!seen.insert(std::abs(lit)).second) throw std::invalid_argument("duplicate variable");
            head.push_back(lit);
        }
        if (head.empty()) throw std::invalid_argument("empty head");
        add_input(f, std::move(head));
        auto &tails = f.clauses.back().tails;
        if (!shape) tails.clear();
        else tails.front().nonempty = shape == 2;
    }
    return f;
}

void request(const std::string &op)
{
    if (op == "search" || op == "price")
    {
        std::string q;
        std::cin >> q;
        auto target = parse_target(q);
        int depth = number(0, 3), flags = number(0, 15);
        const auto f = input();
        LocalActions actions{bool(flags & 1), bool(flags & 2), bool(flags & 4), bool(flags & 8)};
        const auto proof = search_local(f, CostTable(target, f.clauses.size()), depth, actions);
        if (!proof) std::cout << "null";
        else
        {
            std::cout << R"({"drops":)";
            json::integers(std::cout, branching_vector(*proof));
            if (op == "price")
                std::cout << R"(,"size":)" << proof_size(*proof);
            else
            {
                std::cout << R"(,"proof":)";
                json::strategy(std::cout, *proof);
            }
            std::cout << '}';
        }
    }
    else if (op == "expose")
    {
        const int site = number(1, 120);
        const int limit = number(1, std::numeric_limits<int>::max());
        std::vector<ExposureDegree> degrees;
        for (int n = number(1, 900); n; --n)
            degrees.push_back({number(1, 30), number(1, 30)});
        const auto f = input();
        bool first = true;
        std::cout << '[';
        const int fresh = occurrences(f).rbegin()->first + 1;
        refine_tail(f, site - 1, fresh, degrees, [&](const TailChoice &choice, const Formula &child) {
            if (!first) std::cout << ',';
            first = false;
            std::cout << '[';
            json::choice(std::cout, choice);
            std::cout << ",[";
            for (const auto &clause : child.clauses)
            {
                if (clause.id > 1) std::cout << ',';
                const auto &tails = clause.tails;
                std::cout << '[' << (tails.empty() ? 0 : tails.front().nonempty ? 2 : 1);
                for (auto lit : clause.literals) std::cout << ',' << lit;
                std::cout << ']';
            }
            std::cout << "]]";
        }, limit);
        std::cout << ']';
    }
    else throw std::invalid_argument("unknown local operation");
    std::cout << '\n' << std::flush;
}
} // namespace

int main()
{
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try
    {
        for (std::string op; std::cin >> op; ) request(op);
    }
    catch (const std::bad_alloc &)
    {
        return 3;
    }
    catch (const std::exception &error)
    {
        std::cerr << "local worker: " << error.what() << '\n';
        return 1;
    }
}
