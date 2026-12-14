#include "cert_json.h"
#include "cert_logger.h"
#include "refine.h"

#include <algorithm>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <unistd.h>

namespace weighted {
namespace {
void fraction(std::ostream &out, const Rational &r)
{
    out << '[' << r.numerator() << ',' << r.denominator() << ']';
}

class Writer {
    std::ostringstream nodes;
    Id last = 0;
    Rational q;
    unsigned open = 0;
    bool folds;

    Id strategy(const Proof &proof)
    {
        std::vector<Id> children;
        for (const auto &alt : proof.alternatives) children.push_back(strategy(*alt.proof));
        auto cost = evaluate(mass(proof, clauses), {q});
        nodes << "{\"id\":" << ++last << ",\"kind\":\"" << proof.kind << "\",\"formula\":";
        json::formula(nodes, proof.formula);
        nodes << ",\"cost\":";
        fraction(nodes, cost);
        if (proof.pivot) nodes << ",\"pivot\":" << proof.pivot;
        if (proof.fold)
        {
            const auto &fold = *proof.fold;
            nodes << ",\"internal\":[" << fold.block.x << ',' << fold.block.y << "],\"groups\":[";
            for (std::size_t i = 0; i < fold.groups.size(); ++i)
            {
                if (i) nodes << ',';
                nodes << "{\"head\":";
                json::integers(nodes, fold.groups[i].head);
                nodes << ",\"ids\":";
                json::integers(nodes, fold.groups[i].ids);
                nodes << '}';
            }
            nodes << ']';
        }
        if (proof.guard)
        {
            auto [x, y, id] = *proof.guard;
            nodes << ",\"guard\":[" << x << ',' << y << ',' << id << ']';
        }
        if (proof.kind == "cover")
        {
            nodes << ",\"variables\":";
            json::integers(nodes, proof.variables);
        }
        if (proof.kind != "call")
        {
            nodes << ",\"alternatives\":[";
            for (std::size_t i = 0; i < children.size(); ++i)
            {
                if (i) nodes << ',';
                const auto &alt = proof.alternatives[i];
                nodes << "{\"child\":" << children[i] << ",\"powers\":[-" << alt.decrease
                      << "],\"offset\":";
                json::expression(nodes, alt.offset);
                if (proof.kind == "cover")
                {
                    nodes << ",\"rows\":";
                    json::integers(nodes, alt.rows);
                }
                nodes << '}';
            }
            nodes << ']';
        }
        nodes << "}\n";
        return last;
    }

    Id coverage(const BalancedCoverage &item, std::vector<TailChoice> &path)
    {
        if (!item.inspected_clause)
        {
            auto drops = branching_vector(item.proof);
            if (drops.empty() || *std::min_element(drops.begin(), drops.end()) == 0 ||
                evaluate(from_vector(drops), {q}) > 1)
            {
                ++open;
                std::cerr << "{\"family\":\"balanced22\",\"path\":[";
                for (std::size_t i = 0; i < path.size(); ++i)
                {
                    if (i) std::cerr << ',';
                    json::choice(std::cerr, path[i]);
                }
                std::cerr << "],\"vector\":";
                json::integers(std::cerr, drops);
                std::cerr << "}\n";
                return 0;
            }
            return strategy(item.proof);
        }
        std::vector<Id> children;
        for (const auto &child : item.children)
        {
            path.push_back(child.choice);
            children.push_back(coverage(child, path));
            path.pop_back();
        }
        nodes << "{\"id\":" << ++last << ",\"kind\":\"inspect\",\"clause\":"
              << item.inspected_clause << ",\"children\":[";
        for (std::size_t i = 0; i < children.size(); ++i)
        {
            if (i) nodes << ',';
            nodes << "{\"choice\":";
            json::choice(nodes, item.children[i].choice);
            nodes << ",\"child\":" << children[i] << '}';
        }
        nodes << "]}\n";
        return last;
    }

public:
    Writer(const Target &target, bool folds) : q(target.numerator, target.denominator), folds(folds) {}

    int run(const Target &target, unsigned depth, unsigned inspections)
    {
        nodes << "{\"kind\":\"header\",\"format\":\"local-proof-v2\",";
        if (folds)
            nodes << "\"profile\":\"weighted-fold-v2\",\"objective\":\"maximize-reward\",";
        else nodes << "\"profile\":\"weighted-compat-v1\",";
        nodes << "\"bases\":{\"q\":";
        fraction(nodes, q);
        nodes << "},\"features\":[\"m\"],\"origin\":\"derived\",\"depth\":" << depth
              << ",\"inspections\":" << inspections << "}\n";
        std::ostringstream root;
        root << "{\"kind\":\"dispatcher\",\"strict\":[";
        bool first = true;
        for (const Vector &v : {Vector{3, 2}, Vector{4, 1}})
        {
            if (!first) root << ',';
            first = false;
            auto cost = evaluate(from_vector(v), {q});
            if (cost > 1)
            {
                ++open;
                std::cerr << "{\"family\":\"strict\",\"vector\":";
                json::integers(std::cerr, v);
                std::cerr << "}\n";
            }
            fraction(root, cost);
        }
        root << "],\"cases\":[";
        std::ostringstream stats;
        auto audit = audit_balanced(target, inspections, depth, stats, folds);
        std::vector<TailChoice> path;
        auto balanced = coverage(audit.coverage, path);
        root << "{\"family\":\"balanced22\",\"child\":" << balanced << '}';
        for (const auto &item : baseline_cases())
        {
            if (item.balanced) continue;
            const CostTable costs(target, item.formula.clauses.size());
            auto proof = search(item, costs, depth, folds);
            std::ostringstream key;
            key << "{\"family\":\"minority21\",\"neighbor_positive\":" << item.neighbor_positive
                << ",\"placements\":";
            json::integers(key, item.placements);
            auto drops = branching_vector(proof);
            if (!costs.accepts(drops))
            {
                ++open;
                std::cerr << key.str() << ",\"vector\":";
                json::integers(std::cerr, drops);
                std::cerr << "}\n";
            }
            else root << ',' << key.str() << ",\"child\":" << strategy(proof) << '}';
        }
        if (open) return 1;
        nodes << "{\"kind\":\"terminal\",\"id\":" << ++last << ",\"lemma\":\"matching-v1\"}\n";
        root << "],\"terminal\":" << last << ",\"id\":" << last + 1 << "}\n";
        std::cout << nodes.str() << root.str() << "{\"kind\":\"root\",\"child\":" << last + 1 << "}\n";
        return std::cout ? 0 : 1;
    }
};
} // namespace

int generate_v2(int argc, const char *argv[])
{
    // The public command lets Python verify the buffered worker output before publication.
    if (std::string(argv[1]) == "generate-v2")
    {
        auto executable = std::filesystem::canonical(
            std::filesystem::exists("/proc/self/exe") ? "/proc/self/exe" : argv[0]);
        auto driver = executable.parent_path() / "generate_certificate_v2.py";
        std::vector<const char *> args{"python3", driver.c_str(), executable.c_str()};
        args.insert(args.end(), argv + 2, argv + argc);
        args.push_back(nullptr);
        execvp("python3", const_cast<char **>(args.data()));
        throw std::runtime_error("cannot start python3");
    }
    if (argc != 6) throw std::invalid_argument("invalid v2 worker arguments");
    auto target = parse_target(argv[2]);
    if (target.sqrt2) throw std::invalid_argument("v2 requires a rational target");
    target.use_measure = true;
    bool folds = std::string(argv[5]) == "weighted-fold-v2";
    if (!folds && std::string(argv[5]) != "weighted-compat-v1")
        throw std::invalid_argument("unknown profile");
    auto count = [](const std::string &s) {
        if (s.size() != 1 || s[0] < '0' || s[0] > '3') throw std::invalid_argument("expected 0..3");
        return unsigned(s[0] - '0');
    };
    return Writer(target, folds).run(target, count(argv[3]), count(argv[4]));
}
} // namespace weighted
