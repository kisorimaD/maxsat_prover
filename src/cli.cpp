#include "cli.h"
#include "residual_search.h"
#include "cnf.h"

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <set>
#include <stdexcept>

namespace {
using namespace weighted;
using Row = std::vector<std::string>;
using Names = std::map<int, std::string>;

template<class T>
std::string plain(const T &value)
{
    std::ostringstream out;
    out << value;
    return out.str();
}

std::string variable(int id, const Names &names)
{
    if (auto named = names.find(id); named != names.end()) return named->second;
    auto fallback = "v" + std::to_string(id);
    auto used = [&](const std::string &name) {
        return std::any_of(names.begin(), names.end(), [&](const auto &entry) { return entry.second == name; });
    };
    if (id > 0 && id <= 4)
    {
        auto usual = std::string(1, "xyzt"[id - 1]);
        if (!used(usual)) return usual;
    }
    while (used(fallback)) fallback += '_';
    return fallback;
}

std::string literal(int lit, const Names &names)
{
    return (lit < 0 ? "¬" : "") + variable(std::abs(lit), names);
}

std::string weight(const Weight &value)
{
    if (value.kind == Weight::constant) return plain(value.value);
    if (value.kind == Weight::symbol) return "w" + std::to_string(value.parameter);
    std::string result;
    if (value.kind == Weight::minimum) result = "min(";
    else if (value.kind == Weight::maximum) result = "max(";
    for (std::size_t i = 0; i < value.args.size(); ++i)
    {
        if (i) result += value.kind == Weight::sum ? " + " : ", ";
        auto term = weight(value.args[i]);
        if (value.kind != Weight::sum && value.args[i].kind == Weight::sum) term = '(' + term + ')';
        result += term;
    }
    if (value.kind != Weight::sum) result += ')';
    return result;
}

std::string vector_text(const Vector &vector)
{
    std::string result = "[";
    for (std::size_t i = 0; i < vector.size(); ++i)
    {
        if (i) result += ",";
        result += std::to_string(vector[i]);
    }
    return result + ']';
}

std::string target_text(const Target &target)
{
    return target.sqrt2 ? "√2" : plain(target.numerator) + '/' + plain(target.denominator);
}

void print_cnf(std::ostream &out, const Formula &formula, const Names &names)
{
    if (formula.clauses.empty()) out << "∅";
    for (std::size_t i = 0; i < formula.clauses.size(); ++i)
    {
        if (i) out << ' ';
        const auto &clause = formula.clauses[i];
        out << "( ";
        bool first = true;
        auto term = [&](const std::string &text) {
            if (!first) out << " ∨ ";
            out << text;
            first = false;
        };
        for (int lit : clause.literals) term(literal(lit, names));
        for (const auto &tail : clause.tails)
            term("T" + std::to_string(tail.id) + (tail.nonempty ? "+" : ""));
        out << " )[" << weight(clause.weight) << ']';
    }
    out << '\n';
}

void pretty_branch_print(std::ostream &out, const Formula &formula, const Names &names)
{
    print_cnf(out, formula, names);
    const auto stats = occurrences(formula);
    if (stats.empty() || stats.size() > MAX_GROUP_VARIABLES) return;

    std::map<int, std::size_t> id2ind;
    for (const auto &[id, _] : stats)
    {
        id2ind.emplace(id, id2ind.size());
        out << variable(id, names) << '\t';
    }
    for (const auto &clause : formula.clauses) out << clause.id << '\t';
    out << '\n';

    const auto k = id2ind.size();
    for (std::size_t mask = 0; mask < (1u << k); ++mask)
    {
        for (std::size_t i = 0; i < k; ++i) out << ((mask >> i) & 1u) << '\t';
        for (const auto &clause : formula.clauses)
        {
            bool satisfied = std::any_of(clause.literals.begin(), clause.literals.end(), [&](int lit) {
                return bool((mask >> id2ind.at(std::abs(lit))) & 1u) == (lit > 0);
            });
            out << (satisfied ? "YES" : clause.tails.empty() ? "NO" : "?") << '\t';
        }
        out << '\n';
    }
}

// A diagnostic only; target acceptance uses exact arithmetic in CostTable.
long double branching_factor(const Vector &vector)
{
    if (vector.empty() || std::find(vector.begin(), vector.end(), 0) != vector.end())
        return std::numeric_limits<long double>::infinity();
    long double lo = 1, hi = vector.size();
    // q=k is an upper bound for k leaves, since every decrease is at least 1.
    for (int i = 0; i < 64; ++i)
    {
        auto q = (lo + hi) / 2;
        long double cost = 0;
        for (auto decrease : vector) cost += std::pow(q, -static_cast<long double>(decrease));
        if (cost > 1) lo = q;
        else hi = q;
    }
    return hi;
}

std::string factor_text(long double factor)
{
    std::ostringstream out;
    out << std::setprecision(11) << factor;
    return out.str();
}

unsigned natural(const std::string &text, unsigned limit, const char *what)
{
    if (text.empty() || text.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument(what);
    auto value = std::stoul(text);
    if (value > limit) throw std::invalid_argument(what);
    return static_cast<unsigned>(value);
}

void help(std::ostream &out)
{
    out << "Список команд:\n"
           "  add NAME P N ANY|SINGLETON  задать корневой шаблон\n"
           "  addlit P N ANY|SINGLETON    добавить класс для addpos\n"
           "  sv [MASK]                   выбрать классы по маске 0/1\n"
           "  addpos NAME                 затем две строки: обязательные и запрещённые литералы (-x = ¬x)\n"
           "  set TARGET                  порог: sqrt2, NUM/DEN или десятичное число\n"
           "  depth N                     дополнительные ветвления (0..3)\n"
           "  branch / simple_branch     отсеять разобранные случаи с группировкой / без неё\n"
           "  target I / drop I           оставить только формулу I / убрать формулу I\n"
           "  head N / print I / printall вывести формулы; отсчёт индексов с нуля\n"
           "  printworst / stats          худшая формула / минимум и максимум branching factor\n"
           "  empty_divide I [CLAUSE]     разделить хвост: пустой / непустой (-1 — все формулы)\n"
           "  factor                     затем строка с вектором уменьшений\n"
           "  help / exit                 справка / выход\n";
}

class Session {
    std::ostream &out;
    Target target = parse_target("13803/10000");
    unsigned depth = 3;
    bool root_initialized = false;
    std::vector<Formula> cur;
    Names names;
    std::vector<ExposureDegree> possible{{1, 2}, {2, 1}, {2, 2}, {3, 1}, {1, 3}};
    std::vector<ExposureDegree> active = possible;

    Proof analyze(const Formula &formula) const
    {
        return search(formula, CostTable(target, formula.clauses.size()), depth);
    }

    void filter(bool grouped)
    {
        auto count = cur.size();
        cur.erase(std::remove_if(cur.begin(), cur.end(), [&](const Formula &formula) {
            CostTable costs(target, formula.clauses.size());
            return costs.accepts(branching_vector(search(formula, costs, depth, grouped)));
        }), cur.end());
        out << "Было отфильтровано [" << count - cur.size() << "] вариантов.\n";
    }

    void branch(bool grouped)
    {
        out << "Начинается примитивная фильтрация\n";
        filter(false);
        if (grouped && !cur.empty())
        {
            out << "Начинается фильтрация с группировкой\n";
            filter(true);
        }
        out << "Осталось [" << cur.size() << "]\n";
    }

    void print(std::size_t index, const Proof &proof)
    {
        out << "Formula: " << index << '\n';
        pretty_branch_print(out, proof.formula, names);
        out << "Branch vector: " << vector_text(branching_vector(proof)) << '\n'
            << "Branching factor: " << factor_text(branching_factor(branching_vector(proof))) << "\n\n";
    }

    void worst()
    {
        if (cur.empty()) { out << "Нет вариантов для анализа.\n"; return; }
        std::size_t index = 0;
        auto best = analyze(cur.front());
        auto maximum = branching_factor(branching_vector(best));
        for (std::size_t i = 1; i < cur.size(); ++i)
        {
            auto proof = analyze(cur[i]);
            auto factor = branching_factor(branching_vector(proof));
            if (factor > maximum)
            {
                maximum = factor;
                index = i;
                best = std::move(proof);
            }
        }
        print(index, best);
    }

    void stats()
    {
        if (cur.empty()) { out << "Нет вариантов для анализа.\n"; return; }
        long double minimum = std::numeric_limits<long double>::infinity(), maximum = 0;
        for (const auto &formula : cur)
        {
            auto factor = branching_factor(branching_vector(analyze(formula)));
            minimum = std::min(minimum, factor);
            maximum = std::max(maximum, factor);
        }
        out << "Статистика по " << cur.size() << " вариантам:\n"
            << "Минимальный Branching Factor: " << factor_text(minimum) << '\n'
            << "Максимальный Branching Factor: " << factor_text(maximum) << '\n';
    }

    static void validate_name(const std::string &name)
    {
        if (name.empty() || (!std::isalpha(static_cast<unsigned char>(name.front())) && name.front() != '_') ||
            !std::all_of(name.begin(), name.end(), [](unsigned char ch) { return std::isalnum(ch) || ch == '_'; }))
            throw std::invalid_argument("имя переменной должно начинаться с буквы или _ и состоять из букв, цифр или _");
    }

    std::set<int> manual_ids() const
    {
        std::set<int> ids;
        for (const auto &[id, _] : names) ids.insert(id);
        for (const auto &formula : cur)
            for (const auto &[id, _] : occurrences(formula)) ids.insert(id);
        return ids;
    }

    static int fresh_id(const std::set<int> &ids)
    {
        return ids.empty() ? 1 : *ids.rbegin() + 1;
    }

    std::vector<Formula> exposure(const Formula &formula, std::size_t index, int fresh) const
    {
        if (occurrences(formula).size() >= MAX_GROUP_VARIABLES)
            throw std::invalid_argument("достигнут лимит раскрытых переменных");
        std::vector<Formula> children;
        refine_tail(formula, index, fresh, active,
            [&](const TailChoice &, Formula child) { children.push_back(std::move(child)); });
        return children;
    }

    void addpos(const std::string &name, std::istream &input)
    {
        std::string required, forbidden;
        if (!std::getline(input, required) || !std::getline(input, forbidden))
            throw std::invalid_argument("после addpos нужны две строки: обязательные и запрещённые литералы");
        if (!root_initialized) throw std::invalid_argument("сначала создайте шаблон командой add");
        if (cur.empty()) { out << "Нет вариантов для раскрытия.\n"; return; }
        validate_name(name);
        const auto ids = manual_ids();
        std::map<std::string, int> by_name;
        for (int id : ids) by_name.emplace(variable(id, names), id);
        if (by_name.count(name) || std::any_of(names.begin(), names.end(), [&](const auto &entry) {
                return entry.second == name;
            })) throw std::invalid_argument("имя переменной уже занято: " + name);
        auto literals = [&](const std::string &line) {
            std::istringstream stream(line);
            std::vector<int> result;
            for (std::string token; stream >> token; )
            {
                const bool negative = token.front() == '-';
                std::string key = negative ? token.substr(1) : token;
                auto found = by_name.find(key);
                if (found == by_name.end()) throw std::invalid_argument("неизвестная переменная: " + key);
                result.push_back(negative ? -found->second : found->second);
            }
            return result;
        };
        const auto need = literals(required), exclude = literals(forbidden);
        const int fresh = fresh_id(ids);
        std::vector<Formula> next;
        bool matched = false;
        for (const auto &formula : cur)
        {
            auto selected = std::find_if(formula.clauses.begin(), formula.clauses.end(), [&](const Clause &clause) {
                if (clause.literals.empty() || clause.tails.empty()) return false;
                auto has = [&](int lit) {
                    return std::find(clause.literals.begin(), clause.literals.end(), lit) != clause.literals.end();
                };
                return std::all_of(need.begin(), need.end(), has) && std::none_of(exclude.begin(), exclude.end(), has);
            });
            if (selected == formula.clauses.end()) next.push_back(formula);
            else
            {
                auto children = exposure(formula, selected - formula.clauses.begin(), fresh);
                next.insert(next.end(), std::make_move_iterator(children.begin()), std::make_move_iterator(children.end()));
                matched = true;
            }
        }
        if (matched)
        {
            names.emplace(fresh, name);
            cur = std::move(next);
        }
        out << "В текущем рассмотрении [" << cur.size() << "] вариантов.\n";
    }

    void divide(const std::string &index, const std::optional<Id> &clause_id)
    {
        const bool all = index == "-1";
        auto selected = all ? 0u : natural(index, 1000000, "ожидается индекс или -1");
        if (!all && selected >= cur.size()) throw std::invalid_argument("формулы с таким индексом нет");
        std::vector<Formula> next;
        std::size_t changed = 0;
        for (std::size_t i = 0; i < cur.size(); ++i)
        {
            const auto &formula = cur[i];
            std::optional<TailSplit> children;
            if (all || i == selected)
            {
                if (clause_id)
                {
                    auto clause = std::find_if(formula.clauses.begin(), formula.clauses.end(),
                        [&](const Clause &c) { return c.id == *clause_id; });
                    if (clause != formula.clauses.end()) children = split_tail(formula, clause - formula.clauses.begin());
                    if (!all && !children) throw std::invalid_argument("в этой клаузе нет произвольного хвоста для разбиения");
                }
                else children = empty_divide(formula, CostTable(target, formula.clauses.size()), depth);
            }
            if (children)
            {
                next.push_back(std::move(children->first));
                next.push_back(std::move(children->second));
                ++changed;
            }
            else next.push_back(formula);
        }
        if (changed)
        {
            cur = std::move(next);
        }
        out << "empty_divide успешно применён к " << changed << " формулам.\n"
            << "Теперь в рассмотрении [" << cur.size() << "] вариантов.\n";
    }

    std::size_t index(const std::string &text) const
    {
        auto i = natural(text, 1000000, "ожидается индекс формулы");
        if (i >= cur.size()) throw std::invalid_argument("формулы с таким индексом нет");
        return i;
    }

    static ExposureDegree read_degree(const Row &words, std::size_t start)
    {
        const auto &kind = words[start + 2];
        bool singleton = kind == "singleton" || kind == "SINGLETON";
        if (!singleton && kind != "any" && kind != "ANY" && kind != "a")
            throw std::invalid_argument("ожидается ANY или SINGLETON");
        auto p = natural(words[start], 30, "ожидается степень");
        auto n = natural(words[start + 1], 30, "ожидается степень");
        if (!p || !n || p + n > 30 || (singleton && n != 1))
            throw std::invalid_argument("неверные степени; SINGLETON требует отрицательную степень 1");
        return {static_cast<int>(p), static_cast<int>(n), singleton};
    }

    void addlit(ExposureDegree degree)
    {
        auto same = [&](const ExposureDegree &other) {
            return degree.positive == other.positive && degree.negative == other.negative &&
                   degree.singleton == other.singleton;
        };
        if (std::none_of(possible.begin(), possible.end(), same)) possible.push_back(degree);
        if (std::none_of(active.begin(), active.end(), same)) active.push_back(degree);
    }

    void show_degrees() const
    {
        for (const auto &degree : possible)
            out << degree.positive << ' ' << degree.negative << ' '
                << (degree.singleton ? "SINGLETON" : "ANY") << '\n';
    }

public:
    explicit Session(std::ostream &out) : out(out) {}

    bool command(const Row &words, std::istream &input)
    {
        const auto &arg = words.front();
        const auto n = words.size() - 1;
        auto arity = [&](std::size_t required, std::size_t allowed) {
            if (n < required || n > allowed) throw std::invalid_argument("неверное число аргументов; см. help");
        };
        if (arg == "exit" || arg == "quit") { arity(0, 0); return false; }
        if (arg == "help") { arity(0, 0); help(out); }
        else if (arg == "set")
        {
            arity(1, 1);
            target = parse_target(words[1]);
            out << "C = " << target_text(target) << '\n';
        }
        else if (arg == "depth") { arity(1, 1); depth = natural(words[1], 3, "ожидается число 0..3"); }
        else if (arg == "branch" || arg == "simple_branch") { arity(0, 0); branch(arg == "branch"); }
        else if (arg == "stats") { arity(0, 0); stats(); }
        else if (arg == "worst" || arg == "printworst") { arity(0, 0); worst(); }
        else if (arg == "print")
        {
            arity(1, 1);
            auto i = index(words[1]);
            print(i, analyze(cur[i]));
        }
        else if (arg == "printall")
        {
            arity(0, 0);
            for (std::size_t i = 0; i < cur.size(); ++i) print(i, analyze(cur[i]));
        }
        else if (arg == "head")
        {
            arity(1, 1);
            auto count = natural(words[1], 1000000, "ожидается количество формул");
            for (std::size_t i = 0; i < std::min<std::size_t>(count, cur.size()); ++i)
                print_cnf(out, cur[i], names);
        }
        else if (arg == "target" || arg == "drop")
        {
            arity(1, 1);
            auto i = index(words[1]);
            if (arg == "drop") cur.erase(cur.begin() + i);
            else
            {
                auto keep = std::move(cur[i]);
                cur.clear();
                cur.push_back(std::move(keep));
            }
        }
        else if (arg == "add")
        {
            arity(4, 4);
            if (root_initialized) throw std::invalid_argument("инициализировать корень можно только один раз; используйте addpos");
            validate_name(words[1]);
            auto [p, n, singleton] = read_degree(words, 2);
            cur.push_back(root_formula(p, n, singleton));
            names = {{1, words[1]}};
            root_initialized = true;
            out << "В текущем рассмотрении [1] вариантов.\n";
        }
        else if (arg == "addlit") { arity(3, 3); addlit(read_degree(words, 1)); }
        else if (arg == "sv")
        {
            arity(0, 1);
            show_degrees();
            std::string mask;
            if (n) mask = words[1];
            else if (!std::getline(input, mask)) throw std::invalid_argument("ожидается маска 0/1");
            if (mask.size() != possible.size() || mask.find_first_not_of("01") != std::string::npos)
                throw std::invalid_argument("ожидается маска из " + std::to_string(possible.size()) + " символов 0/1");
            active.clear();
            for (std::size_t i = 0; i < mask.size(); ++i)
                if (mask[i] == '1') active.push_back(possible[i]);
        }
        else if (arg == "addpos") { arity(1, 1); addpos(words[1], input); }
        else if (arg == "empty_divide")
        {
            arity(1, 2);
            std::optional<Id> clause;
            if (n == 2) clause = natural(words[2], 1000000, "ожидается ID клаузы");
            divide(words[1], clause);
        }
        else if (arg == "factor")
        {
            std::vector<std::string> values(words.begin() + 1, words.end());
            if (!n)
            {
                std::string line;
                if (!std::getline(input, line)) throw std::invalid_argument("ожидается вектор уменьшений");
                std::istringstream parser(line);
                for (std::string value; parser >> value; ) values.push_back(std::move(value));
            }
            if (values.empty()) throw std::invalid_argument("ожидается вектор уменьшений");
            Vector vector;
            for (const auto &value : values) vector.push_back(natural(value, 1000000, "ожидается уменьшение"));
            out << factor_text(branching_factor(vector)) << '\n';
        }
        else throw std::invalid_argument("неизвестная команда: " + arg + "; см. help");
        return true;
    }
};
} // namespace

int run_interactive(std::istream &input, std::ostream &output, std::ostream &errors, bool prompt)
{
    Session session(output);
    if (prompt) help(output);
    std::string line;
    bool failed = false;
    while (true)
    {
        if (prompt) output << "Введите команду: " << std::flush;
        if (!std::getline(input, line)) break;
        std::istringstream parser(line);
        Row words;
        for (std::string token; parser >> token; )
        {
            if (token[0] == '#') break;
            words.push_back(std::move(token));
        }
        if (words.empty()) continue;
        try
        {
            if (!session.command(words, input)) break;
        }
        catch (const std::exception &error)
        {
            errors << "ERROR: " << error.what() << '\n';
            failed = true;
        }
    }
    return failed ? 1 : 0;
}
