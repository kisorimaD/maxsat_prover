// Same exact overlapping cover solver as src/group_cover.cpp. Input costs
// have already been scaled by one positive common denominator.
#include "cover_problem.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
#include <string>

int main() {
    using Price = boost::multiprecision::cpp_int;
    int rows, actions;
    if (!(std::cin >> rows >> actions) || rows < 1 || actions < 1) return 1;
    std::vector<cover::Candidate<Price>> candidates;
    for (int i = 0; i < actions; ++i) {
        Price price = 0;
        std::string decimal, bits;
        if (!(std::cin >> decimal >> bits) ||
            decimal.find_first_not_of("0123456789") != std::string::npos ||
            bits.size() != static_cast<std::size_t>(rows) ||
            bits.find_first_not_of("01") != std::string::npos) return 1;
        for (char digit : decimal) {
            price *= 10;
            price += digit - '0';
        }
        if (price <= 0) return 1;
        candidates.push_back({cover::RowSet(bits), price, i});
    }
    auto best = cover::minimum(rows, candidates);
    if (!best) return 2;
    for (int i : best->actions) std::cout << i << '\n';
}
