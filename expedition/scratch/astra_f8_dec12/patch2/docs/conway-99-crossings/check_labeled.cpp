// Independent exhaustive check of all 2^21 labeled seven-vertex graphs
// for the local inequality in CROSSINGS.md.
// Build: c++ -std=c++20 -O3 -Wall -Wextra -Werror check_labeled.cpp -o check_labeled
#include <algorithm>
#include <iostream>
#include <map>
#include <string>

int main() {
    unsigned counted = 0, excluded = 0;
    std::map<std::string, int> tight;
    for (unsigned mask = 0; mask < (1u << 21); ++mask) {
        int d[7] = {}, graph[7] = {}, edges = 0;
        unsigned bit = 0;
        for (int i = 0; i < 7; ++i) {
            for (int j = i + 1; j < 7; ++j, ++bit) {
                if (!(mask & (1u << bit))) continue;
                ++d[i];
                ++d[j];
                ++edges;
                graph[i] |= 1 << j;
                graph[j] |= 1 << i;
            }
        }
        if (std::count(d, d + 7, 5)) continue;
        ++counted;
        // Sum disjoint partners of each edge. Count both orders of nonedges.
        int ordered = 0, A = 0, B = 0;
        for (int i = 0; i < 7; ++i) {
            for (int j = i + 1; j < 7; ++j) {
                if (graph[i] & (1 << j)) {
                    ordered += edges + 1 - d[i] - d[j];
                } else {
                    A += 2 * (d[i] == 0 && d[j] == 0);
                    B += 2 * (d[i] <= 1 && d[j] <= 1);
                }
            }
        }
        if (std::count(d, d + 7, 0) == 2) A += 2;
        if (std::count_if(d, d + 7, [](int x) { return x <= 1; }) == 2 && B == 2) B += 2;
        // Directly count the edges left after deleting two incident axes.
        int W = 0;
        for (int i = 0; i < 7; ++i) {
            if (d[i] != 6) continue;
            for (int j = 0; j < 7; ++j) {
                if (d[j] == 6) continue;
                int k = 0;
                for (int a = 0; a < 7; ++a) {
                    if (a == i || a == j) continue;
                    for (int b = a + 1; b < 7; ++b) {
                        if (b != i && b != j && (graph[a] & (1 << b))) ++k;
                    }
                }
                if (d[j] == 1) W += k == 0 ? 0 : k == 1 ? 10 : 16;
                else W -= k == 0 ? 8 : k == 1 ? 2 : 0;
            }
        }
        if (!std::count(d, d + 7, 6)) W = -8 * std::count(d, d + 7, 1);
        int slack = 18 * ordered + 8 * A + 6 * B + W - 120 * edges + 600;
        if (slack > 0) continue;
        std::string list;
        std::sort(d, d + 7);
        for (int i : d) list += char('0' + i);
        if (slack < 0) {
            if (list != "0044444" || slack != -4) return 1;
            ++excluded;
        } else {
            ++tight[list];
        }
    }
    std::cout << "labeled " << (1u << 21) << " without 5 " << counted
              << " excluded " << excluded << '\n';
    for (auto [s, c] : tight) std::cout << s << " " << c << '\n';
    const std::map<std::string, int> expected{
        {"1111226", 105}, {"1112236", 420}, {"1122246", 420}, {"2222266", 21}
    };
    return tight != expected || excluded != 21 || counted != 1142968;
}
