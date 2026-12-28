#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>

using Block = std::array<int,4>;

unsigned encode(const Block &v) {
    unsigned mask = 0;
    unsigned largest = 0;
    for (unsigned i = 0; i < v.size(); ++i) {
        if (v[i] < 0) mask |= 1U << i;
        if (std::abs(static_cast<long long>(v[i])) >
            std::abs(static_cast<long long>(v[largest]))) largest = i;
    }
    return (largest << 4) | mask;
}

Block numerator(unsigned label) {
    Block out{};
    for (unsigned i = 0; i < out.size(); ++i) {
        int mag = (label >> 4) == i ? 109 : 45;
        out[i] = ((label >> i) & 1) ? -mag : mag;
    }
    return out;
}

int dot(const Block &v, const Block &w) {
    return std::inner_product(v.begin(),v.end(),w.begin(),0);
}

int main() {
    std::ifstream f("deliverable/points.txt");
    std::array<Block,64> code;
    for (int k = 0; k < 112; ++k) {
        Block v;
        for (auto& t : v) if (!(f >> t)) throw std::runtime_error("input");
        if (k < 48) continue;
        unsigned ix = k-48;
        if (numerator(ix) != v || encode(v) != ix) throw std::runtime_error("round-trip");
        code[ix] = v;
    }
    int ties = 0, tested = 0, equality = 0;
    for (int a = -8; a <= 8; ++a) for (int b = -8; b <= 8; ++b)
    for (int c = -8; c <= 8; ++c) for (int d = -8; d <= 8; ++d) {
        Block v{a,b,c,d};
        if (!dot(v,v)) continue;
        ++tested;
        int score = dot(v,code[encode(v)]), equal = 0;
        for (auto& w : code) {
            if (dot(v,w) > score) throw std::runtime_error("support");
            if (dot(v,w) == score) ++equal;
        }
        if (equal > 1) ++ties;
        int slack = score*score - 11858*dot(v,v);
        if (slack < 0) throw std::runtime_error("cover");
        if (slack == 0) ++equality;
    }
    std::cout << "64 round trips, " << tested << " inputs, " << ties << " ties, "
              << equality << " worst cases\n";
}
