// Measure exactly what restricting the last step to whole orbits would cost.
Mask nextImage(Mask x, int n) {
    Mask e = x >> 56;
    Mask y = (n == 57 ? e : ((e << 1) & 15) | (e >> 3)) << 56;
    for (int i = 0; i < 56; ++i) if (x & bit(i)) {
        int p = (8*(i%7) + i/7 + 55) % 56;
        y |= bit(7*(p%8) + p/8);
    }
    return y;
}

void orbitAudit(const std::vector<Mask> &rows, int core, int n,
                const std::vector<Mask> &result) {
    std::set<Mask> unused(rows.begin()+core, rows.end());
    std::vector<std::vector<Mask>> allowed;
    while (!unused.empty()) {
        Mask x = *unused.begin();
        std::vector<Mask> orbit;
        bool compatible = true;
        int kept = 0;
        do {
            if (!unused.erase(x)) throw std::runtime_error("incomplete orbit");
            for (Mask y : orbit) if (__builtin_popcountll(x & y) > 3) compatible = false;
            kept += std::binary_search(result.begin(), result.end(), x);
            orbit.push_back(x);
            x = nextImage(x, n);
        } while (x != orbit.front());
        std::cerr << "orbit " << orbit.size() << " compatible " << compatible
                  << " selected " << kept << '\n';
        if (compatible) allowed.push_back(orbit);
    }
    if (allowed.size() > 20) throw std::runtime_error("too many orbit subsets");
    std::size_t maximum = 0;
    for (Mask subset = 0; subset < bit(allowed.size()); ++subset) {
        std::vector<Mask> chosen;
        bool ok = true;
        for (std::size_t i = 0; i < allowed.size(); ++i) if (subset & bit(i))
            for (Mask x : allowed[i]) {
                for (Mask y : chosen) if (__builtin_popcountll(x & y) > 3) ok = false;
                chosen.push_back(x);
            }
        if (ok) maximum = std::max(maximum, chosen.size());
    }
    std::cerr << n << " maximum addition in complete orbits " << maximum << '\n';
    if (maximum != (n == 57 ? 56u : 8u)) throw std::runtime_error("orbit comparison");
}
