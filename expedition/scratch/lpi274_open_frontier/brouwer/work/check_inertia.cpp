// Prints inertia(M(p/r)) for pseudorandom weighted graphs, to be compared with check_inertia.py.
// Class masks need not be twin-reduced here, so singular matrices and zero diagonals are frequent.
#define main bfs_main
#include "bfs_exact.cpp"
#undef main
#include <random>
int main() {
    std::mt19937_64 r(20261221);
    for (int it = 0; it < 6000; it++) {
        W g{};
        g.c = 2 + (int)(r() % 9);
        for (int i = 0; i < g.c; i++) {
            g.m[i] = 1 + (int)(r() % 3);
            for (int j = 0; j < i; j++) if (r() % 100 < 45) g.a[i] |= 1u << j, g.a[j] |= 1u << i;
        }
        i64 q = it % 3 == 0 ? 1 : it % 3 == 1 ? 2 : 1000000000, p = q > 2 ? (i64)(r() % 14000000000ULL) : (i64)(r() % (14 * (u64)q));
        Inertia a = inertia(g, p, q);
        std::printf("%d", g.c);
        for (int i = 0; i < g.c; i++) std::printf(" %d %u", g.m[i], g.a[i]);
        std::printf(" %lld %lld %d %d\n", (long long)p, (long long)q, a.neg, a.zero);
    }
}
