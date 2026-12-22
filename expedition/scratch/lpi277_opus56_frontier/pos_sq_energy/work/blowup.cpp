// Annealed local search over mixed blowups H(w; type): each class is a clique (type 1) or independent (type 0).
// Spectrum = quotient spectrum plus (-1)^(w-1) for each clique class and 0^(w-1) for each independent class.
#include <mutex>
#include <thread>
#include "common.hpp"
int main(int argc, char** argv) {
  double secs = argc > 1 ? std::atof(argv[1]) : 40; std::mutex mu; vector<std::thread> th;
  struct Best { double v = 1e18; std::string s; }; Best B[3];
  for (unsigned t = 0; t < 12; t++) th.emplace_back([&, t] {
    std::mt19937_64 r(1000 + t); Work wk; auto t0 = std::chrono::steady_clock::now(); Best L[3]; int mode = static_cast<int>(t % 3);
    auto U = [&] { return static_cast<double>(r() >> 11) * 0x1p-53; };
    struct S { int k; std::array<u32, 10> adj; std::array<int, 10> w, ty; };
    auto score = [&](const S& s) -> double {
      int k = s.k; u32 full = (1u << k) - 1, seen = 1, fr = 1; while (fr) { int v = std::countr_zero(fr); fr &= fr - 1; u32 nw = s.adj[static_cast<size_t>(v)] & ~seen; seen |= nw; fr |= nw; }
      if (seen != full) return 1e9;
      wk.a.assign(static_cast<size_t>(k * k), 0.0); double n = 0, ex = 0, m = 0; bool tree = true;
      for (int i = 0; i < k; i++) { size_t I = static_cast<size_t>(i); double wi = s.w[I]; n += wi;
        if (s.ty[I]) { ex += wi - 1; wk.a[I * static_cast<size_t>(k) + I] = wi - 1; m += wi * (wi - 1) / 2; }
        for (int j = 0; j < i; j++) if ((s.adj[I] >> j) & 1) { double wj = s.w[static_cast<size_t>(j)]; m += wi * wj; double x = std::sqrt(wi * wj); wk.a[static_cast<size_t>(i * k + j)] = wk.a[static_cast<size_t>(j * k + i)] = x; } }
      if (m > n - 0.5) tree = false;
      SE e = energies(wk, k);
      if (mode == 2) { // Bollobas-Nikiforov ratio, non-complete, omega>=3
        std::array<u32, 10> q = s.adj; int om = 0;
        for (u32 c = 1; c <= full; c++) { bool ok = true; int sz = 0; for (u32 x = c; x && ok; x &= x - 1) { int v = std::countr_zero(x); if ((q[static_cast<size_t>(v)] | (1u << v) | ~c) != ~0u) ok = false; sz += s.ty[static_cast<size_t>(v)] ? s.w[static_cast<size_t>(v)] : 1; } if (ok) om = std::max(om, sz); }
        if (om < 3 || m > n * (n - 1) / 2 - 0.5) return 1e9;
        double l2 = ex > 0 ? std::max(e.l2, k > 1 ? e.l2 : -1.0) : std::max(e.l2, 0.0); if (l2 < 0 && n > k) { bool ind = false; for (int i = 0; i < k; i++) if (!s.ty[static_cast<size_t>(i)] && s.w[static_cast<size_t>(i)] > 1) ind = true; if (ind) l2 = 0; }
        return -(e.l1 * e.l1 + l2 * l2) / (2 * (1 - 1.0 / om) * m); }
      if (tree || m > n * (n - 1) / 2 - 0.5) return 1e9;
      return mode == 0 ? e.sp - (n - 1) : e.sm + ex - (n - 1); };
    auto str = [&](const S& s) { std::string o = "w/type="; for (int i = 0; i < s.k; i++) o += std::to_string(s.w[static_cast<size_t>(i)]) + (s.ty[static_cast<size_t>(i)] ? "K " : "I "); o += "edges="; for (int i = 0; i < s.k; i++) for (int j = 0; j < i; j++) if ((s.adj[static_cast<size_t>(i)] >> j) & 1) o += std::to_string(j) + "-" + std::to_string(i) + " "; return o; };
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < secs) {
      S s{}; s.k = 3 + static_cast<int>(r() % 7); int cap = (r() % 2) ? 12 : 400;
      for (int i = 0; i < s.k; i++) { size_t I = static_cast<size_t>(i); s.w[I] = 1 + static_cast<int>(r() % 6); s.ty[I] = r() % 2; if (i) { int j = static_cast<int>(r() % static_cast<unsigned>(i)); s.adj[I] |= 1u << j; s.adj[static_cast<size_t>(j)] |= 1u << i; } }
      double c = score(s), T = 1; if (mode == 2) T = 0.05;
      for (int it = 0; it < 6000; it++, T *= 0.9985) { S q = s; size_t i = r() % static_cast<unsigned>(s.k), j = r() % static_cast<unsigned>(s.k); int a = static_cast<int>(r() % 4);
        if (a == 0 && i != j) { q.adj[i] ^= 1u << j; q.adj[j] ^= 1u << i; } else if (a == 1) q.ty[i] ^= 1; else if (a == 2) q.w[i] = std::clamp(q.w[i] + (r() % 2 ? 1 : -1), 1, cap); else q.w[i] = std::clamp(static_cast<int>(q.w[i] * (0.5 + 1.5 * U())), 1, cap);
        double d = score(q); if (d < c || U() < std::exp((c - d) / T)) { s = q; c = d; if (c < L[mode].v) { L[mode].v = c; L[mode].s = str(s); } } }
    }
    std::lock_guard<std::mutex> l(mu); if (L[mode].v < B[mode].v) B[mode] = L[mode];
  });
  for (auto& x : th) x.join();
  const char* nm[3] = {"min s+-(n-1), non-tree", "min s--(n-1), non-tree non-complete", "max BN ratio (negated), omega>=3 non-complete"};
  for (int i = 0; i < 3; i++) std::printf("%s: %.12f  %s\n", nm[i], B[i].v, B[i].s.c_str());
}
