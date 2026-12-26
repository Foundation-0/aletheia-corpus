// Exhaustive sweep over all graphs on n<=N vertices (N<=10).
// Levels up to N-1 are generated up to isomorphism; the last level is every one-vertex extension
// of every (N-1)-vertex graph (labelled duplicates allowed, no graph missed).
#include <atomic>
#include <mutex>
#include <thread>
#include <map>
#include "common.hpp"
using G = std::array<u32, 10>;
static u64 pack(const G& g, int n) { u64 r = 0; int b = 0; for (int i = 1; i < n; i++) for (int j = 0; j < i; j++, b++) if ((g[size_t(i)] >> j) & 1) r |= 1ULL << b; return r; }
static G unpack(u64 r, int n) { G g{}; int b = 0; for (int i = 1; i < n; i++) for (int j = 0; j < i; j++, b++) if ((r >> b) & 1) { g[size_t(i)] |= 1u << j; g[size_t(j)] |= 1u << i; } return g; }
struct Canon {
  int n; const G* g; u64 best;
  using Cells = vector<u32>;
  void refine(Cells& c) const {
    bool ch = true;
    while (ch) {
      ch = false;
      for (size_t s = 0; s < c.size() && !ch; s++)
        for (size_t t = 0; t < c.size() && !ch; t++) {
          if (std::popcount(c[t]) == 1) continue;
          std::map<int, u32> m;
          for (u32 x = c[t]; x; x &= x - 1) { int v = std::countr_zero(x); m[std::popcount((*g)[size_t(v)] & c[s])] |= 1u << v; }
          if (m.size() > 1) {
            Cells nc(c.begin(), c.begin() + long(t));
            for (auto& kv : m) nc.push_back(kv.second);
            nc.insert(nc.end(), c.begin() + long(t) + 1, c.end());
            c.swap(nc); ch = true;
          }
        }
    }
  }
  void rec(Cells c) {
    refine(c);
    size_t t = 0;
    while (t < c.size() && std::popcount(c[t]) == 1) t++;
    if (t == c.size()) {
      std::array<int, 10> pos{};
      for (size_t i = 0; i < c.size(); i++) pos[i] = std::countr_zero(c[i]);
      G h{};
      for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (((*g)[size_t(pos[size_t(i)])] >> pos[size_t(j)]) & 1) h[size_t(i)] |= 1u << j;
      best = std::min(best, pack(h, n));
      return;
    }
    u32 tried = 0;
    for (u32 x = c[t]; x; x &= x - 1) {
      int v = std::countr_zero(x);
      bool twin = false;
      for (u32 y = tried; y; y &= y - 1) { int u = std::countr_zero(y); u32 mk = ~((1u << u) | (1u << v)); if (((*g)[size_t(u)] & mk) == ((*g)[size_t(v)] & mk)) { twin = true; break; } }
      if (twin) continue;
      tried |= 1u << v;
      Cells d(c.begin(), c.begin() + long(t));
      d.push_back(1u << v); d.push_back(c[t] & ~(1u << v));
      d.insert(d.end(), c.begin() + long(t) + 1, c.end());
      rec(d);
    }
  }
};
static u64 canon(const G& g, int n) { Canon c{n, &g, ~0ULL}; c.rec({(1u << n) - 1}); return c.best; }
struct Stat {
  double msp = 1e9, msm = 1e9, msp2 = 1e9, msm2 = 1e9, bn = -1e9; u64 gsp = 0, gsm = 0, gsp2 = 0, gsm2 = 0, gbn = 0, cnt = 0, lowp = 0, lowm = 0;
};
static void eval(Work& w, const G& g, int n, Stat& s, vector<std::pair<double, u64>>& nearp, vector<std::pair<double, u64>>& nearm) {
  int m = 0; for (int i = 0; i < n; i++) m += std::popcount(g[size_t(i)]);
  m /= 2;
  if (m == 0) return;
  SE e = graph_energies(w, g, n);
  if (m < n * (n - 1) / 2) { // Bollobas-Nikiforov for non-complete graphs, connected or not
    int om = clique(g, n);
    double v = e.l1 * e.l1 + e.l2 * e.l2 - 2.0 * (1 - 1.0 / om) * m;
    if (om >= 3 && v > s.bn) { s.bn = v; s.gbn = pack(g, n); }
  }
  if (!connected(g, n)) return;
  s.cnt++;
  double p = e.sp - (n - 1), q = e.sm - (n - 1);
  if (p < s.msp) { s.msp = p; s.gsp = pack(g, n); }
  if (q < s.msm) { s.msm = q; s.gsm = pack(g, n); }
  bool tree = m == n - 1, comp = m == n * (n - 1) / 2;
  if (!tree) { if (p < 1 - 1e-9) { s.lowp++; nearp.push_back({p, pack(g, n)}); } if (p < s.msp2) { s.msp2 = p; s.gsp2 = pack(g, n); } }
  if (!tree && !comp) { if (q < 1 - 1e-9) { s.lowm++; nearm.push_back({q, pack(g, n)}); } if (q < s.msm2) { s.msm2 = q; s.gsm2 = pack(g, n); } }
}
static void show(const char* t, double v, u64 k, int n) {
  G g = unpack(k, n); std::printf("   %s %.9f edges:", t, v);
  for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) if ((g[size_t(i)] >> j) & 1) std::printf(" %d%d", j, i);
  std::printf("\n");
}
int main(int argc, char** argv) {
  int N = argc > 1 ? std::atoi(argv[1]) : 8;
  vector<u64> cur{0};
  int T = int(std::thread::hardware_concurrency());
  for (int n = 2; n <= N; n++) {
    std::atomic<size_t> idx{0}; std::mutex mu; Stat S; std::unordered_set<u64> next;
    vector<std::pair<double, u64>> NP, NM;
    vector<std::thread> th;
    for (int t = 0; t < T; t++) th.emplace_back([&] {
      Work w; Stat s; std::unordered_set<u64> loc; vector<std::pair<double, u64>> np, nm;
      for (size_t i; (i = idx++) < cur.size();) {
        G b = unpack(cur[i], n - 1);
        for (u32 mk = 0; mk < (1u << (n - 1)); mk++) {
          G g = b; g[size_t(n - 1)] = mk; for (u32 x = mk; x; x &= x - 1) g[size_t(std::countr_zero(x))] |= 1u << (n - 1);
          if (n < N) loc.insert(canon(g, n)); else eval(w, g, n, s, np, nm);
        }
      }
      std::lock_guard<std::mutex> lk(mu);
      if (n < N) next.merge(loc);
      else {
        if (s.msp < S.msp) { S.msp = s.msp; S.gsp = s.gsp; }
        if (s.msm < S.msm) { S.msm = s.msm; S.gsm = s.gsm; }
        if (s.msp2 < S.msp2) { S.msp2 = s.msp2; S.gsp2 = s.gsp2; }
        if (s.msm2 < S.msm2) { S.msm2 = s.msm2; S.gsm2 = s.gsm2; }
        if (s.bn > S.bn) { S.bn = s.bn; S.gbn = s.gbn; }
        S.cnt += s.cnt; S.lowp += s.lowp; S.lowm += s.lowm;
        for (auto& x : np) x.second = canon(unpack(x.second, n), n);
        for (auto& x : nm) x.second = canon(unpack(x.second, n), n);
        NP.insert(NP.end(), np.begin(), np.end()); NM.insert(NM.end(), nm.begin(), nm.end());
      }
    });
    for (auto& x : th) x.join();
    if (n < N) {
      cur.assign(next.begin(), next.end());
      Work w; vector<std::pair<double, u64>> np, nm;
      for (u64 k : cur) eval(w, unpack(k, n), n, S, np, nm);
      NP.swap(np); NM.swap(nm);
      std::printf("n=%d graphs=%zu connected=%llu\n", n, cur.size(), static_cast<unsigned long long>(S.cnt));
    } else std::printf("n=%d (labelled extensions) connected evaluated=%llu\n", n, static_cast<unsigned long long>(S.cnt));
    show("min s+-(n-1) all          ", S.msp, S.gsp, n); show("min s--(n-1) all          ", S.msm, S.gsm, n);
    if (n > 3) { show("min s+-(n-1) nontree      ", S.msp2, S.gsp2, n); show("min s--(n-1) nontree,nonKn", S.msm2, S.gsm2, n); show("max BN excess omega>=3    ", S.bn, S.gbn, n); }
    auto lst = [&](const char* nm, vector<std::pair<double, u64>>& L) {
      std::sort(L.begin(), L.end(), [](auto& a, auto& b) { return a.second < b.second; });
      L.erase(std::unique(L.begin(), L.end(), [](auto& a, auto& b) { return a.second == b.second; }), L.end());
      std::sort(L.begin(), L.end());
      std::printf("   %s: %zu iso classes with excess < 1\n", nm, L.size());
      for (size_t i = 0; i < L.size() && i < 12; i++) show("     ", L[i].first, L[i].second, n);
    };
    lst("s+ nontree", NP); lst("s- nontree,nonKn", NM);
    std::fflush(stdout);
  }
}
