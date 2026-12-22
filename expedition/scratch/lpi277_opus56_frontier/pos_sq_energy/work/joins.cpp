// Random and structured joins G1 v G2: excess of s- over n-1, and of s- over n, by independence data.
#include <map>
#include <mutex>
#include <thread>
#include "common.hpp"
int main() { std::mutex mu; std::map<std::string, std::pair<double, std::string>> M; vector<std::thread> th;
  for (unsigned t = 0; t < 8; t++) th.emplace_back([&, t] { std::mt19937_64 r(t + 5); Work w; std::map<std::string, std::pair<double, std::string>> L; auto t0 = std::chrono::steady_clock::now();
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 20) { int a = 1 + int(r() % 6), b = a + int(r() % 9), n = a + b; vector<u64> g(size_t(n), 0); double p = double(r() % 1001) / 1000, q = double(r() % 1001) / 1000;
      if (r() % 3 == 0) p = double(r() % 2); if (r() % 3 == 0) q = double(r() % 2);
      int m1 = 0, m2 = 0; for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) { bool cr = i >= a && j < a; bool in1 = i < a; bool e = cr || double(r() % 1000) / 1000 < (in1 ? p : q); if (e) { g[size_t(i)] |= 1ULL << j; g[size_t(j)] |= 1ULL << i; if (!cr) (in1 ? m1 : m2)++; } }
      if (2 * (m1 + m2 + a * b) == n * (n - 1)) continue; bool dom = false; for (int i = 0; i < n; i++) if (std::popcount(g[size_t(i)]) == n - 1) dom = true;
      SE e = graph_energies(w, g, n); std::string k = std::string(dom ? "dominating" : "no dominating") + " min(a,b)=" + std::to_string(std::min(a, 3)); double x = e.sm - (n - 1); auto it = L.find(k); if (it == L.end() || x < it->second.first) L[k] = {x, "a=" + std::to_string(a) + " b=" + std::to_string(b) + " m1=" + std::to_string(m1) + " m2=" + std::to_string(m2)}; } 
    std::lock_guard<std::mutex> l(mu); for (auto& kv : L) { auto it = M.find(kv.first); if (it == M.end() || kv.second.first < it->second.first) M[kv.first] = kv.second; } });
  for (auto& x : th) x.join(); for (auto& kv : M) std::printf("%s: min s- -(n-1) = %.6f at %s\n", kv.first.c_str(), kv.second.first, kv.second.second.c_str()); }
