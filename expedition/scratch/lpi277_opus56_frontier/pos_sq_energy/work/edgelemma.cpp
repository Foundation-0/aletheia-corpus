// Test the pointwise edge inequality: for an edge jw is (N^2)_jj >= P_jw, and is (P^2)_jj >= 1 - P_jw ?
#include <mutex>
#include <thread>
#include "jacobi.hpp"
int main() {
  std::mutex mu; double W[4] = {9, 9, 9, 9}; vector<std::thread> th;
  for (unsigned t = 0; t < 12; t++) th.emplace_back([&, t] {
    std::mt19937_64 r(t + 1); double b[4] = {9, 9, 9, 9}; std::string ex[4];
    for (int it = 0; it < 60000; it++) {
      int n = 3 + static_cast<int>(r() % 9); double p = static_cast<double>(r() % 1000) / 1000; bool dom = r() % 2; Mat A(n), P(n), P2(n), N2(n);
      for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) if (static_cast<double>(r() % 1000) / 1000 < p || (dom && j == 0)) A(i, j) = A(j, i) = 1;
      parts(A, P, P2, N2);
      for (int j = 0; j < n; j++) for (int w = 0; w < n; w++) if (A(j, w) > 0) {
        double x[2] = {N2(j, j) - P(j, w), P2(j, j) + P(j, w) - 1};
        for (int q = 0; q < 2; q++) for (int d = 0; d < 2; d++) if ((d == 0 || (dom && w == 0)) && x[q] < b[2 * q + d] - 1e-9) {
          b[2 * q + d] = x[q]; std::string s = "n=" + std::to_string(n) + " j=" + std::to_string(j) + " w=" + std::to_string(w) + ":";
          for (int i = 0; i < n; i++) for (int k = 0; k < i; k++) if (A(i, k) > 0) s += " " + std::to_string(k) + "-" + std::to_string(i);
          ex[2 * q + d] = s; }
      }
    }
    std::lock_guard<std::mutex> l(mu);
    for (int q = 0; q < 4; q++) if (b[q] < W[q]) { W[q] = b[q]; std::printf("case %d (%s,%s) min %.6f %s\n", q, q < 2 ? "s-" : "s+", q % 2 ? "w dominating" : "any edge", b[q], ex[q].c_str()); }
  });
  for (auto& x : th) x.join();
  for (double x : W) std::printf("%.9f\n", x);
}
