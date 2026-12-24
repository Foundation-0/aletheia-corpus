// Is (N^2)_jj >= P_jw (w dominating) implied by low-degree moment identities? Dual via deep-cut ellipsoid, 8 multipliers.
#include <thread>
#include "common.hpp"
int main() {
  vector<std::thread> th; static std::array<std::string, 6> out; const std::array<int, 6> bs{2, 3, 4, 6, 9, 16};
  for (size_t t = 0; t < bs.size(); t++) th.emplace_back([&, t] {
    const int D = 8; double b = bs[t]; vector<double> x(D, 0.0), E(D * D, 0.0); for (int i = 0; i < D; i++) E[size_t(i * D + i)] = 1e6;
    vector<double> grid; for (int i = 0; i <= 600; i++) { double u = i / 600.0; grid.push_back(b * u); grid.push_back(-(b + 1) / 2 * u); } grid.push_back(-1); grid.push_back(std::sqrt(b)); if (std::sqrt(b) <= (b + 1) / 2) grid.push_back(-std::sqrt(b));
    double best = -1e18; vector<double> bx = x; auto t0 = std::chrono::steady_clock::now();
    // x = alpha,gamma,eps,zeta,kappa,delta,beta,eta ; objective = eps+zeta+kappa+beta+eta*b
    const std::array<double, 8> ob{0, 0, 1, 1, 1, 0, 1, b};
    for (int it = 0; it < 60000 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 20; it++) {
      double worst = 1e18; std::array<double, 8> g{};
      for (double q : grid) {
        double cc = (q < 0 ? q * q : 0) - x[2] - x[6] * q * q - x[0] * q, gg = -x[3] - x[7] * q * q - x[1] * q, cg = (q > 0 ? -q : 0) - x[4] * q + x[6] * q * q - x[5];
        double l = (cc + gg) / 2 - std::hypot((cc - gg) / 2, cg / 2);
        if (l < worst) { worst = l; double ang = 0.5 * std::atan2(cg, cc - gg), c = -std::sin(ang), s = std::cos(ang); g = {-q * c * c, -q * s * s, -c * c, -s * s, -q * c * s, -c * s, -q * q * c * c + q * q * c * s, -q * q * s * s}; }
      }
      double depth = 0; std::array<double, 8> cut{};
      if (worst < -1e-10) { for (size_t i = 0; i < 8; i++) cut[i] = -g[i]; depth = -worst; }
      else { double v = 0; for (size_t i = 0; i < 8; i++) v += ob[i] * x[i]; if (v > best) { best = v; bx = x; } for (size_t i = 0; i < 8; i++) cut[i] = -ob[i]; depth = best - v; }
      std::array<double, 8> Eg{}; double gEg = 0; for (size_t i = 0; i < 8; i++) { for (size_t j = 0; j < 8; j++) Eg[i] += E[i * 8 + j] * cut[j]; } for (size_t i = 0; i < 8; i++) gEg += Eg[i] * cut[i];
      if (gEg <= 1e-24) break;
      double r = std::sqrt(gEg), a = std::min(depth / r, 0.99);
      for (size_t i = 0; i < 8; i++) x[i] -= (1 + 8 * a) / 9 * Eg[i] / r;
      double f = 64.0 / 63.0 * (1 - a * a), h = 2 * (1 + 8 * a) / (9 * (1 + a)); for (size_t i = 0; i < 8; i++) for (size_t j = 0; j < 8; j++) E[i * 8 + j] = f * (E[i * 8 + j] - h * Eg[i] * Eg[j] / gEg);
    }
    char bf[400]; std::snprintf(bf, sizeof bf, "b=%g dual bound %.6f  al=%.4f ga=%.4f ep=%.4f ze=%.4f ka=%.4f de=%.4f be=%.4f et=%.4f\n", b, best, bx[0], bx[1], bx[2], bx[3], bx[4], bx[5], bx[6], bx[7]); out[t] = bf;
  });
  for (auto& q : th) q.join();
  for (auto& s : out) std::fputs(s.c_str(), stdout);
}
