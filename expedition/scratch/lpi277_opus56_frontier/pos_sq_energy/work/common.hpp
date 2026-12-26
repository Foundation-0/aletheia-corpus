// Shared helpers: symmetric eigenvalues (Householder + implicit QL), graph utilities.
// Floating point is used ONLY for searching. Certificates live in verify_square_energy.py.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using std::vector;
using u32 = std::uint32_t;
using u64 = std::uint64_t;

// a is n*n row major, destroyed. Returns eigenvalues in d (ascending).
inline void eigvals(vector<double>& a, int n, vector<double>& d, vector<double>& e) {
  d.assign(static_cast<size_t>(n), 0.0);
  e.assign(static_cast<size_t>(n), 0.0);
  auto A = [&](int i, int j) -> double& { return a[static_cast<size_t>(i) * static_cast<size_t>(n) + static_cast<size_t>(j)]; };
  auto D = [&](int i) -> double& { return d[static_cast<size_t>(i)]; };
  auto E = [&](int i) -> double& { return e[static_cast<size_t>(i)]; };
  for (int i = n - 1; i > 0; i--) {
    int l = i - 1;
    double h = 0, scale = 0;
    if (l > 0) {
      for (int k = 0; k <= l; k++) scale += std::fabs(A(i, k));
      if (scale == 0.0) {
        E(i) = A(i, l);
      } else {
        for (int k = 0; k <= l; k++) { A(i, k) /= scale; h += A(i, k) * A(i, k); }
        double f = A(i, l);
        double g = f >= 0 ? -std::sqrt(h) : std::sqrt(h);
        E(i) = scale * g;
        h -= f * g;
        A(i, l) = f - g;
        f = 0;
        for (int j = 0; j <= l; j++) {
          g = 0;
          for (int k = 0; k <= j; k++) g += A(j, k) * A(i, k);
          for (int k = j + 1; k <= l; k++) g += A(k, j) * A(i, k);
          E(j) = g / h;
          f += E(j) * A(i, j);
        }
        double hh = f / (h + h);
        for (int j = 0; j <= l; j++) {
          f = A(i, j);
          E(j) = g = E(j) - hh * f;
          for (int k = 0; k <= j; k++) A(j, k) -= f * E(k) + g * A(i, k);
        }
      }
    } else {
      E(i) = A(i, l);
    }
    D(i) = h;
  }
  E(0) = 0;
  for (int i = 0; i < n; i++) D(i) = A(i, i);
  for (int i = 1; i < n; i++) E(i - 1) = E(i);
  E(n - 1) = 0;
  for (int l = 0; l < n; l++) {
    int iter = 0, m;
    do {
      for (m = l; m < n - 1; m++) {
        double dd = std::fabs(D(m)) + std::fabs(D(m + 1));
        if (std::fabs(E(m)) <= 1e-16 * dd || std::fabs(E(m)) < 1e-300) break;
      }
      if (m != l) {
        if (iter++ == 200) { std::fprintf(stderr, "QL no convergence\n"); std::exit(3); }
        double g = (D(l + 1) - D(l)) / (2.0 * E(l));
        double r = std::hypot(g, 1.0);
        g = D(m) - D(l) + E(l) / (g + (g >= 0 ? std::fabs(r) : -std::fabs(r)));
        double s = 1, c = 1, p = 0;
        int i;
        for (i = m - 1; i >= l; i--) {
          double f = s * E(i), b = c * E(i);
          E(i + 1) = (r = std::hypot(f, g));
          if (r == 0.0) { D(i + 1) -= p; E(m) = 0; break; }
          s = f / r; c = g / r;
          g = D(i + 1) - p;
          r = (D(i) - g) * s + 2.0 * c * b;
          D(i + 1) = g + (p = s * r);
          g = c * r - b;
        }
        if (r == 0.0 && i >= l) continue;
        D(l) -= p; E(l) = g; E(m) = 0;
      }
    } while (m != l);
  }
  std::sort(d.begin(), d.end());
}

struct SE { double sp, sm, l1, l2; };
struct Work { vector<double> a, d, e; };
inline SE energies(Work& w, int n) {
  eigvals(w.a, n, w.d, w.e);
  SE r{0, 0, 0, 0};
  for (double x : w.d) { if (x > 0) r.sp += x * x; else r.sm += x * x; }
  r.l1 = w.d[static_cast<size_t>(n - 1)];
  r.l2 = n > 1 ? w.d[static_cast<size_t>(n - 2)] : 0;
  return r;
}
template <class Adj> SE graph_energies(Work& w, const Adj& adj, int n) {
  w.a.assign(static_cast<size_t>(n) * static_cast<size_t>(n), 0.0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if ((adj[static_cast<size_t>(i)] >> j) & 1) w.a[static_cast<size_t>(i * n + j)] = 1.0;
  return energies(w, n);
}
template <class Adj> bool connected(const Adj& adj, int n) {
  u64 full = n == 64 ? ~0ULL : (1ULL << n) - 1, seen = 1, fr = 1;
  while (fr) {
    int v = std::countr_zero(fr); fr &= fr - 1;
    u64 nw = static_cast<u64>(adj[static_cast<size_t>(v)]) & ~seen;
    seen |= nw; fr |= nw;
  }
  return seen == full;
}
template <class Adj> int clique_rec(const Adj& adj, u64 c, int sz, int best) {
  if (sz + std::popcount(c) <= best) return best;
  if (!c) return sz;
  while (c) {
    if (sz + std::popcount(c) <= best) return best;
    int v = std::countr_zero(c); c &= c - 1;
    best = clique_rec(adj, c & static_cast<u64>(adj[static_cast<size_t>(v)]), sz + 1, best);
  }
  return best;
}
template <class Adj> int clique(const Adj& adj, int n) {
  return clique_rec(adj, n == 64 ? ~0ULL : (1ULL << n) - 1, 0, 0);
}
