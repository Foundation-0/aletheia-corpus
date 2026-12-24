#pragma once
#include "common.hpp"
struct Mat { int n; vector<double> a; explicit Mat(int k) : n(k), a(static_cast<size_t>(k) * static_cast<size_t>(k), 0.0) {}
  double& operator()(int i, int j) { return a[static_cast<size_t>(i) * static_cast<size_t>(n) + static_cast<size_t>(j)]; } };
// a becomes diagonal, v columns are eigenvectors
inline void jacobi(Mat& a, Mat& v) {
  int n = a.n; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) v(i, j) = i == j;
  for (int sw = 0; sw < 60; sw++) {
    double o = 0; for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) o += a(i, j) * a(i, j);
    if (o < 1e-24) break;
    for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
      if (std::fabs(a(p, q)) < 1e-18) continue;
      double t = (a(q, q) - a(p, p)) / (2 * a(p, q)); t = (t >= 0 ? 1 : -1) / (std::fabs(t) + std::sqrt(t * t + 1));
      double c = 1 / std::sqrt(t * t + 1), s = t * c;
      for (int k = 0; k < n; k++) { double x = a(k, p), y = a(k, q); a(k, p) = c * x - s * y; a(k, q) = s * x + c * y; }
      for (int k = 0; k < n; k++) { double x = a(p, k), y = a(q, k); a(p, k) = c * x - s * y; a(q, k) = s * x + c * y; }
      for (int k = 0; k < n; k++) { double x = v(k, p), y = v(k, q); v(k, p) = c * x - s * y; v(k, q) = s * x + c * y; }
    }
  }
}
// N2 = (A_-)^2, P2 = (A_+)^2, P = A_+
inline void parts(Mat A, Mat& P, Mat& P2, Mat& N2) {
  int n = A.n; Mat v(n); jacobi(A, v);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { double p = 0, p2 = 0, n2 = 0;
    for (int k = 0; k < n; k++) { double l = A(k, k), w = v(i, k) * v(j, k); if (l > 0) { p += w * l; p2 += w * l * l; } else n2 += w * l * l; }
    P(i, j) = p; P2(i, j) = p2; N2(i, j) = n2; }
}
