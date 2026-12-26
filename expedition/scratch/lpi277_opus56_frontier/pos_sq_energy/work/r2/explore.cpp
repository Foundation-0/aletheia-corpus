// Exploration only (floating point search). Not used in any proof.
#include "../jacobi.hpp"
#include <cstring>
int main(int c, char** v) {
  if (c < 3) return 1;
  int seed = std::atoi(v[2]); std::mt19937_64 r(static_cast<u64>(seed)); auto t0 = std::chrono::steady_clock::now();
  double m1 = 9, m2 = 9, g1 = 9, g2 = 9, mh = 9; std::string s1, s2, s3; long cnt = 0; bool gapbad = false;
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 12) {
    vector<u64> a; int n; bool cog = v[1][0] == 'c';
    if (cog) { n = 2 + int(r() % 14); u64 p = r() % 101; a = {2, 1};
      while (int(a.size()) < n) { size_t u = r() % a.size(), k = a.size(); u64 nb = a[u]; if (r() % 101 < p) nb |= 1ULL << u; a.push_back(nb); for (size_t i = 0; i < k; i++) if ((nb >> i) & 1) a[i] |= 1ULL << k; }
    } else { n = 3 + int(r() % 5); u64 p = r() % 101; a.assign(size_t(n), 0); for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) if (r() % 101 < p) { a[size_t(i)] |= 1ULL << j; a[size_t(j)] |= 1ULL << i; } if (!connected(a, n)) continue; }
    Mat A(n), P(n), P2(n), N2(n), B(n), V(n); int md = 0; std::string d;
    for (int i = 0; i < n; i++) { int q = std::popcount(a[size_t(i)]); md = std::max(md, q); d += std::to_string(q) + ","; for (int j = 0; j < n; j++) A(i, j) = double((a[size_t(i)] >> j) & 1); }
    B = A; jacobi(B, V); bool gf = true; for (int i = 0; i < n; i++) if (B(i, i) > -1 + 1e-7 && B(i, i) < -1e-7) gf = false;
    if (cog && !gf) gapbad = true;
    parts(A, P, P2, N2); double tr = 0; cnt++;
    for (int i = 0; i < n; i++) { double x = N2(i, i); tr += x; if (x < m1 - 1e-9) { m1 = x; s1 = d + " u=" + std::to_string(i); } if (gf && x < mh - 1e-9) { mh = x; s3 = d; }
      for (int j = 0; j < n; j++) if (j != i && a[size_t(i)] == a[size_t(j)] && x < m2 - 1e-9) { m2 = x; s2 = d; } }
    g1 = std::min(g1, tr - n + 1); if (md < n - 1) g2 = std::min(g2, tr - n);
  }
  std::printf("%s cnt %ld min N2uu %.9f [%s] falsetwin %.9f [%s] gapfree %.9f [%s] ex(n-1) %.9f nodom ex(n) %.9f gapbad %d\n", v[1], cnt, m1, s1.c_str(), m2, s2.c_str(), mh, s3.c_str(), g1, g2, gapbad);
}
