// Quasi-static nonlinear lattice collapse solver (2D frames).
//  - corotational Euler-Bernoulli beams, 3 Lobatto sections x 5 Lobatto fibres per element
//  - elastoplastic fibres (linear kinematic hardening), element severance at tensile fibre strain eps_f
//  - frictionless node-to-segment penalty contact between non-adjacent struts
//  - residual based Newton solve using block sparse
//    Cholesky (minimum-degree order); indefinite tangents are shifted (pseudo-transient continuation)
//  - fracture is checked after each load increment, then at frozen grips the most critical element is
//    severed. Equilibrium is recomputed, and the cascade continues until no fibre exceeds eps_f.
// Usage: solver < input.txt > output.txt      (format written by geom.solver_input)
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
typedef vector<double> V;
typedef vector<int> VI;
static const double XI[3] = {0.0, 0.5, 1.0}, WX[3] = {1.0 / 6, 4.0 / 6, 1.0 / 6};
static const double YF[5] = {-1.0, -0.65465367070797714380, 0.0, 0.65465367070797714380, 1.0};
static const double WF[5] = {0.05, 49.0 / 180, 16.0 / 45, 49.0 / 180, 0.05}; // sum = 1
static double B1T[15], B2T[15], YT[15], WT[15];
static struct TabInit {
  TabInit() {
    for (int ip = 0; ip < 3; ip++)
      for (int q = 0; q < 5; q++) {
        int i = 5 * ip + q;
        B1T[i] = 6 * XI[ip] - 4;
        B2T[i] = 6 * XI[ip] - 2;
        YT[i] = YF[q];
        WT[i] = WX[ip] * WF[q];
      }
  }
} tabInit;
struct Elem {
  int a, b, strut, pos, npos;
  double t, L, dx, dy;
  bool alive;
};
struct Pair {
  int n, e;
  double r;
};
double Es, sy, H, ef, kc;
int N, NE, NS;
V X;
vector<Elem> el;
VI fixd;
V coef;
VI nodeStrut;
VI strutA, strutB;
V ep, epn; // committed / trial plastic strains [e*15+ip*5+f]
double kref, rotref, Fref;
bool contactOn;
vector<Pair> pairs;
// ---------- sparse block Cholesky ----------
struct Chol {
  int n;
  VI perm, inv;
  vector<VI> st;
  vector<V> L;
  VI cp;
  void order(int n_, vector<VI> &adj) { // explicit elimination graph minimum degree
    n = n_;
    perm.assign(n, 0);
    inv.assign(n, -1);
    st.assign(n, VI());
    vector<VI> g = adj;
    for (auto &v : g) {
      sort(v.begin(), v.end());
      v.erase(unique(v.begin(), v.end()), v.end());
    }
    set<pair<int, int>> q;
    for (int i = 0; i < n; i++)
      q.insert({(int)g[i].size(), i});
    VI tmp;
    vector<VI> piv(n);
    for (int k = 0; k < n; k++) {
      int v = q.begin()->second;
      q.erase(q.begin());
      perm[k] = v;
      inv[v] = k;
      VI &gv = g[v];
      for (int u : gv) {
        q.erase({(int)g[u].size(), u});
        tmp.clear();
        set_union(g[u].begin(), g[u].end(), gv.begin(), gv.end(), back_inserter(tmp));
        VI nw;
        nw.reserve(tmp.size());
        for (int z : tmp)
          if (z != u && z != v)
            nw.push_back(z);
        g[u].swap(nw);
        q.insert({(int)g[u].size(), u});
      }
      piv[k] = gv;
    }
    for (int k = 0; k < n; k++) {
      st[k].clear();
      for (int u : piv[k])
        st[k].push_back(inv[u]);
      sort(st[k].begin(), st[k].end());
    }
    L.assign(n, V());
    for (int k = 0; k < n; k++)
      L[k].assign(9 * (st[k].size() + 1), 0.0);
  }
  int slot(int col, int row) {
    auto it = lower_bound(st[col].begin(), st[col].end(), row);
    if (it == st[col].end() || *it != row) {
      fprintf(stderr, "sparsity pattern violation\n");
      exit(3);
    }
    return (int)(it - st[col].begin()) + 1;
  }
  // K stored in same pattern: Kc[col] blocks (row-major 3x3, block = K[row][col])
  vector<V> K;
  void zero() {
    if ((int)K.size() != n) {
      K.assign(n, V());
      for (int k = 0; k < n; k++)
        K[k].assign(L[k].size(), 0.0);
    } else
      for (auto &v : K)
        fill(v.begin(), v.end(), 0.0);
  }
  void add(int na, int nb, const double *B) { // block for (na,nb) nodes, only lower part kept
    int i = inv[na], j = inv[nb];
    if (i < j)
      return;
    double *d = &K[j][i == j ? 0 : 9 * slot(j, i)];
    for (int k = 0; k < 9; k++)
      d[k] += B[k];
  }
  static bool chol3(double *a) { // a row-major sym -> lower
    double l00 = a[0];
    if (!(l00 > 0))
      return false;
    l00 = sqrt(l00);
    double l10 = a[3] / l00, l20 = a[6] / l00;
    double l11 = a[4] - l10 * l10;
    if (!(l11 > 1e-14 * fabs(a[4])))
      return false;
    l11 = sqrt(l11);
    double l21 = (a[7] - l20 * l10) / l11;
    double l22 = a[8] - l20 * l20 - l21 * l21;
    if (!(l22 > 1e-14 * fabs(a[8])))
      return false;
    l22 = sqrt(l22);
    a[0] = l00;
    a[1] = a[2] = a[5] = 0;
    a[3] = l10;
    a[4] = l11;
    a[6] = l20;
    a[7] = l21;
    a[8] = l22;
    return true;
  }
  bool factor(const V &shiftNode, double s) { // K + s*diag
    vector<VI> &S = st;
    static vector<vector<pair<int, int>>> todo;
    todo.assign(n, {});
    for (int j = 0; j < n; j++) {
      V &Lj = L[j];
      Lj = K[j];
      int nd = perm[j];
      for (int k = 0; k < 3; k++)
        Lj[4 * k] += s * shiftNode[3 * nd + k];
      // map rows
      int m = S[j].size();
      for (int q = 0; q < m; q++)
        cpos(S[j][q]) = q + 1;
      cpos(j) = 0;
      for (auto &pr : todo[j]) {
        int k = pr.first, p = pr.second;
        V &Lk = L[k];
        const double *Ljk = &Lk[9 * (p + 1)];
        VI &sk = S[k];
        for (int q = p; q < (int)sk.size(); q++) {
          double *d = &Lj[9 * cp[sk[q]]];
          const double *a = &Lk[9 * (q + 1)];
          for (int r = 0; r < 3; r++) {
            double a0 = a[3 * r], a1 = a[3 * r + 1], a2 = a[3 * r + 2];
            d[3 * r] -= a0 * Ljk[0] + a1 * Ljk[1] + a2 * Ljk[2];
            d[3 * r + 1] -= a0 * Ljk[3] + a1 * Ljk[4] + a2 * Ljk[5];
            d[3 * r + 2] -= a0 * Ljk[6] + a1 * Ljk[7] + a2 * Ljk[8];
          }
        }
        if (p + 1 < (int)sk.size())
          todo[sk[p + 1]].push_back({k, p + 1});
      }
      if (!chol3(&Lj[0]))
        return false;
      const double *l = &Lj[0];
      for (int q = 1; q <= m; q++) {
        double *b = &Lj[9 * q];
        for (int r = 0; r < 3; r++) {
          double *x = b + 3 * r;
          x[0] /= l[0];
          x[1] = (x[1] - x[0] * l[3]) / l[4];
          x[2] = (x[2] - x[0] * l[6] - x[1] * l[7]) / l[8];
        }
      }
      if (m)
        todo[S[j][0]].push_back({j, 0});
    }
    return true;
  }
  int &cpos(int i) {
    if ((int)cp.size() < n)
      cp.assign(n, 0);
    return cp[i];
  }
  void solve(const V &b, V &x) {
    V y(3 * n);
    for (int k = 0; k < n; k++)
      for (int r = 0; r < 3; r++)
        y[3 * k + r] = b[3 * perm[k] + r];
    for (int k = 0; k < n; k++) {
      const double *l = &L[k][0];
      double *z = &y[3 * k];
      z[0] /= l[0];
      z[1] = (z[1] - l[3] * z[0]) / l[4];
      z[2] = (z[2] - l[6] * z[0] - l[7] * z[1]) / l[8];
      for (size_t q = 0; q < st[k].size(); q++) {
        const double *a = &L[k][9 * (q + 1)];
        double *d = &y[3 * st[k][q]];
        for (int r = 0; r < 3; r++)
          d[r] -= a[3 * r] * z[0] + a[3 * r + 1] * z[1] + a[3 * r + 2] * z[2];
      }
    }
    for (int k = n - 1; k >= 0; k--) {
      double *z = &y[3 * k];
      for (size_t q = 0; q < st[k].size(); q++) {
        const double *a = &L[k][9 * (q + 1)];
        const double *d = &y[3 * st[k][q]];
        for (int c = 0; c < 3; c++)
          z[c] -= a[c] * d[0] + a[3 + c] * d[1] + a[6 + c] * d[2];
      }
      const double *l = &L[k][0];
      z[2] /= l[8];
      z[1] = (z[1] - l[7] * z[2]) / l[4];
      z[0] = (z[0] - l[3] * z[1] - l[6] * z[2]) / l[0];
    }
    x.assign(3 * n, 0);
    for (int k = 0; k < n; k++)
      for (int r = 0; r < 3; r++)
        x[3 * perm[k] + r] = y[3 * k + r];
  }
} ch;
bool needOrder = true;
// ---------- element ----------
inline double wrap(double a) {
  double b = remainder(a, 2 * M_PI);
  return b <= -M_PI ? M_PI : b;
}
// returns incremental energy; fills f(6), k(36) if requested; trial plastic strain & max tensile strain
double element(int e, const V &u, double *f, double *k, bool store, double *emax, double *split = nullptr) {
  Elem &E = el[e];
  int a = 3 * E.a, b = 3 * E.b;
  double dux = u[b] - u[a], duy = u[b + 1] - u[a + 1];
  double lx = E.dx + dux, ly = E.dy + duy, l = sqrt(lx * lx + ly * ly);
  if (!(l > 0 && isfinite(l)))
    throw runtime_error("collapsed or invalid element");
  double ub = ((2 * E.dx + dux) * dux + (2 * E.dy + duy) * duy) / (l + E.L);
  double c = lx / l, s = ly / l;
  double al = atan2(E.dx * ly - E.dy * lx, E.dx * lx + E.dy * ly);
  double t1 = wrap(u[a + 2] - al), t2 = wrap(u[b + 2] - al);
  double e0 = ub / E.L, h = E.t / 2, A = E.t, W = 0, Wel = 0, Whd = 0, Wds = 0;
  double Nf = 0, M1 = 0, M2 = 0, k00 = 0, k01 = 0, k02 = 0, k11 = 0, k12 = 0, k22 = 0;
  double em = -1e9;
  // 15 fibres evaluated in one loop; tables B1T,B2T,YT,WT are per unit L, h, L*A
  {
    const double iL = 1 / E.L, vol = E.L * A, *p0 = &ep[15 * e];
    double P[15], EP[15];
    const double cH = 1 / (Es + H), EtP = Es * H / (Es + H);
    double hL = h * iL;

    for (int i = 0; i < 15; i++) {
      double c1 = -YT[i] * B1T[i] * hL, c2 = -YT[i] * B2T[i] * hL, eps = e0 + c1 * t1 + c2 * t2,
             xi = Es * (eps - p0[i]) - H * p0[i], ax = fabs(xi), ov = ax - sy;
      bool pl = ov > 0;
      double dp = pl ? ov * cH : 0.0, p = p0[i] + (xi > 0 ? dp : -dp), el_ = eps - p, sg = Es * el_,
             Et = pl ? EtP : Es, ww = WT[i] * vol;
      P[i] = p;
      EP[i] = eps;
      Wel += ww * 0.5 * Es * el_ * el_;
      Whd += ww * 0.5 * H * (p * p - p0[i] * p0[i]);
      Wds += ww * sy * dp;
      double g = ww * sg, q = ww * Et;
      Nf += g;
      M1 += g * c1;
      M2 += g * c2;
      k00 += q;
      k01 += q * c1;
      k02 += q * c2;
      k11 += q * c1 * c1;
      k12 += q * c1 * c2;
      k22 += q * c2 * c2;
    }
    W = Wel + Whd + Wds;
    Nf *= iL;
    k00 *= iL * iL;
    k01 *= iL;
    k02 *= iL;
    if (store)
      for (int i = 0; i < 15; i++)
        epn[15 * e + i] = P[i];
    if (emax || split)
      for (int i = 0; i < 15; i++)
        if (EP[i] > em)
          em = EP[i];
  }
  if (emax)
    *emax = em;
  if (split) {
    split[0] = Wel;
    split[1] = Whd;
    split[2] = Wds;
  }
  if (f) {
    double r[6] = {-c, -s, 0, c, s, 0}, z[6] = {s, -c, 0, -s, c, 0};
    double B2[6], B3[6];
    for (int i = 0; i < 6; i++) {
      B2[i] = -z[i] / l;
      B3[i] = -z[i] / l;
    }
    B2[2] += 1;
    B3[5] += 1;
    for (int i = 0; i < 6; i++)
      f[i] = r[i] * Nf + B2[i] * M1 + B3[i] * M2;
    if (k) {
      double g1 = Nf / l, g2 = (M1 + M2) / (l * l);
      for (int i = 0; i < 6; i++) {
        double q0 = k00 * r[i] + k01 * B2[i] + k02 * B3[i], q1 = k01 * r[i] + k11 * B2[i] + k12 * B3[i],
               q2 = k02 * r[i] + k12 * B2[i] + k22 * B3[i];
        for (int j = 0; j < 6; j++)
          k[6 * i + j] =
              q0 * r[j] + q1 * B2[j] + q2 * B3[j] + g1 * z[i] * z[j] + g2 * (r[i] * z[j] + z[i] * r[j]);
      }
    }
  }
  return W;
}
// contact: node n vs segment e. energy 0.5 kc g^2 ; nodes n,a,b
double contact(const Pair &P, const V &u, double *f, double *k) {
  Elem &E = el[P.e];
  if (!E.alive)
    return 0;
  int n = P.n, a = E.a, b = E.b;
  double px = X[2 * n] + u[3 * n], py = X[2 * n + 1] + u[3 * n + 1], ax = X[2 * a] + u[3 * a],
         ay = X[2 * a + 1] + u[3 * a + 1], bx = X[2 * b] + u[3 * b], by = X[2 * b + 1] + u[3 * b + 1];
  double ex = bx - ax, ey = by - ay, l2 = ex * ex + ey * ey;
  if (!(l2 > 0 && isfinite(l2)))
    throw runtime_error("invalid segment");
  double s = ((px - ax) * ex + (py - ay) * ey) / l2;
  if (f) {
    memset(f, 0, 6 * sizeof(double));
  }
  if (k)
    memset(k, 0, 36 * sizeof(double));
  if (s <= 0 || s >= 1) {
    int o = s <= 0 ? 1 : 2;
    double qx = s <= 0 ? ax : bx, qy = s <= 0 ? ay : by, dx = px - qx, dy = py - qy,
           d = sqrt(dx * dx + dy * dy), g = d - P.r;
    if (g >= 0)
      return 0;
    if (!(d > 0))
      throw runtime_error("coincident contact points");
    double nx = dx / d, ny = dy / d;
    if (f) {
      f[0] = kc * g * nx;
      f[1] = kc * g * ny;
      f[2 * o] = -f[0];
      f[2 * o + 1] = -f[1];
    }
    if (k) {
      double q = kc * g / d, xx = kc * nx * nx + q * ny * ny, xy = kc * nx * ny - q * nx * ny,
             yy = kc * ny * ny + q * nx * nx;
      double m[4] = {xx, xy, xy, yy};
      int I[2] = {0, o};
      for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
          for (int r = 0; r < 2; r++)
            for (int c = 0; c < 2; c++)
              k[6 * (2 * I[i] + r) + 2 * I[j] + c] += (i == j ? 1 : -1) * m[2 * r + c];
    }
    return 0.5 * kc * g * g;
  }
  double l = sqrt(l2), cr = ex * (py - ay) - ey * (px - ax), sg = cr >= 0 ? 1 : -1, d = fabs(cr) / l,
         g = d - P.r;
  if (g >= 0)
    return 0;
  double nx = -ey / l * sg, ny = ex / l * sg;
  double w[3] = {1, -(1 - s), -s};
  double G[6];
  for (int i = 0; i < 3; i++) {
    G[2 * i] = w[i] * nx;
    G[2 * i + 1] = w[i] * ny;
  }
  if (f)
    for (int i = 0; i < 6; i++)
      f[i] = kc * g * G[i];
  if (k) { // Hessian of d: -(1/d-like terms): d = n.(p - (1-s)a - s b); dn = -(1/l) tau (n.(db-da)) ; ds =
           // (tau.(dp-(1-s)da - s db) + d n.(db-da))/l
    double tx = ex / l, ty = ey / l;
    double T[6], R[6];
    for (int i = 0; i < 3; i++) {
      T[2 * i] = w[i] * tx;
      T[2 * i + 1] = w[i] * ty;
    }
    R[0] = R[1] = 0;
    R[2] = -nx;
    R[3] = -ny;
    R[4] = nx;
    R[5] = ny;
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++)
        k[6 * i + j] = kc * G[i] * G[j] - kc * g * (T[i] * R[j] + R[i] * T[j] + d * R[i] * R[j] / l) / l;
  }
  return 0.5 * kc * g * g;
}
double energy(const V &u) {
  double W = 0;
  for (int e = 0; e < NE; e++)
    if (el[e].alive)
      W += element(e, u, nullptr, nullptr, false, nullptr);
  for (auto &p : pairs)
    W += contact(p, u, nullptr, nullptr);
  return W;
}
double regdiag = 1e-9;
V shiftD;
double assemble(const V &u, V &R, bool wantK) {
  R.assign(3 * N, 0);
  double W = 0;
  double f[6], k[36];
  if (wantK)
    ch.zero();
  auto put = [&](int na, int nb, double *k, int i, int j, int m) {
    double B[9] = {0};
    for (int r = 0; r < m; r++)
      for (int c = 0; c < m; c++)
        B[3 * r + c] = k[6 * (m * i + r) + m * j + c];
    ch.add(na, nb, B);
  };
  for (int e = 0; e < NE; e++)
    if (el[e].alive) {
      W += element(e, u, f, wantK ? k : nullptr, true, nullptr);
      int n[2] = {el[e].a, el[e].b};
      for (int i = 0; i < 2; i++)
        for (int r = 0; r < 3; r++)
          R[3 * n[i] + r] += f[3 * i + r];
      if (wantK)
        for (int i = 0; i < 2; i++)
          for (int j = 0; j < 2; j++)
            put(n[i], n[j], k, i, j, 3);
    }
  for (auto &p : pairs) {
    double w = contact(p, u, f, wantK ? k : nullptr);
    if (w == 0)
      continue;
    W += w;
    int n[3] = {p.n, el[p.e].a, el[p.e].b};
    for (int i = 0; i < 3; i++)
      for (int r = 0; r < 2; r++)
        R[3 * n[i] + r] += f[2 * i + r];
    if (wantK)
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
          put(n[i], n[j], k, i, j, 2);
  }
  return W;
}
void buildOrder() {
  vector<VI> adj(N);
  for (auto &E : el)
    if (E.alive) {
      adj[E.a].push_back(E.b);
      adj[E.b].push_back(E.a);
    }
  for (auto &p : pairs) {
    int a = el[p.e].a, b = el[p.e].b;
    adj[p.n].push_back(a);
    adj[p.n].push_back(b);
    adj[a].push_back(p.n);
    adj[b].push_back(p.n);
  }
  ch.order(N, adj);
  ch.K.clear();
  needOrder = false;
}
// apply Dirichlet: zero rows/cols, unit diag; rhs handled by caller. Kfp*dup accumulated first
void dirichlet(const V *dup, V *rhs) {
  for (int j = 0; j < ch.n; j++) {
    int nj = ch.perm[j];
    for (size_t q = 0; q <= ch.st[j].size(); q++) {
      int ni = q == 0 ? nj : ch.perm[ch.st[j][q - 1]];
      double *B = &ch.K[j][9 * q];
      for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
          int I = 3 * ni + r, J = 3 * nj + c;
          bool fi = fixd[I], fj = fixd[J];
          if (!fi && !fj)
            continue;
          double v = B[3 * r + c];
          if (dup) {
            if (fj && !fi)
              (*rhs)[I] -= v * (*dup)[J];
            if (q > 0 && fi && !fj)
              (*rhs)[J] -= v * (*dup)[I];
          }
          B[3 * r + c] = (I == J) ? kref : 0.0;
        }
    }
  }
}
long nIter = 0, nFac = 0;
int stableFlag = 1;
// relax to equilibrium at fixed prescribed dofs. u modified. returns true if converged
bool relax(V &u, const V *dup, int maxit, double tol, double &resOut) {
  V R, d, rhs;
  double shift = 0;
  int it = 0;
  double W = 0;
  int stall = 0;
  if (needOrder)
    buildOrder();
  if (dup) { // tangent predictor
    assemble(u, R, true);
    rhs.assign(3 * N, 0);
    for (int i = 0; i < 3 * N; i++)
      rhs[i] = fixd[i] ? 0 : -R[i];
    dirichlet(dup, &rhs);
    double s = regdiag;
    while (!ch.factor(shiftD, s)) {
      s = max(s * 10, 1e-5);
      nFac++;
      if (s > 1e3)
        return false;
    }
    nFac++;
    ch.solve(rhs, d);
    double mx = 0;
    for (int i = 0; i < 3 * N; i++) {
      if (fixd[i])
        d[i] = (*dup)[i];
      mx = max(mx, fabs(d[i]) / (i % 3 == 2 ? 0.25 : rotref * 0.25));
    }
    double sc = mx > 1 ? 1 / mx : 1;
    for (int i = 0; i < 3 * N; i++)
      u[i] += fixd[i] ? (*dup)[i] : sc * d[i];
  }
  W = assemble(u, R, true);
  for (it = 0; it < maxit; it++) {
    nIter++;
    if (!isfinite(W))
      return false;
    double fmax = Fref;
    double rmax = 0;
    for (int i = 0; i < 3 * N; i++) {
      double r = fabs(R[i]) / (i % 3 == 2 ? rotref : 1.0);
      if (!isfinite(r))
        return false;
      if (!fixd[i])
        rmax = max(rmax, r);
    }
    resOut = rmax / fmax;
    if (resOut < tol) { // stability check
      dirichlet(nullptr, nullptr);
      bool ok = ch.factor(shiftD, regdiag);
      nFac++;
      if (ok) {
        stableFlag = 1;
        return true;
      }
      if (stall >= 3) {
        stableFlag = 0;
        return false;
      } // saddle: perturb deterministically
      stall++;
      double s = 1e-6;
      while (!ch.factor(shiftD, s)) {
        s *= 2;
        if (s > 1e3)
          return false;
      }
      V b(3 * N, 0);
      for (int i = 0; i < 3 * N; i++)
        if (!fixd[i])
          b[i] = ((i * 7919LL) % 101 - 50) / 50.0;
      ch.solve(b, d);
      ch.solve(d, b);
      double mx = 0;
      for (int i = 0; i < 3 * N; i++) {
        if (fixd[i])
          b[i] = 0;
        mx = max(mx, fabs(b[i]) / (i % 3 == 2 ? 1 : rotref));
      }
      if (!(mx > 0 && isfinite(mx)))
        return false;
      for (int i = 0; i < 3 * N; i++)
        u[i] += 1e-3 * b[i] / mx;
      W = assemble(u, R, true);
      continue;
    }
    dirichlet(nullptr, nullptr);
    rhs.assign(3 * N, 0);
    for (int i = 0; i < 3 * N; i++)
      rhs[i] = fixd[i] ? 0 : -R[i];
    double s = max(shift, regdiag);
    while (!ch.factor(shiftD, s)) {
      nFac++;
      s = max(s * 8, 1e-7);
      if (s > 1e3)
        return false;
    }
    nFac++;
    shift = s;
    ch.solve(rhs, d);
    double mx = 0;
    for (int i = 0; i < 3 * N; i++)
      mx = max(mx, fabs(d[i]) / (i % 3 == 2 ? 0.3 : rotref * 0.3));
    double al = mx > 1 ? 1 / mx : 1;
    double gd = 0;
    for (int i = 0; i < 3 * N; i++)
      gd += R[i] * d[i] * (fixd[i] ? 0 : 1);
    V u0 = u;
    bool acc = false, have = false;
    double Wn = 0;
    for (int ls = 0; ls < 25; ls++) {
      for (int i = 0; i < 3 * N; i++)
        u[i] = u0[i] + al * d[i];
      if (ls == 0) {
        Wn = assemble(u, R, true);
        have = true;
      } else {
        Wn = energy(u);
        have = false;
      }
      if (Wn <= W + 1e-4 * al * gd + 1e-13 * fabs(W)) {
        acc = true;
        break;
      }
      al *= (ls < 2 ? 0.5 : 0.3);
    }
    if (!acc) {
      if (resOut < 1e3 * tol) { // rounding floor: take full step
        for (int i = 0; i < 3 * N; i++)
          u[i] = u0[i] + d[i];
        have = false;
      } else {
        u = u0;
        shift = max(shift * 16, 1e-6);
        W = assemble(u, R, true);
        if (shift > 1e2)
          return false;
        continue;
      }
    }
    if (have)
      W = Wn;
    else
      W = assemble(u, R, true);
    if (acc && al > 0.99)
      shift = shift > 1e-7 ? shift * 0.1 : 0;
    else if (al < 0.2)
      shift = max(shift * 3, 1e-7);
    if (shift < 1e-7)
      shift = 0;
  }
  return false;
}
void rebuildPairs(const V &u) { // candidate contacts within margin
  vector<Pair> np;
  if (contactOn) {
    double margin = 2.0 * 1.0;
    double cmax = 0;
    double tmax = 0;
    for (auto &E : el) {
      cmax = max(cmax, E.L);
      tmax = max(tmax, E.t);
    }
    double cs = cmax * 1.4 + tmax + margin;
    double x0 = 1e300, y0 = 1e300, x1 = -1e300, y1 = -1e300;
    V P(2 * N);
    for (int i = 0; i < N; i++) {
      P[2 * i] = X[2 * i] + u[3 * i];
      P[2 * i + 1] = X[2 * i + 1] + u[3 * i + 1];
      x0 = min(x0, P[2 * i]);
      x1 = max(x1, P[2 * i]);
      y0 = min(y0, P[2 * i + 1]);
      y1 = max(y1, P[2 * i + 1]);
    }

    for (double v : P)
      if (!isfinite(v) || abs(v) > 1e100)
        throw runtime_error("invalid point");
    for (const auto &e : el)
      if (e.alive) {
        double len = hypot(P[2 * e.a] - P[2 * e.b], P[2 * e.a + 1] - P[2 * e.b + 1]);
        if (!(len > 0 && isfinite(len)))
          throw runtime_error("invalid current length");
        cs = max(cs, len + tmax + margin);
      }
    double gx = (x1 - x0) / cs, gy = (y1 - y0) / cs;
    if (!(gx >= 0 && gy >= 0 && (gx + 1) * (gy + 1) <= 4000000))
      throw runtime_error("invalid contact grid");
    int nx = int(gx) + 1, ny = int(gy) + 1;
    vector<VI> g(size_t(nx) * ny);
    for (int e = 0; e < NE; e++)
      if (el[e].alive) {
        double mx = 0.5 * (P[2 * el[e].a] + P[2 * el[e].b]),
               my = 0.5 * (P[2 * el[e].a + 1] + P[2 * el[e].b + 1]);
        g.at(size_t((my - y0) / cs) * nx + size_t((mx - x0) / cs)).push_back(e);
      }
    auto dist = [&](const V &Q, int n, int e) {
      int a = el[e].a, b = el[e].b;
      double ex = Q[2 * b] - Q[2 * a], ey = Q[2 * b + 1] - Q[2 * a + 1],
             s = ((Q[2 * n] - Q[2 * a]) * ex + (Q[2 * n + 1] - Q[2 * a + 1]) * ey) / (ex * ex + ey * ey);
      s = max(0.0, min(1.0, s));
      return hypot(Q[2 * n] - Q[2 * a] - s * ex, Q[2 * n + 1] - Q[2 * a + 1] - s * ey);
    };
    V tn(N, 0);
    for (auto &E : el)
      if (E.alive) {
        tn[E.a] = max(tn[E.a], E.t);
        tn[E.b] = max(tn[E.b], E.t);
      }
    for (int n = 0; n < N; n++) {
      if (tn[n] == 0)
        continue;
      int ix = (int)((P[2 * n] - x0) / cs), iy = (int)((P[2 * n + 1] - y0) / cs);
      for (int jy = max(0, iy - 1); jy <= min(ny - 1, iy + 1); jy++)
        for (int jx = max(0, ix - 1); jx <= min(nx - 1, ix + 1); jx++)
          for (int e : g[jy * nx + jx]) {
            Elem &E = el[e];
            if (E.a == n || E.b == n)
              continue;
            int s1 = nodeStrut[n], s2 = E.strut;
            if (s1 == s2)
              continue;
            double r = 0.5 * (tn[n] + E.t);
            if (s1 < 0) {
              if (strutA[s2] == n || strutB[s2] == n)
                continue;
            } else {
              int J = -1;
              int A1 = strutA[s1], B1 = strutB[s1], A2 = strutA[s2], B2 = strutB[s2];
              if (A1 == A2 || A1 == B2)
                J = A1;
              else if (B1 == A2 || B1 == B2)
                J = B1;
              if (J >= 0) {
                if (E.a == J || E.b == J)
                  continue;
              }
            }
            if (dist(P, n, e) > r + margin)
              continue;
            if (dist(X, n, e) < 1.3 * r)
              continue;
            np.push_back({n, e, r});
          }
    }
  }
  sort(np.begin(), np.end(), [](const Pair &a, const Pair &b) { return a.n != b.n ? a.n < b.n : a.e < b.e; });
  bool same = np.size() == pairs.size();
  if (same)
    for (size_t i = 0; i < np.size(); i++)
      if (np[i].n != pairs[i].n || np[i].e != pairs[i].e || np[i].r != pairs[i].r) {
        same = false;
        break;
      }
  if (!same) {
    pairs = np;
    needOrder = true;
  }
}

// A Newton step can move a node outside the initial search margin.
// Repeat at fixed grips if the final geometry introduced a loaded pair.
bool equilibrate(V &u, const V *inc, int iterations, double tol, double &res) {
  for (int attempt = 0; attempt < 8; ++attempt) {
    if (!relax(u, attempt == 0 ? inc : nullptr, iterations, tol, res))
      return false;
    rebuildPairs(u);
    if (!needOrder)
      return true;
    V R;
    double w = assemble(u, R, false);
    if (!isfinite(w))
      return false;
    res = 0;
    for (int i = 0; i < 3 * N; i++) {
      if (!isfinite(R[i]))
        return false;
      if (!fixd[i])
        res = max(res, abs(R[i]) / (i % 3 == 2 ? rotref : 1.0) / Fref);
    }
    // Recheck the shifted tangent as well as the residual on the new graph.
    if (res < tol) {
      buildOrder();
      assemble(u, R, true);
      dirichlet(nullptr, nullptr);
      if (ch.factor(shiftD, regdiag))
        return true;
    }
  }
  return false;
}

int solve_specimen() {
  int nm, co, maxEv, nchk;
  double lamMax, dl0, dlmax, dlmin, stopFrac, tol;
  if (!(cin >> Es >> sy >> H >> ef >> kc >> co >> lamMax >> dl0 >> dlmax >> dlmin >> stopFrac >> tol >>
        maxEv >> N >> NE >> NS >> nm))
    return 1;
  // Bounds keep all 2*N, 3*N, 9*N, 15*NE and local index arithmetic in range.
  if (!(N >= 2 && N <= 200000 && nm >= 2 && nm <= N && NS >= 1 && NS <= NE && NE <= 1000000 && Es > 0 &&
        sy > 0 && H >= 0 && ef > 0 && kc >= 0 && (co == 0 || co == 1) && lamMax > 0 && lamMax <= 10 &&
        dlmin >= 1e-12 && dlmin <= dl0 && dl0 <= dlmax && stopFrac >= 0 && stopFrac <= 1 && tol > 0 &&
        maxEv >= 1))
    return 1;
  contactOn = co;
  X.resize(2 * N);
  fixd.resize(3 * N);
  coef.resize(3 * N);
  nodeStrut.resize(N);
  for (int i = 0; i < N; i++) {
    if (!(cin >> X[2 * i] >> X[2 * i + 1] >> fixd[3 * i] >> fixd[3 * i + 1] >> fixd[3 * i + 2] >>
          coef[3 * i] >> coef[3 * i + 1] >> coef[3 * i + 2] >> nodeStrut[i]))
      return 1;
    if (i < nm ? nodeStrut[i] != -1 : nodeStrut[i] < 0 || nodeStrut[i] >= NS)
      return 1;
    if (abs(X[2 * i]) > 1e100 || abs(X[2 * i + 1]) > 1e100)
      return 1;
    for (int k = 3 * i; k < 3 * i + 3; k++)
      if ((fixd[k] != 0 && fixd[k] != 1) || (!fixd[k] && coef[k] != 0))
        return 1;
  }
  el.resize(NE);
  strutA.assign(NS, -1);
  strutB.assign(NS, -1);
  VI seen(NS), counts(NS);
  for (Elem &e : el) {
    if (!(cin >> e.a >> e.b >> e.strut >> e.pos >> e.npos >> e.t))
      return 1;
    int id = e.strut;
    if (e.a < 0 || e.b < 0 || e.a >= N || e.b >= N || e.a == e.b || id < 0 || id >= NS || !(e.t > 0) ||
        e.npos < 1 || e.npos > NE || e.pos != seen[id] || e.pos >= e.npos)
      return 1;
    if (e.pos == 0) {
      if (e.a >= nm)
        return 1;
      strutA[id] = e.a;
      counts[id] = e.npos;
    } else if (e.a != strutB[id] || e.npos != counts[id])
      return 1;
    if (e.pos == e.npos - 1 ? e.b >= nm : nodeStrut[e.b] != id)
      return 1;
    seen[id]++;
    strutB[id] = e.b;
    e.dx = X[2 * e.b] - X[2 * e.a];
    e.dy = X[2 * e.b + 1] - X[2 * e.a + 1];
    e.L = hypot(e.dx, e.dy);
    e.alive = true;
    if (!(e.L > 0 && e.L * e.L > 0 && isfinite(e.L)))
      return 1;
  }
  for (int i = 0; i < NS; ++i)
    if (!seen[i] || seen[i] != counts[i] || strutA[i] == strutB[i])
      return 1;
  if (!(cin >> nchk) || nchk < 0 || nchk > 100000)
    return 1;
  V chk(nchk);
  double prev = 0;
  for (auto &c : chk) {
    if (!(cin >> c) || c <= prev || c > lamMax)
      return 1;
    prev = c;
  }
  ep.assign(15 * NE, 0);
  epn = ep;
  double Lm = 0, tm = 0;
  for (auto &E : el) {
    Lm += E.L;
    tm += E.t;
  }
  Lm /= NE;
  tm /= NE;
  kref = Es * tm / Lm;
  rotref = Lm;
  Fref = sy * tm;
  if (!(Fref > 0 && kref > 0 && isfinite(Fref) && isfinite(kref) && kref * tm * tm > 0 &&
        isfinite(kref * tm * tm)))
    return 1;
  shiftD.assign(3 * N, 0);
  for (int i = 0; i < N; i++) {
    shiftD[3 * i] = shiftD[3 * i + 1] = kref;
    shiftD[3 * i + 2] = kref * tm * tm;
  }
  { // isolated nodes
    VI deg(N, 0);
    for (auto &E : el) {
      deg[E.a]++;
      deg[E.b]++;
    }
    for (int i = 0; i < N; i++)
      if (!deg[i])
        fixd[3 * i] = fixd[3 * i + 1] = fixd[3 * i + 2] = 1;
  }
  V u(3 * N, 0), R;
  double lam = 0, dl = dl0, res = 0;
  auto reaction = [&](const V &R) {
    double F = 0;
    for (int i = 0; i < 3 * N; i++)
      if (fixd[i])
        F += coef[i] * R[i];
    return F;
  };
  auto split = [&](double *s) {
    s[0] = s[1] = s[2] = 0;
    double q[3];
    for (int e = 0; e < NE; e++)
      if (el[e].alive) {
        element(e, u, nullptr, nullptr, false, nullptr, q);
        s[0] += q[0];
      }
    double c = 0;
    for (auto &p : pairs)
      c += contact(p, u, nullptr, nullptr);
    s[1] = c;
  };
  // energy ledger: stored elastic (alive), cumulative plastic (hardening+dissipation, all), lost elastic of
  // severed
  double plast = 0;
  auto commit = [&]() {
    double q[3];
    for (int e = 0; e < NE; e++)
      if (el[e].alive) {
        element(e, u, nullptr, nullptr, true, nullptr, q);
        plast += q[1] + q[2];
      }
    ep = epn;
  };
  auto worst = [&](int &arg) {
    double m = -1e9;
    arg = -1;
    for (int e = 0; e < NE; e++)
      if (el[e].alive) {
        double em;
        element(e, u, nullptr, nullptr, false, &em);
        if (em > m) {
          m = em;
          arg = e;
        }
      }
    return m / ef;
  };
  int nb = 0, ic = 0;
  double Fpk = 0;
  bool fail = false;
  double s2[3];
  auto dump = [&](const char *tag) {
    printf("STATE %s %.17g %d\n", tag, lam, N);
    for (int i = 0; i < 3 * N; i++)
      printf("%.17g%c", u[i], i % 3 == 2 ? '\n' : ' ');
    printf("ALIVE");
    for (int e = 0; e < NE; e++)
      printf(" %d", el[e].alive ? 1 : 0);
    printf("\nEP %d\n", 15 * NE);
    for (int e = 0; e < NE; e++) {
      for (int q = 0; q < 15; q++)
        printf("%.17g ", ep[15 * e + q]);
      printf("\n");
    }
    size_t nc = 0;
    for (auto &p : pairs)
      if (el[p.e].alive && contact(p, u, nullptr, nullptr) > 0)
        nc++;
    printf("CONTACT %zu\n", nc);
    for (auto &p : pairs)
      if (el[p.e].alive && contact(p, u, nullptr, nullptr) > 0)
        printf("%d %d %.17g\n", p.n, p.e, p.r);
  };
  rebuildPairs(u);
  split(s2);
  printf("H 0 0 0 0 0 0 0 0 0 1\n");
  double release = 0;
  while (lam < lamMax - 1e-12 && !fail) {
    double step = min(dl, lamMax - lam);
    if (ic < nchk && lam + step > chk[ic] - 1e-12 && chk[ic] > lam + 1e-12)
      step = chk[ic] - lam;
    V us = u;
    bool ok;
    int arg;
    double wr = 0;
    long it0 = nIter;
    for (;;) {
      u = us;
      V dup(3 * N, 0);
      for (int i = 0; i < 3 * N; i++)
        if (fixd[i])
          dup[i] = coef[i] * step;
      bool last = step <= dlmin * 1.0001;
      rebuildPairs(u);
      ok = equilibrate(u, &dup, last ? 400 : 40, tol, res);
      if (ok) {
        wr = worst(arg);
        if (wr > 1.02 && !last) {
          step = max(dlmin, step * (wr > 1.3 ? 0.25 : 0.5));
          continue;
        }
        break;
      }
      if (last)
        break;
      step = max(dlmin, step * 0.3);
    }
    if (!ok) {
      fail = true;
      printf("FAIL lam %.6g res %.3g\n", lam, res);
      break;
    }
    lam += step;
    commit();
    assemble(u, R, false);
    double F = reaction(R);
    split(s2);
    Fpk = max(Fpk, fabs(F));
    printf("H %.10g %.12g %d %.12g %.12g %.12g %.12g %.3g %d %d\n", lam, F, nb, s2[0], plast, s2[1], release,
           res, 0, stableFlag);
    bool any = false;
    while (wr > 1.0 && nb < maxEv) {
      any = true; // cascade at frozen grips: sever critical element(s)
      double e0 = s2[0] + s2[1] + plast;
      el[arg].alive = false;
      nb++;
      printf("B %d %d %.10g %.6g\n", arg, el[arg].strut, lam, wr);
      rebuildPairs(u);
      ok = equilibrate(u, nullptr, 600, tol, res);
      if (!ok) {
        fail = true;
        printf("FAIL cascade lam %.6g res %.3g\n", lam, res);
        break;
      }
      commit();
      assemble(u, R, false);
      F = reaction(R);
      split(s2);
      release += e0 - (s2[0] + s2[1] + plast);
      rebuildPairs(u);
      wr = worst(arg);
      printf("H %.10g %.12g %d %.12g %.12g %.12g %.12g %.3g %d %d\n", lam, F, nb, s2[0], plast, s2[1],
             release, res, 1, stableFlag);
    }
    if (wr > 1 && nb >= maxEv) {
      fail = true;
      printf("FAIL event limit\n");
    }
    if (ic < nchk && fabs(lam - chk[ic]) < 1e-9) {
      if (!fail)
        dump("chk");
      ic++;
    }
    rebuildPairs(u);
    long its = nIter - it0;
    if (any)
      dl = max(dlmin, min(step, dl));
    else if (its < 12)
      dl = min(dlmax, step * 1.5);
    else if (its > 30)
      dl = max(dlmin, step * 0.7);
    else
      dl = step;
    if (fabs(F) < stopFrac * Fpk && lam > 0.02 * lamMax && nb > 0) {
      break;
    }
    if (nb >= maxEv && lam < lamMax - 1e-12) {
      fail = true;
      printf("FAIL event limit\n");
      break;
    }
  }
  if (!fail)
    dump("end");
  printf("DONE lam %.8g broken %d iters %ld facs %ld fail %d\n", lam, nb, nIter, nFac, (int)fail);
  return fail ? 2 : 0;
}
int main() {
  try {
    return solve_specimen();
  } catch (const exception &e) {
    cerr << e.what() << '\n';
    return 3;
  }
}
