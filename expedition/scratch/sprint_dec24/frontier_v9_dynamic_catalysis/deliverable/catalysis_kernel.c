/*
 * catalysis_kernel.c
 *
 * Mean-field microkinetics of a catalyst driven by a periodic, piecewise
 * constant electrode potential or binding energy. Portable C99, one thread,
 * no global state, no dependencies beyond libm.
 *
 * Every elementary step j obeys detailed balance by construction:
 *     kf = k exp(-beta g),  kb = k exp((1 - beta) g),  kf / kb = exp(-g)
 * where g = (g0 + z U) / RT is the step free energy at the present potential.
 *
 * Part 1  linear networks: exact limit cycle from nonnegative matrix sums
 * Part 2  nonlinear networks (site pairs, lateral interactions): Rosenbrock
 *         integration of one period plus Newton iteration on the period map
 * Part 3  energy bookkeeping of the nitrogen / hydrogen network
 * Part 4  the bare three-step cycle, measured in units of RT and k
 * Part 5  deterministic differential evolution with feasibility-first ranking
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 8   /* surface states           */
#define SMAX 14  /* elementary steps         */
#define KMAX 128 /* phases per period        */
#define DMAX 24  /* design variables         */
#define POPMAX 65536
#define QE 1.602176634e-19

typedef double Mat[NMAX][NMAX];

static double cexp_(double x) { return fabs(x) <= 700 ? exp(x) : NAN; }
static double pos(double x) { return x > 0 ? x : 0; }

/* ------------------------------------------------------------------ */
/* Part 1: linear networks                                             */
/* ------------------------------------------------------------------ */

static void matmul(int n, Mat a, Mat b, Mat out) {
  /* Most proposals have three or four states. Keep the original summation
   * order while letting the compiler vectorise over columns. */
  if (n == 4) {
    double block[4][4];
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        block[i][j] = a[i][0]*b[0][j] + a[i][1]*b[1][j] + a[i][2]*b[2][j] + a[i][3]*b[3][j];
    for (int i = 0; i < 4; i++) memcpy(out[i], block[i], sizeof block[i]);
    return;
  }
  if (n == 3) {
    double block[3][3];
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        block[i][j] = a[i][0]*b[0][j] + a[i][1]*b[1][j] + a[i][2]*b[2][j];
    for (int i = 0; i < 3; i++) memcpy(out[i], block[i], sizeof block[i]);
    return;
  }
  Mat r = {{0}};
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      double s = 0;
      for (int k = 0; k < n; k++) s += a[i][k] * b[k][j];
      r[i][j] = s;
    }
  memcpy(out, r, sizeof(Mat));
}

static void scale_columns(int n, Mat a, double total) {
  for (int j = 0; j < n; j++) {
    double c = 0;
    for (int i = 0; i < n; i++) c += a[i][j];
    for (int i = 0; i < n; i++) a[i][j] *= total / c;
  }
}

/* E = exp(W t) and S = integral of exp(W u) over [0, t] for a generator W
 * (columns sum to zero). Uniformisation keeps every partial sum nonnegative,
 * reducing cancellation inside the propagator. */
static void propagator(int n, Mat W, double t, Mat E, Mat S) {
  double q = 0;
  for (int i = 0; i < n; i++)
    if (-W[i][i] > q) q = -W[i][i];
  int doublings = 0;
  double x = q * t;
  while (x > 0.25) { x *= 0.5; doublings++; }
  double h = ldexp(t, -doublings), ex = exp(-x);
  Mat B, T;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      B[i][j] = (W[i][j] + (i == j ? q : 0.0)) * h;
      T[i][j] = (i == j);
      E[i][j] = S[i][j] = 0;
    }
  /* Integrated series coefficients. Reuse identical divisors across orders. */
  double divs[32];
  for (int i = 2; i < 32; i++) divs[i] = x / i;
  for (int k = 0; k < 16; k++) {
    double term = 1.0 / (k + 1), c = term;
    for (int m = 0; m < 15; m++) { term *= divs[k + 2 + m]; c += term; }
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) { E[i][j] += ex * T[i][j]; S[i][j] += ex * h * c * T[i][j]; }
    if (k == 15) break;
    matmul(n, T, B, T);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) T[i][j] /= (k + 1);
  }
  for (int r = 0; r < doublings; r++) {
    Mat X;
    matmul(n, E, S, X);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) S[i][j] += X[i][j];
    matmul(n, E, E, E);
    h *= 2;
    scale_columns(n, E, 1.0);
    scale_columns(n, S, h);
  }
}

/* Stationary vector of a column-stochastic matrix (Grassmann, Taksar, Heyman:
 * elimination without subtraction). Only off-diagonal entries are read. */
static void stationary(int n, Mat P, double *p) {
  Mat A;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) A[i][j] = P[j][i];
  for (int k = n - 1; k > 0; k--) {
    double s = 0;
    for (int j = 0; j < k; j++) s += A[k][j];
    if (!(s > 0)) s = 1e-300;
    for (int i = 0; i < k; i++) A[i][k] /= s;
    for (int i = 0; i < k; i++)
      for (int j = 0; j < k; j++) A[i][j] += A[i][k] * A[k][j];
  }
  double total = 1;
  p[0] = 1;
  for (int k = 1; k < n; k++) {
    p[k] = 0;
    for (int i = 0; i < k; i++) p[k] += p[i] * A[i][k];
    total += p[k];
  }
  for (int k = 0; k < n; k++) p[k] /= total;
}

/* Limit cycle of a linear network. kf, kb: K x s rates. flux: K x s, the net
 * step extents of each phase divided by the full period. start: K x n
 * occupancies at the start of each phase. mean: K x n, phase integrals of the
 * occupancies divided by the period. Returns 0, or 1 on invalid sizes. */
static int linear_cycle(int n, int s, int K, const int *from, const int *to, const double *kf,
                    const double *kb, const double *dt, double *flux, double *start, double *mean, double *gap) {
  if (n < 2 || n > NMAX || s < 1 || s > SMAX || K < 1 || K > KMAX) return 1;
  if (!from || !to || !kf || !kb || !dt || !flux || !start || !mean) return 1;
  for (int j = 0; j < s; j++)
    if (from[j] < 0 || from[j] >= n || to[j] < 0 || to[j] >= n || from[j] == to[j]) return 1;
  Mat *E = malloc((size_t)K * sizeof(Mat)), *S = malloc((size_t)K * sizeof(Mat));
  if (!E || !S) { free(E); free(S); return 1; }
  Mat P;
  double p[NMAX], next[NMAX], period = 0;
  for (int k = 0; k < K; k++) {
    if (!(dt[k] > 0) || !isfinite(period + dt[k])) goto invalid;
    Mat W;
    memset(W, 0, sizeof(Mat));
    for (int j = 0; j < s; j++) {
      int a = from[j], b = to[j];
      double f = kf[k * s + j], r = kb[k * s + j];
      if (!(f >= 0 && r >= 0) || !isfinite(f + r)) goto invalid;
      W[b][a] += f; W[a][a] -= f; W[a][b] += r; W[b][b] -= r;
    }
    for (int i = 0; i < n; i++)
      if (!isfinite(W[i][i] * dt[k])) goto invalid;
    if (K == 1) memcpy(P, W, sizeof(Mat));
    else {
      propagator(n, W, dt[k], E[k], S[k]);
      if (k == 0) memcpy(P, E[0], sizeof(Mat));
      else matmul(n, E[k], P, P);
    }
    period += dt[k];
  }
  stationary(n, P, p);
  for (int k = 0; k < K; k++) {
    for (int i = 0; i < n; i++) {
      double m = 0, e = 0;
      if (K == 1) { m = p[i]; e = p[i]; }
      else
        for (int j = 0; j < n; j++) { m += S[k][i][j] * p[j]; e += E[k][i][j] * p[j]; }
      start[k * n + i] = p[i];
      mean[k * n + i] = K == 1 ? m : m / period;
      next[i] = e;
    }
    memcpy(p, next, (size_t)n * sizeof(double));
    for (int j = 0; j < s; j++)
      flux[k * s + j] = kf[k * s + j] * mean[k * n + from[j]] - kb[k * s + j] * mean[k * n + to[j]];
  }
  for (int i = 0; i < K * n; i++)
    if (!(start[i] >= 0 && mean[i] >= 0) || !isfinite(start[i] + mean[i])) goto invalid;
  for (int i = 0; i < K * s; i++) if (!isfinite(flux[i])) goto invalid;
  if (gap) {
    *gap = 0;
    for (int i = 0; i < n; i++) *gap = fmax(*gap, fabs(p[i] - start[i]));
  }
  free(E); free(S);
  return 0;
invalid:
  free(E); free(S);
  return 1;
}

int dc_linear_cycle(int n, int s, int K, const int *from, const int *to, const double *kf,
                    const double *kb, const double *dt, double *flux, double *start, double *mean) {
  return linear_cycle(n, s, K, from, to, kf, kb, dt, flux, start, mean, NULL);
}

/* ------------------------------------------------------------------ */
/* Part 2: nonlinear networks                                          */
/* ------------------------------------------------------------------ */

typedef struct {
  int n, s, sites, first[3], interacting;
  int in[SMAX][2], out[SMAX][2]; /* reactant and product states, -1 if absent */
  double z[SMAX], beta[SMAX], lnk[SMAX], g0[SMAX];
  double w[NMAX][NMAX]; /* lateral interaction energies / RT */
  double total[2];      /* occupancy sum of each site type   */
} Net;

static void net_rates(const Net *o, double U, const double *y, double *r, double dr[SMAX][NMAX]) {
  for (int j = 0; j < o->s; j++) {
    double g = o->g0[j] + o->z[j] * U, dg[NMAX] = {0};
    if (o->interacting) for (int i = 0; i < o->n; i++) {
      for (int e = 0; e < 2; e++) {
        if (o->out[j][e] >= 0) dg[i] += o->w[o->out[j][e]][i];
        if (o->in[j][e] >= 0) dg[i] -= o->w[o->in[j][e]][i];
      }
      g += dg[i] * y[i];
    }
    double kf = cexp_(o->lnk[j] - o->beta[j] * g), kb = cexp_(o->lnk[j] + (1 - o->beta[j]) * g);
    int a = o->in[j][0], a2 = o->in[j][1], b = o->out[j][0], b2 = o->out[j][1];
    double ya2 = a2 >= 0 ? y[a2] : 1, yb2 = b2 >= 0 ? y[b2] : 1;
    double f = kf * y[a] * ya2, v = kb * y[b] * yb2;
    r[j] = f - v;
    if (!dr) continue;
    for (int i = 0; i < o->n; i++) dr[j][i] = (-o->beta[j] * f - (1 - o->beta[j]) * v) * dg[i];
    dr[j][a] += kf * ya2;
    if (a2 >= 0) dr[j][a2] += kf * y[a];
    dr[j][b] -= kb * yb2;
    if (b2 >= 0) dr[j][b2] -= kb * y[b];
  }
}

static void net_rhs(const Net *o, const double *r, double *f) {
  for (int i = 0; i < o->n; i++) f[i] = 0;
  for (int j = 0; j < o->s; j++)
    for (int e = 0; e < 2; e++) {
      if (o->in[j][e] >= 0) f[o->in[j][e]] -= r[j];
      if (o->out[j][e] >= 0) f[o->out[j][e]] += r[j];
    }
}

static int lu_factor(int n, Mat A, int *piv) {
  for (int k = 0; k < n; k++) {
    int m = k;
    for (int i = k + 1; i < n; i++)
      if (fabs(A[i][k]) > fabs(A[m][k])) m = i;
    piv[k] = m;
    if (A[m][k] == 0 || !isfinite(A[m][k])) return 1;
    if (m != k)
      for (int j = 0; j < n; j++) { double t = A[k][j]; A[k][j] = A[m][j]; A[m][j] = t; }
    for (int i = k + 1; i < n; i++) {
      A[i][k] /= A[k][k];
      for (int j = k + 1; j < n; j++) A[i][j] -= A[i][k] * A[k][j];
    }
  }
  return 0;
}

static void lu_solve(int n, Mat A, const int *piv, double *b) {
  for (int k = 0; k < n; k++) { double t = b[piv[k]]; b[piv[k]] = b[k]; b[k] = t; }
  for (int i = 1; i < n; i++)
    for (int j = 0; j < i; j++) b[i] -= A[i][j] * b[j];
  for (int i = n - 1; i >= 0; i--) {
    for (int j = i + 1; j < n; j++) b[i] -= A[i][j] * b[j];
    b[i] /= A[i][i];
  }
}

static int net_renormalise(const Net *o, double *y) {
  for (int k = 0; k < o->sites; k++) {
    double t = 0;
    for (int i = o->first[k]; i < o->first[k + 1]; i++) { if (y[i] < 0) y[i] = 0; t += y[i]; }
    if (!(t > 0) || !isfinite(t)) return 1;
    for (int i = o->first[k]; i < o->first[k + 1]; i++) y[i] *= o->total[k] / t;
  }
  return 0;
}

/* RODAS3 (four stages, order three, stiffly accurate) over one phase of
 * length T. ext accumulates step extents with the same quadrature, so mass
 * balance between ext and y is exact up to rounding. */
static int net_phase(const Net *o, double U, double *y, double T, double *ext, double tol) {
  static const double a[4][3] = {{0, 0, 0}, {0, 0, 0}, {2, 0, 0}, {2, 0, 1}};
  static const double c[4][3] = {{0, 0, 0}, {4, 0, 0}, {1, -1, 0}, {1, -1, -8.0 / 3}};
  static const double m[4] = {2, 0, 1, 1};
  int n = o->n;
  double t = 0, h = T < 1e-9 ? T : 1e-9;
  for (int it = 0; t < T; it++) {
    if (it > 6000 || !(h > 0)) return 1;
    if (h > T - t) h = T - t;
    double r0[SMAX], dr[SMAX][NMAX];
    Mat A;
    int piv[NMAX];
    net_rates(o, U, y, r0, dr);
    for (int k = 0; k < n; k++) {
      double col[SMAX], g[NMAX];
      for (int j = 0; j < o->s; j++) col[j] = dr[j][k];
      net_rhs(o, col, g);
      for (int i = 0; i < n; i++) A[i][k] = -g[i] + (i == k ? 2.0 / h : 0.0);
    }
    if (lu_factor(n, A, piv)) return 1;
    double Ky[4][NMAX], Kq[4][SMAX], err = 0;
    for (int s = 0; s < 4; s++) {
      double ys[NMAX], r[SMAX], f[NMAX];
      for (int i = 0; i < n; i++) {
        ys[i] = y[i];
        for (int l = 0; l < s; l++) ys[i] += a[s][l] * Ky[l][i];
      }
      if (s < 2) memcpy(r, r0, (size_t)o->s * sizeof(double));
      else net_rates(o, U, ys, r, 0);
      net_rhs(o, r, f);
      for (int i = 0; i < n; i++) {
        Ky[s][i] = f[i];
        for (int l = 0; l < s; l++) Ky[s][i] += c[s][l] * Ky[l][i] / h;
      }
      lu_solve(n, A, piv, Ky[s]);
      for (int j = 0; j < o->s; j++) {
        double v = r[j];
        for (int i = 0; i < n; i++) v += dr[j][i] * Ky[s][i];
        for (int l = 0; l < s; l++) v += c[s][l] * Kq[l][j] / h;
        Kq[s][j] = v * h / 2;
      }
    }
    for (int i = 0; i < n; i++) {
      double e = fabs(Ky[3][i]) / (tol * (1e-6 + fabs(y[i])) + 1e-13);
      if (!isfinite(e)) { err = INFINITY; break; }
      if (e > err) err = e;
    }
    if (!isfinite(err)) { h *= 0.1; continue; }
    double fac = 0.9 * pow(err + 1e-12, -1.0 / 3);
    fac = fac > 8 ? 8 : (fac < 0.1 ? 0.1 : fac);
    if (err > 1) { h *= fac < 0.9 ? fac : 0.9; continue; }
    t += h;
    for (int s = 0; s < 4; s++) {
      for (int i = 0; i < n; i++) y[i] += m[s] * Ky[s][i];
      for (int j = 0; j < o->s; j++) ext[j] += m[s] * Kq[s][j];
    }
    if (net_renormalise(o, y)) return 1;
    h *= fac;
    if (T - t < 1e-13 * T) break;
  }
  return 0;
}

static int net_period(const Net *o, int K, const double *U, const double *dt, double *y, double *ext, double tol,
                      double *starts) {
  for (int k = 0; k < K; k++) {
    if (starts) memcpy(starts + k * o->n, y, (size_t)o->n * sizeof(double));
    if (net_phase(o, U[k], y, dt[k], ext ? ext + k * o->s : (double[SMAX]){0}, tol)) return 1;
  }
  return 0;
}

/* Limit cycle (K > 1) or steady state (K = 1). flux: K x s, extents / period.
 * closure: largest |theta(T) - theta(0)| actually measured over one period. */
static int net_cycle(const Net *o, int K, const double *U, const double *dt, double tol, double close_tol,
                     double *flux, double *ystart, double *closure) {
  int n = o->n, dep[NMAX], home[NMAX], nd = 0;
  double y[NMAX] = {0}, period = 0;
  for (int k = 0; k < o->sites; k++) {
    y[o->first[k]] = o->total[k];
    for (int i = o->first[k] + 1; i < o->first[k + 1]; i++) { dep[nd] = i; home[nd++] = o->first[k]; }
  }
  for (int k = 0; k < K; k++) period += dt[k];
  if (K == 1) {
    double r[SMAX], f[NMAX], ext[SMAX] = {0}, worst = 0, scale = 0;
    if (net_phase(o, U[0], y, 1e10, ext, tol)) return 1;
    net_rates(o, U[0], y, r, 0);
    net_rhs(o, r, f);
    for (int j = 0; j < o->s; j++) { flux[j] = r[j]; scale = fmax(scale, fabs(r[j])); }
    for (int i = 0; i < n; i++) worst = fmax(worst, fabs(f[i]));
    memcpy(ystart, y, (size_t)n * sizeof(double));
    *closure = scale > 0 ? worst / scale : 1;
    return 0;
  }
  double d = 1;
  for (int it = 0; it < 24; it++) {
    double y1[NMAX];
    memcpy(y1, y, sizeof y);
    memset(flux, 0, (size_t)(K * o->s) * sizeof(double));
    if (net_period(o, K, U, dt, y1, flux, tol, ystart)) return 1;
    d = 0;
    for (int i = 0; i < n; i++) d = fmax(d, fabs(y1[i] - y[i]));
    if (d < close_tol) break;
    if (it < 2) { memcpy(y, y1, sizeof y); continue; }
    Mat A;
    double rhs[NMAX];
    int piv[NMAX];
    for (int k = 0; k < nd; k++) {
      double yp[NMAX], e = (y[home[k]] > 1e-5 ? 1 : -1) * 1e-6;
      memcpy(yp, y, sizeof y);
      yp[dep[k]] += e; yp[home[k]] -= e;
      if (net_period(o, K, U, dt, yp, 0, tol, NULL)) return 1;
      for (int i = 0; i < nd; i++) A[i][k] = (i == k) - (yp[dep[i]] - y1[dep[i]]) / e;
    }
    for (int i = 0; i < nd; i++) rhs[i] = y1[dep[i]] - y[dep[i]];
    if (lu_factor(nd, A, piv)) return 1;
    lu_solve(nd, A, piv, rhs);
    for (int i = 0; i < nd; i++) y[dep[i]] = pos(y[dep[i]] + rhs[i]);
    for (int k = 0; k < o->sites; k++) {
      double t = 0;
      for (int i = o->first[k] + 1; i < o->first[k + 1]; i++) t += y[i];
      if (t > o->total[k]) {
        for (int i = o->first[k] + 1; i < o->first[k + 1]; i++) y[i] *= o->total[k] / t;
        t = o->total[k];
      }
      y[o->first[k]] = o->total[k] - t;
    }
  }
  *closure = d;
  for (int j = 0; j < K * o->s; j++) flux[j] /= period;
  return !(d < close_tol);
}

/* ------------------------------------------------------------------ */
/* Part 3: nitrogen reduction against hydrogen evolution               */
/*                                                                     */
/* states  0 free, 1 *N2, 2 *N2H, 3 *H                                 */
/* steps   0: * -> *N2        1: *N2 -> *N2H (1 e)   2: *N2H -> * (5 e) */
/*         3: * -> *H (1 e)   4: *H -> * + H2 (1 e)                    */
/* ------------------------------------------------------------------ */

enum { NS = 5 };
static const int FROM5[NS] = {0, 1, 2, 0, 3}, TO5[NS] = {1, 2, 0, 3, 0};

/* cfg layout, all energies in eV, potentials in V against RHE */
enum {
  C_K = 0, C_ALPHA = 5, C_DELTA, C_AH, C_DH, C_CDL, C_RT, C_SITES, C_ANODE, C_NE, C_E0,
  C_Z = 15, C_BETA = 20, C_RS = 25, C_TAFEL, C_WHH, C_WHA, C_KHOP, C_SHIFT, C_LEN
};
/* score layout */
enum { R_TOF = 0, R_FE, R_ETA, R_CAP, R_POWER, R_DISS, R_H2OUT, R_H2IN, R_IPEAK, R_CLOSURE, R_LEN };

int dc_cfg_length(void) { return C_LEN; }
int dc_score_length(void) { return R_LEN; }

/* shift moves the scaling line itself (zero for site type A) */
static void ladder5(const double *cfg, double G, double shift, double *g) {
  double G2 = cfg[C_ALPHA] * G + cfg[C_DELTA] + shift, GH = cfg[C_AH] * G + cfg[C_DH];
  g[0] = G; g[1] = G2 - G; g[2] = -cfg[C_NE] * cfg[C_E0] - G2; g[3] = GH; g[4] = -GH;
}

/* Waveforms: 0 = K free levels, 1 = square with equal halves, 2 = sine,
 * 3 = sawtooth (2 and 3 as staircases of `stairs` equal steps).
 * Returns the number of phases, or 0 on bad input. */
static int waveform(int kind, int K, int stairs, const double *w, double *U, double *dt, double *slope) {
  double pi = 3.14159265358979323846;
  if (kind == 0) {
    if (K < 1 || K > KMAX) return 0;
    if (K == 1) { U[0] = w[0]; dt[0] = 1; slope[0] = 0; return 1; }
    double T = exp(w[2 * K]), sum = 0;
    for (int k = 0; k < K; k++) sum += exp(w[K + k]);
    for (int k = 0; k < K; k++) { U[k] = w[k]; dt[k] = T * exp(w[K + k]) / sum; slope[k] = 0; }
    return K;
  }
  double mean = w[0], amp = w[1], T = exp(w[2]);
  int N = kind == 1 ? 2 : stairs;
  if (N < 2 || N > KMAX) return 0;
  for (int k = 0; k < N; k++) {
    double x = (k + 0.5) / N;
    dt[k] = T / N;
    if (kind == 1) { U[k] = mean + (k ? -amp : amp); slope[k] = 0; }
    else if (kind == 2) { U[k] = mean + amp * sin(2 * pi * x); slope[k] = amp * 2 * pi / T * cos(2 * pi * x); }
    else { U[k] = mean + amp * (2 * x - 1); slope[k] = 2 * amp / T; }
  }
  return N;
}

/* Energy bookkeeping per site and second, in eV.
 * account 0 (regenerative): the supply takes back every returned charge at its
 *   own voltage, so each potential jump costs C dU^2 / 2 and nothing more.
 * account 1 (one way): the supply recovers nothing. Phases with net anodic
 *   current earn no credit and each cathodic jump costs C dU (V_cell).
 * In both, hydrogen that is re-oxidised is charged at its full 2 x 1.229 eV. */
static void bookkeeping(const double *cfg, int kind, int account, int blocks, int s, int K, const double *U,
                        const double *dt, const double *slope, const double *flux, double *r) {
  double per = 0, tof = 0, h2out = 0, h2in = 0, power = 0, ipk = 0, cap = 0, va = cfg[C_ANODE];
  double q = cfg[C_CDL] * 1e-6 / (QE * cfg[C_SITES]); /* electrons per site and volt */
  for (int k = 0; k < K; k++) per += dt[k];
  for (int k = 0; k < K; k++) {
    double i = 0, h = 0;
    for (int b = 0; b < blocks; b++) {
      const double *f = flux + k * s + 5 * b;
      tof += f[2];
      h += f[4];
      for (int j = 0; j < NS; j++) i += cfg[C_Z + j] * f[j];
    }
    if (s == 5 * blocks + 1 && blocks == 1) h += flux[k * s + 5]; /* 2 *H -> H2 */
    h2out += pos(h); h2in += pos(-h);
    ipk = fmax(ipk, fabs(i) * per / dt[k]);
    double icap = -q * slope[k] * dt[k] / per;
    power += account ? pos((i + icap) * (va - U[k])) : i * (va - U[k]);
  }
  if (K > 1) {
    if (kind <= 1)
      for (int k = 0; k < K; k++) {
        double a = U[k], b = U[(k + 1) % K];
        cap += account ? q * pos(a - b) * (va - b) / per : 0.5 * q * (a - b) * (a - b) / per;
      }
    else {
      double span = slope[0] * per, pi = 3.14159265358979323846;
      double rc = cfg[C_RS] * cfg[C_CDL] * 1e-6, amp = slope[0] * per / (2 * pi * cos(pi / K));
      if (kind == 2) cap = 2 * pi * pi * q * amp * amp * rc / per / (1 + pow(2 * pi * rc / per, 2)) / per;
      else {
        double lo = U[0] - 0.5 * span / K; /* level right after the flyback */
        cap = q * span * span * rc / per / per;
        cap += account ? q * pos(span) * (va - lo) / per : 0.5 * q * span * span / per;
      }
    }
  }
  power += 2 * va * h2in;
  double useful = cfg[C_NE] * (va - cfg[C_E0]) * tof, all = power + cap;
  r[R_TOF] = tof;
  r[R_FE] = cfg[C_NE] * tof / (cfg[C_NE] * fabs(tof) + 2 * h2out + 1e-300);
  r[R_ETA] = (all > 0 && tof > 0 && useful <= all) ? useful / all : -1;
  r[R_CAP] = cap;
  r[R_POWER] = all;
  r[R_H2OUT] = h2out;
  r[R_H2IN] = h2in;
  r[R_IPEAK] = ipk;
}

static void add_step(Net *o, int a, int a2, int b, int b2, double z, double beta, double lnk, double g) {
  int j = o->s++;
  o->in[j][0] = a; o->in[j][1] = a2; o->out[j][0] = b; o->out[j][1] = b2;
  o->z[j] = z; o->beta[j] = beta; o->lnk[j] = lnk; o->g0[j] = g;
}

/* blocks = 1: x = [G, waveform...]; blocks = 2: x = [G_A, G_B, share_A,
 * waveform...] with *N2H hopping between the two site types.
 * Returns 0 on success. Optional output arrays may be NULL. */
int dc_nitrogen(const double *cfg, int blocks, int kind, int K, int stairs, int account, double tol, double close_tol,
                const double *x, double *r, int *phases, double *Uout, double *dtout, double *fluxout,
                double *startout) {
  if (!cfg || !x || !r || (blocks != 1 && blocks != 2) || kind < 0 || kind > 3 ||
      account < 0 || account > 1 || !(tol > 0 && close_tol > 0) ||
      (blocks == 2 && (!(x[2] > 0 && x[2] < 1) || !(cfg[C_KHOP] > 0) ||
                       cfg[C_WHH] || cfg[C_WHA] || cfg[C_TAFEL]))) return 1;
  for (int i = 0; i < C_LEN; i++) if (!isfinite(cfg[i])) return 1;
  for (int j = 0; j < NS; j++)
    if (cfg[j] <= 0 || cfg[C_BETA + j] < 0 || cfg[C_BETA + j] > 1) return 1;
  if (cfg[C_RT] <= 0 || cfg[C_SITES] <= 0 || cfg[C_CDL] < 0 || cfg[C_RS] < 0 || cfg[C_TAFEL] < 0) return 1;
  double U[KMAX], dt[KMAX], slope[KMAX], *buf = malloc(sizeof(double) * KMAX * (SMAX * 3 + NMAX * 2));
  if (!buf) return 1;
  double *flux = buf, *kf = buf + KMAX * SMAX, *kb = kf + KMAX * SMAX, *start = kb + KMAX * SMAX;
  double *mean = start + KMAX * NMAX, rt = cfg[C_RT], closure = 0, g[2][NS];
  int N = (blocks == 1 || blocks == 2) ? waveform(kind, K, stairs, x + (blocks == 1 ? 1 : 3), U, dt, slope) : 0;
  int s = NS, n = 4, bad = N == 0;
  double hop = blocks == 2 ? cfg[C_ALPHA] * (x[1] - x[0]) + cfg[C_SHIFT] : 0; /* *N2H from A to B */
  for (int j = 0; j < R_LEN; j++) r[j] = -1;
  double period = 0;
  for (int k = 0; k < N; k++) {
    period += dt[k];
    if (!isfinite(U[k]) || !isfinite(slope[k]) || !(dt[k] > 0) || !isfinite(period)) bad = 1;
  }
  if (bad) { free(buf); return 1; }
  ladder5(cfg, x[0], 0, g[0]);
  int linear = blocks == 1 && cfg[C_TAFEL] == 0 && cfg[C_WHH] == 0 && cfg[C_WHA] == 0;
  if (linear) {
    for (int k = 0; k < N; k++)
      for (int j = 0; j < NS; j++) {
        double e = (g[0][j] + cfg[C_Z + j] * U[k]) / rt, l = log(cfg[C_K + j]);
        kf[k * s + j] = cexp_(l - cfg[C_BETA + j] * e);
        kb[k * s + j] = cexp_(l + (1 - cfg[C_BETA + j]) * e);
      }
    bad = linear_cycle(n, s, N, FROM5, TO5, kf, kb, dt, flux, start, mean, &closure);
    if (!(closure < close_tol)) bad = 1;
  } else {
    Net o;
    double Ur[KMAX];
    memset(&o, 0, sizeof o);
    o.sites = blocks; n = o.n = 4 * blocks;
    for (int b = 0; b <= blocks; b++) o.first[b] = 4 * b;
    o.total[0] = blocks == 1 ? 1 : x[2]; o.total[1] = 1 - o.total[0];
    if (blocks == 2) ladder5(cfg, x[1], cfg[C_SHIFT], g[1]);
    for (int b = 0; b < blocks; b++)
      for (int j = 0; j < NS; j++)
        add_step(&o, 4 * b + FROM5[j], -1, 4 * b + TO5[j], -1, cfg[C_Z + j] / rt, cfg[C_BETA + j], log(cfg[C_K + j]),
                 g[b][j] / rt);
    if (blocks == 2) add_step(&o, 2, 4, 0, 6, 0, 0.5, log(cfg[C_KHOP]), hop / rt);
    else {
      if (cfg[C_TAFEL] > 0) add_step(&o, 3, 3, 0, 0, 0, 0.5, log(cfg[C_TAFEL]), -2 * g[0][3] / rt);
      o.interacting = cfg[C_WHH] != 0 || cfg[C_WHA] != 0;
      o.w[3][3] = cfg[C_WHH] / rt;
      o.w[1][3] = o.w[3][1] = o.w[2][3] = o.w[3][2] = cfg[C_WHA] / rt;
    }
    s = o.s;
    for (int k = 0; k < N; k++) Ur[k] = U[k];
    bad = net_cycle(&o, N, Ur, dt, tol, close_tol, flux, start, &closure);
  }
  if (!bad) {
    bookkeeping(cfg, kind, account, blocks, s, N, U, dt, slope, flux, r);
    double tof[4] = {0}, worst = 0;
    for (int k = 0; k < N; k++)
      for (int j = 0; j < 4; j++)
        for (int b = 0; b < blocks; b++) tof[j] += flux[k * s + 5 * b + j] * (j < 3);
    for (int j = 0; j < 2; j++) worst = fmax(worst, fabs(tof[j] - tof[2]));
    if (!linear && !(worst <= 1e-3 * fabs(tof[2]))) r[R_ETA] = -1;
    /* dissipation: minus the sum of flux times step energy, over all steps */
    double diss = 0;
    for (int k = 0; k < N; k++) {
      for (int b = 0; b < blocks; b++)
        for (int j = 0; j < NS; j++) diss -= flux[k * s + 5 * b + j] * (g[b][j] + cfg[C_Z + j] * U[k]);
      if (blocks == 2) diss -= flux[k * s + 10] * hop;
      if (blocks == 1 && s == 6) diss -= flux[k * s + 5] * -2 * g[0][3];
    }
    r[R_DISS] = diss;
    r[R_CLOSURE] = closure;
  }
  for (int j = 0; j < R_LEN; j++) if (!isfinite(r[j])) bad = 1;
  if (bad) { free(buf); return 1; }
  if (phases) *phases = N;
  if (Uout) memcpy(Uout, U, (size_t)N * sizeof(double));
  if (dtout) memcpy(dtout, dt, (size_t)N * sizeof(double));
  if (fluxout) memcpy(fluxout, flux, (size_t)(N * s) * sizeof(double));
  if (startout) memcpy(startout, start, (size_t)(N * n) * sizeof(double));
  free(buf);
  return bad;
}

/* ------------------------------------------------------------------ */
/* Part 4: bare cycle * -> I1 -> I2 -> *, energies in RT, rates in k    */
/* step energies G, (alpha - 1) G + delta, -alpha G - delta,            */
/* plus the potential U on steps 0 and 1                                */
/* ------------------------------------------------------------------ */

static const int FROM3[3] = {0, 1, 2}, TO3[3] = {1, 2, 0};

static void ladder3(double alpha, double delta, double G, double U, double *g) {
  g[0] = G + U; g[1] = (alpha - 1) * G + delta + U; g[2] = -alpha * G - delta;
}

/* cp = [alpha, delta, shift of the second site's line]. knob 0: static x = [G, U]. knob 1: pulsed binding,
 * x = [G_1..G_K, U, ln w_1..K, ln T]. knob 2: pulsed potential,
 * x = [G, U_1..U_K, ln w_1..K, ln T]. knob 3: static pair of sites with both
 * intermediates hopping (rate khop), x = [G_A, G_B, share_A, U].
 * out = [turnover rate, dissipation per turnover, largest flux mismatch]. */
int dc_cycle(const double *cp, double khop, int knob, int K, const double *x, double *out, double *start) {
  double g[KMAX][3], kf[KMAX * 3], kb[KMAX * 3], dt[KMAX], flux[KMAX * SMAX], st[KMAX * NMAX], mean[KMAX * 3];
  if (!cp || !x || !out || knob < 0 || knob > 3 ||
      (knob == 3 && (!(khop > 0) || !(x[2] > 0 && x[2] < 1)))) return 1;
  out[0] = 0; out[1] = 1e9; out[2] = 1;
  if (knob == 0) K = 1;
  if (K < 1 || K > 8) return 1;
  double J = 0, D = 0, tot[3] = {0, 0, 0};
  if (knob == 3) {
    Net o;
    double U = 0, one = 1, closure = 0, gg[2][3];
    memset(&o, 0, sizeof o);
    o.n = 6; o.sites = 2; o.first[1] = 3; o.first[2] = 6;
    o.total[0] = x[2]; o.total[1] = 1 - x[2];
    for (int b = 0; b < 2; b++) {
      ladder3(cp[0], cp[1] + b * cp[2], x[b], x[3], gg[b]);
      for (int j = 0; j < 3; j++) add_step(&o, 3 * b + FROM3[j], -1, 3 * b + TO3[j], -1, 0, 0.5, 0, gg[b][j]);
    }
    double e1 = x[1] - x[0], e2 = cp[0] * (x[1] - x[0]) + cp[2];
    add_step(&o, 1, 3, 0, 4, 0, 0.5, log(khop), e1);
    add_step(&o, 2, 3, 0, 5, 0, 0.5, log(khop), e2);
    if (net_cycle(&o, 1, &U, &one, 1e-4, 1, flux, st, &closure)) return 1;
    for (int j = 0; j < 3; j++) tot[j] = flux[j] + flux[3 + j];
    for (int b = 0; b < 2; b++)
      for (int j = 0; j < 3; j++) D -= flux[3 * b + j] * gg[b][j];
    D -= flux[6] * e1 + flux[7] * e2;
    if (start) memcpy(start, st, 6 * sizeof(double));
  } else {
    if (knob == 0) { ladder3(cp[0], cp[1], x[0], x[1], g[0]); dt[0] = 1; }
    else {
      const double *w = x + K + 1;
      double T = exp(w[K]), sum = 0;
      for (int k = 0; k < K; k++) sum += exp(w[k]);
      for (int k = 0; k < K; k++) {
        dt[k] = T * exp(w[k]) / sum;
        ladder3(cp[0], cp[1], knob == 1 ? x[k] : x[0], knob == 1 ? x[K] : x[1 + k], g[k]);
      }
    }
    for (int k = 0; k < K; k++)
      for (int j = 0; j < 3; j++) { kf[3 * k + j] = cexp_(-0.5 * g[k][j]); kb[3 * k + j] = cexp_(0.5 * g[k][j]); }
    if (dc_linear_cycle(3, 3, K, FROM3, TO3, kf, kb, dt, flux, st, mean)) return 1;
    for (int k = 0; k < K; k++)
      for (int j = 0; j < 3; j++) { tot[j] += flux[3 * k + j]; D -= flux[3 * k + j] * g[k][j]; }
    if (start) memcpy(start, st, (size_t)(3 * K) * sizeof(double));
  }
  J = (tot[0] + tot[1] + tot[2]) / 3;
  out[0] = J;
  out[2] = fmax(fabs(tot[0] - J), fmax(fabs(tot[1] - J), fabs(tot[2] - J))) / fmax(fabs(J), 1e-300);
  if (J > 1e-200 && out[2] < 1e-3) out[1] = D / J;
  return 0;
}

/* ------------------------------------------------------------------ */
/* Part 5: search                                                      */
/* ------------------------------------------------------------------ */

typedef struct { uint64_t s; } Rng;
static double uni(Rng *r) { /* splitmix64 */
  uint64_t z = (r->s += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return (double)((z ^ (z >> 31)) >> 11) * (1.0 / 9007199254740992.0);
}

typedef double (*Objective)(const void *ctx, const double *x);
typedef struct { double f; int i; } Rank;
static int rank_cmp(const void *a, const void *b) {
  const Rank *p = a, *q = b;
  if (p->f != q->f) return p->f < q->f ? -1 : 1;
  return p->i - q->i;
}

/* Infeasible points score 1e4 + violation, so any feasible point wins. */
static double feasible_first(double f, double violation) {
  if (!isfinite(f) || !isfinite(violation)) return 1e9;
  return violation > 0 ? 1e4 + violation : f;
}

static int evolve(Objective fn, const void *ctx, int d, const double *lo, const double *hi, int pop, int iters,
                  uint64_t seed, int nx0, const double *x0, double *best, double *fbest) {
  if (d < 1 || d > DMAX || pop < 8 || pop > POPMAX || nx0 < 0 || nx0 > pop ||
      iters < 0 || (nx0 && !x0) || !lo || !hi || !best || !fbest) return 1;
  double *X = malloc((size_t)2 * pop * d * sizeof(double)), *F = malloc((size_t)(2 * pop) * sizeof(double));
  Rank *rank = malloc((size_t)pop * sizeof(Rank));
  if (!X || !F || !rank) { free(X); free(F); free(rank); return 1; }
  double *V = X + pop * d, *FV = F + pop;
  Rng rng = {seed};
  for (int p = 0; p < pop; p++) {
    for (int j = 0; j < d; j++) X[p * d + j] = p < nx0 ? x0[p * d + j] : lo[j] + (hi[j] - lo[j]) * uni(&rng);
    F[p] = fn(ctx, X + p * d);
  }
  int top = pop / 8 > 2 ? pop / 8 : 2;
  for (int it = 0; it < iters; it++) {
    for (int p = 0; p < pop; p++) { rank[p].f = F[p]; rank[p].i = p; }
    qsort(rank, (size_t)pop, sizeof(Rank), rank_cmp);
    for (int p = 0; p < pop; p++) {
      const double *x = X + p * d, *b = X + rank[(int)(uni(&rng) * top)].i * d;
      const double *a1 = X + (int)(uni(&rng) * pop) * d, *a2 = X + (int)(uni(&rng) * pop) * d;
      double f = 0.3 + 0.65 * uni(&rng), cr = 0.3 + 0.7 * uni(&rng);
      for (int j = 0; j < d; j++) {
        double v = uni(&rng) < cr ? x[j] + f * (b[j] - x[j]) + f * (a1[j] - a2[j]) : x[j];
        if (v < lo[j]) v = 0.5 * (x[j] + lo[j]);
        if (v > hi[j]) v = 0.5 * (x[j] + hi[j]);
        V[p * d + j] = v;
      }
      FV[p] = fn(ctx, V + p * d);
    }
    for (int p = 0; p < pop; p++)
      if (FV[p] < F[p]) { F[p] = FV[p]; memcpy(X + p * d, V + p * d, (size_t)d * sizeof(double)); }
  }
  int w = 0;
  for (int p = 1; p < pop; p++)
    if (F[p] < F[w]) w = p;
  memcpy(best, X + w * d, (size_t)d * sizeof(double));
  *fbest = F[w];
  free(X); free(F); free(rank);
  return 0;
}

typedef struct {
  const double *cfg;
  int blocks, kind, K, stairs, account, goal;
  double target;
} NitrogenGoal;

/* goal 0: largest turnover with efficiency >= target
 * goal 1: largest efficiency with turnover >= target */
static double nitrogen_objective(const void *ctx, const double *x) {
  const NitrogenGoal *c = ctx;
  double r[R_LEN];
  if (dc_nitrogen(c->cfg, c->blocks, c->kind, c->K, c->stairs, c->account, 1e-3, 1e-7, x, r, 0, 0, 0, 0, 0)) return 1e9;
  if (r[R_TOF] < 1e-9) return 2e4;
  if (c->goal == 0) return feasible_first(-log(r[R_TOF]), pos(c->target - r[R_ETA]));
  return feasible_first(-r[R_ETA], r[R_ETA] <= 0 ? 9.0 : pos(log(c->target / r[R_TOF])));
}

int dc_nitrogen_search(const double *cfg, int blocks, int kind, int K, int stairs, int account, int goal, double target,
                       int d, const double *lo, const double *hi, int pop, int iters, uint64_t seed, int nx0,
                       const double *x0, double *best, double *fbest) {
  if (!cfg || (blocks != 1 && blocks != 2) || kind < 0 || kind > 3 || K < 1 || K > KMAX ||
      d != (blocks == 1 ? 1 : 3) + (kind ? 3 : (K == 1 ? 1 : 2 * K + 1))) return 1;
  NitrogenGoal c = {cfg, blocks, kind, K, stairs, account, goal, target};
  return evolve(nitrogen_objective, &c, d, lo, hi, pop, iters, seed, nx0, x0, best, fbest);
}

/* Best static point on an nG x nU grid, used to seed the static search. */
int dc_nitrogen_grid(const double *cfg, int goal, double target, double Glo, double Ghi, int nG, double Ulo, double Uhi,
                     int nU, double *best, double *fbest) {
  NitrogenGoal c = {cfg, 1, 0, 1, 0, 0, goal, target};
  if (!cfg || !best || !fbest) return 1;
  *fbest = 1e300;
  if (nG < 2 || nU < 2) return 1;
  for (int a = 0; a < nG; a++)
    for (int b = 0; b < nU; b++) {
      double x[2] = {Glo + (Ghi - Glo) * a / (nG - 1), Ulo + (Uhi - Ulo) * b / (nU - 1)};
      double f = nitrogen_objective(&c, x);
      if (f < *fbest) { *fbest = f; best[0] = x[0]; best[1] = x[1]; }
    }
  return 0;
}

typedef struct { const double *cp; double khop, J0; int knob, K; } CycleGoal;

static double cycle_objective(const void *ctx, const double *x) {
  const CycleGoal *c = ctx;
  double out[3];
  if (dc_cycle(c->cp, c->khop, c->knob, c->K, x, out, 0)) return 1e9;
  if (!(out[0] > 1e-200) || out[1] >= 1e9) return 2e4;
  return feasible_first(out[1], pos(log(c->J0 / out[0])));
}

/* Smallest dissipation per turnover at turnover rate >= J0. */
int dc_cycle_search(const double *cp, double khop, double J0, int knob, int K, int d, const double *lo, const double *hi,
                    int pop, int iters, uint64_t seed, int nx0, const double *x0, double *best, double *fbest) {
  if (!cp || knob < 0 || knob > 3 || K < 1 || K > 8 ||
      d != (knob == 0 ? 2 : (knob == 3 ? 4 : 2 * K + 2))) return 1;
  CycleGoal c = {cp, khop, J0, knob, K};
  return evolve(cycle_objective, &c, d, lo, hi, pop, iters, seed, nx0, x0, best, fbest);
}
