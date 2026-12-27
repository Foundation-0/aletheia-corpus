/* gfm_kernel.c -- one plant, three controllers.
 *
 * PLANT 0 (DAE): algebraic network v = Znet(stage) i, per-inverter current state.
 * PLANT 1 (EMT): every line R-L current, every bus capacitor voltage and every
 *                load R-L current is a state (synchronous dq frame at w0).
 * CTRL  0 droop/VSM  1 dVOC   (both: dynamic R-L virtual admittance state ir,
 *                              ideal circular limiter i = sat(ir))
 * CTRL  2 SPRO (new): current state constrained to the ball by the normal cone,
 *                slow-phasor rotation, multiplier-gated set-point torque.
 * No controller reads any quantity of another inverter: every line that computes
 * an inverter derivative uses index k only.
 */
#include <complex.h>
#include <math.h>
#include <string.h>
#define NM 16
#define NB 48
#define NL 80
typedef double complex C;

typedef struct {
  int n, ctrl;
  double w0, Imax[NM], S[NM];
  double Rv, Xv;            /* baselines: virtual impedance, pu on own rating   */
  double mp, mq, wc;        /* droop: slopes (pu) and power filter (rad/s)      */
  double P[NM], Q[NM], V[NM];
  double eta, alpha, phi;   /* oscillators: eta = mp*w0                         */
  C cset[NM]; double rset[NM];
  double R, kc, wf;         /* SPRO: virtual resistance, branch rate, v filter  */
  double gam, n0;           /* SPRO: retraction gain and dead-zone (pu volts)   */
  double dw[NM];            /* local clock error (rad/s)                        */
  double cpl;               /* EMT: constant-power share of each load           */
} Par;

typedef struct {
  int nb, nl, gb[NM], a[NL], b[NL];
  double R[NL], X[NL], tap[NL], Cb[NB], Rl[NB], Xl[NB];
  C Scpl[NB];
} Net;

typedef struct { C v[NB], l[NL], il[NB], i[NM], E[NM], vf[NM]; double th[NM], pf[NM], qf[NM]; } St;

static inline double norm2(C z) { return creal(z)*creal(z) + cimag(z)*cimag(z); }
static C sat(C z, double L) { double a = norm2(z); return a > L*L ? z * (L / sqrt(a)) : z; }
static C inject(const Par *p, const St *s, int k) { return p->ctrl == 2 ? s->i[k] : sat(s->i[k], p->Imax[k]); }

/* controller k: only s->*[k] and its own terminal voltage v */
static void inverter(const Par *p, int k, C v, const St *s, St *d, double *w, double *nk) {
  const double S = p->S[k], Im = p->Imax[k];
  d->vf[k] = 0; d->E[k] = 0; d->th[k] = d->pf[k] = d->qf[k] = 0; *nk = 0;
  if (p->ctrl == 0) {
    C i = sat(s->i[k], Im), e = (p->V[k] + p->mq * (p->Q[k] - s->qf[k]) / S) * cexp(I * s->th[k]);
    C sp = v * conj(i);
    d->i[k] = (p->w0 * S / p->Xv) * (e - v - (p->Rv + I * p->Xv) / S * s->i[k]);
    *w = p->mp * p->w0 * (p->P[k] - s->pf[k]) / S + p->dw[k];
    d->th[k] = *w; d->pf[k] = p->wc * (creal(sp) - s->pf[k]); d->qf[k] = p->wc * (cimag(sp) - s->qf[k]);
    return;
  }
  const C E = s->E[k], rot = cexp(I * p->phi);
  const double a2 = creal(E * conj(E)), r2 = p->rset[k] * p->rset[k];
  C c = p->cset[k], i;
  if (p->ctrl == 1) {
    i = sat(s->i[k], Im);
    d->i[k] = (p->w0 * S / p->Xv) * (E - v - (p->Rv + I * p->Xv) / S * s->i[k]);
  } else {
    i = s->i[k];
    const double R = p->R / S, tau = R / p->kc;
    C vf = p->wf > 0 ? s->vf[k] : v;
    C W = conj(rot) * (E - vf) - (v - vf) - R * i, nn = 0;
    if (norm2(i) >= Im * Im * (1 - 2e-12)) {            /* normal cone of the ball */
      double q = creal(conj(i) * W);
      if (q > 0) { nn = i * (q / (Im * Im)); *nk = q / Im; }
    }
    d->i[k] = (W - nn) / tau;
    d->vf[k] = p->wf * (v - vf);
    double ex = *nk - p->n0; if (ex < 0) ex = 0;
    c = creal(c) + I * cimag(c) / (1 + p->gam * ex);
  }
  d->E[k] = p->eta / S * (c * E - rot * i + p->alpha * S * (1 - a2 / r2) * E) + I * p->dw[k] * E;
  *w = cimag(d->E[k] / E);
}

static void rhs(const Par *p, const Net *N, const C *Z, const int *on, int fb, double gf, C *vfb,
                const St *s, St *d, double *w, double *nk, C *vt) {
  const int n = p->n;
  C inj[NM]; for (int k = 0; k < n; k++) inj[k] = inject(p, s, k);
  if (!N) {
    for (int a = 0; a < n; a++) { C q = 0; for (int b = 0; b < n; b++) q += Z[a * n + b] * inj[b]; vt[a] = q; }
  } else {
    C cur[NB]; const double w0 = p->w0; const int nb = N->nb;
    C v[NB]; for (int k = 0; k < nb; k++) { v[k] = s->v[k]; cur[k] = -s->il[k]; }
    for (int k = 0; k < n; k++) cur[N->gb[k]] += inj[k];
    for (int e = 0; e < N->nl; e++) if (on[e]) { cur[N->a[e]] -= s->l[e] / N->tap[e]; cur[N->b[e]] += s->l[e]; }
    if (p->cpl > 0) for (int k = 0; k < nb; k++) if (k != fb && norm2(N->Scpl[k]) > 0) {
      double m = cabs(v[k]); cur[k] -= m > 0.7 ? conj(N->Scpl[k] / v[k]) : conj(N->Scpl[k]) * v[k] / 0.49; }
    if (fb >= 0) {  /* Capacitor omitted on a clamped bus. CPL continuation below 0.7 pu. */
      v[fb] = cur[fb] / (gf + conj(N->Scpl[fb])/0.49);
      if (isinf(gf)) v[fb] = 0;
      if (norm2(N->Scpl[fb]) > 0 && norm2(v[fb]) > 0.49) v[fb] = NAN;
      *vfb = v[fb];
    }
    for (int k = 0; k < nb; k++) {
      d->v[k] = k == fb ? 0 : w0 / N->Cb[k] * (cur[k] - I * N->Cb[k] * v[k]);
      d->il[k] = N->Xl[k] > 0 ? w0 / N->Xl[k] * (v[k] - (N->Rl[k] + I * N->Xl[k]) * s->il[k]) : 0;
    }
    for (int e = 0; e < N->nl; e++)
      d->l[e] = on[e] ? w0 / N->X[e] * (v[N->a[e]] / N->tap[e] - v[N->b[e]] - (N->R[e] + I * N->X[e]) * s->l[e]) : 0;
    for (int k = 0; k < n; k++) vt[k] = v[N->gb[k]];
  }
  for (int k = 0; k < n; k++) inverter(p, k, vt[k], s, d, w + k, nk + k);
}

static void axpy(const Par *p, const Net *N, St *o, const St *s, const St *d, double h, const double *active) {
  if (N) { for (int k = 0; k < N->nb; k++) { o->v[k] = s->v[k] + h * d->v[k]; o->il[k] = s->il[k] + h * d->il[k]; }
           for (int e = 0; e < N->nl; e++) o->l[e] = s->l[e] + h * d->l[e]; }
  for (int k = 0; k < p->n; k++) {
    o->i[k] = s->i[k] + h * d->i[k]; o->E[k] = s->E[k] + h * d->E[k]; o->vf[k] = s->vf[k] + h * d->vf[k];
    o->th[k] = s->th[k] + h * d->th[k]; o->pf[k] = s->pf[k] + h * d->pf[k]; o->qf[k] = s->qf[k] + h * d->qf[k];
    if (p->ctrl == 2) {
      /* A tangential RK stage can be inside by O(h^2). Stay on the
         active circle during such predictors. An inward derivative at
         the start of a step releases it. Project only the combined step. */
      C z = o->i[k];
      o->i[k] = active && active[k] > 0 && norm2(z)>0 ?
        z * (p->Imax[k]/sqrt(norm2(z))) : sat(z,p->Imax[k]);
    }
  }
}

/* Sum the tableau before applying the nonlinear projection. */
static void combine(St *a, const St *b, const St *c, const St *d, const Net *N, int n) {
#define SUM(f) a->f[k] = c ? (a->f[k] + 2*(b->f[k] + c->f[k]) + d->f[k])/6 : (a->f[k] + b->f[k])/2
  if (N) {
    for (int k=0;k<N->nb;k++) { SUM(v); SUM(il); }
    for (int k=0;k<N->nl;k++) { SUM(l); }
  }
  for (int k=0;k<n;k++) { SUM(i); SUM(E); SUM(vf); SUM(th); SUM(pf); SUM(qf); }
#undef SUM
}

/* Row: t, then per inverter |i|/Imax, |v|, omega, arg E, |E|, n_k, arg i.  Returns rows, or -1 on divergence.
 * peak[k] = max over every integration step of the injected |i_k|/Imax_k.                              */
int simulate(const Par *p, const Net *N, int nst, const double *tend, const C *Zs, const int *on,
             const int *fbus, const double *gf, double h, St *s, int nout, double *out, int every, double *peak) {
  const int n = p->n; double t = 0; long step = 0; int oi = 0;
  St k1, k2, k3, k4, y; double w[NM], w2[NM], nk[NM], n2[NM]; C vt[NM], v2[NM], vfb = 0;
  memset(&k1, 0, sizeof k1); memset(&k2, 0, sizeof k2); memset(&k3, 0, sizeof k3); memset(&k4, 0, sizeof k4);
  for (int k = 0; k < n; k++) peak[k] = 0;
  for (int g = 0; g < nst; g++) {
    const C *Z = Zs ? Zs + g * n * n : 0; const int *o = on ? on + g * N->nl : 0; const int fb = N ? fbus[g] : -1;
    const long ns = lround((tend[g] - t) / h);
    if (N) for (int e = 0; e < N->nl; e++) if (!o[e]) s->l[e] = 0;
    if (ns <= 0 || fabs(t + ns*h - tend[g]) > 1e-10) return -2;
    for (long q = 0; q < ns + (g==nst-1); q++, step++) {
      rhs(p, N, Z, o, fb, N ? gf[g] : 0, &vfb, s, &k1, w, nk, vt);
      for (int k = 0; k < n; k++) {
        double a = norm2(inject(p,s,k)) / (p->Imax[k]*p->Imax[k]);
        if (!(a < 1e10 && norm2(s->i[k]) < 1e10 && norm2(vt[k]) < 1e8 && isfinite(w[k]))) return -1;
        if (a > peak[k]) peak[k] = a;
      }
      if (N) for (int k=0;k<N->nb;k++) if (!(norm2(s->v[k]) < 1e8)) return -1;
      if (step % every == 0 || q == 0 || q == ns) {
        if (oi >= nout) return -2;
        double *O = out + oi * (7 * n + 1); O[0] = t + q * h;
        for (int k = 0; k < n; k++) { C e = p->ctrl == 0 ? cexp(I * s->th[k]) * p->V[k] : s->E[k];
          O[1 + 7 * k] = cabs(inject(p, s, k)) / p->Imax[k]; O[2 + 7 * k] = cabs(vt[k]); O[3 + 7 * k] = w[k];
          O[4 + 7 * k] = carg(e); O[5 + 7 * k] = cabs(e); O[6 + 7 * k] = nk[k]; O[7 + 7 * k] = carg(inject(p, s, k)); }
        oi++;
      }
      if (q == ns) break;
      if (N) {
        axpy(p, N, &y, s, &k1, h / 2, nk); rhs(p, N, Z, o, fb, gf[g], &vfb, &y, &k2, w2, n2, v2);
        axpy(p, N, &y, s, &k2, h / 2, nk); rhs(p, N, Z, o, fb, gf[g], &vfb, &y, &k3, w2, n2, v2);
        axpy(p, N, &y, s, &k3, h, nk);     rhs(p, N, Z, o, fb, gf[g], &vfb, &y, &k4, w2, n2, v2);
        combine(&k1,&k2,&k3,&k4,N,n);
        axpy(p,N,s,s,&k1,h,nk);
        if (fb >= 0) s->v[fb] = vfb;
      } else {
        axpy(p, N, &y, s, &k1, h, nk); rhs(p, N, Z, o, fb, 0, &vfb, &y, &k2, w2, n2, v2);
        combine(&k1,&k2,NULL,NULL,NULL,n);
        axpy(p,NULL,s,s,&k1,h,nk);
      }
    }
    t = tend[g];
  }
  for (int k=0;k<n;k++) peak[k] = sqrt(peak[k]);
  return oi;
}
