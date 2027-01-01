/* PC-EP, equilibrated precisions, heavy ball, TanPC and ΔPC in plain JavaScript, ported from the relaxation of the
 * reference transformer (proxy/common.py: relax, equilibrate, heavy_ball, relax_live, live_readout).
 * onto a chain x_i <- G_i(x_{i-1}) = skip * x_{i-1} + W_i phi(x_{i-1}) + b_i, i = 1..L, with cost C = 1/2 |x_L - y|^2.
 * Runs unchanged in the browser (window.PC) and in node (require). No DOM here. */
(function (root, make) {
  if (typeof module === 'object' && module.exports) module.exports = make(); else root.PC = make();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  /* ---------- the task: see a digit, draw the next one (3 x 5 pixels) ---------- */
  const FONT = ['111101101101111', '010110010010111', '111001111100111', '111001111001111', '101101111001001',
    '111100111001111', '111100111101111', '111001001010010', '111101111101111', '111101111001111'];
  const N = 15, AMP = 0.9;
  const digit = (k) => Float64Array.from(FONT[k % 10], (c) => (c === '1' ? AMP : -AMP));

  function rng(seed) {                                    // mulberry32 + Box-Muller
    let a = seed >>> 0;
    const u = () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
    return { u, n: () => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u()) };
  }

  /* ---------- network ---------- */
  function orthogonal(r) {                                // Gram-Schmidt on a Gaussian matrix
    const Q = [];
    for (let i = 0; i < N; i++) {
      const v = Float64Array.from({ length: N }, () => r.n());
      for (const q of Q) { let s = 0; for (let k = 0; k < N; k++) s += q[k] * v[k]; for (let k = 0; k < N; k++) v[k] -= s * q[k]; }
      let m = 0; for (const a of v) m += a * a; m = Math.sqrt(m); for (let k = 0; k < N; k++) v[k] /= m; Q.push(v);
    }
    const W = new Float64Array(N * N); Q.forEach((q, i) => W.set(q, i * N)); return W;
  }
  function makeNet({ L, seed = 0, gain = 1.3, skip = 0, ortho = true }) {
    const r = rng(seed + 1000 * L), W = [null], b = [null];
    for (let i = 1; i <= L; i++) {
      const w = ortho ? orthogonal(r) : Float64Array.from({ length: N * N }, () => r.n() / Math.sqrt(N));
      for (let k = 0; k < w.length; k++) w[k] *= gain;
      W.push(w); b.push(new Float64Array(N));
    }
    return { L, N, skip, W, b };
  }
  const phi = Math.tanh, dphi = (v) => { const t = Math.tanh(v); return 1 - t * t; };

  function predict(net, i, a, out) {                      // out = G_i(a)
    const W = net.W[i], b = net.b[i], h = new Float64Array(N);
    for (let c = 0; c < N; c++) h[c] = phi(a[c]);
    for (let r = 0; r < N; r++) { let s = net.skip * a[r] + b[r]; for (let c = 0; c < N; c++) s += W[r * N + c] * h[c]; out[r] = s; }
    return out;
  }
  function jvp(net, i, a, d, out) {                       // out = J_i(a) d
    const W = net.W[i], h = new Float64Array(N);
    for (let c = 0; c < N; c++) h[c] = dphi(a[c]) * d[c];
    for (let r = 0; r < N; r++) { let s = net.skip * d[r]; for (let c = 0; c < N; c++) s += W[r * N + c] * h[c]; out[r] = s; }
    return out;
  }
  function vjp(net, i, a, e, out) {                       // out = J_i(a)^T e
    const W = net.W[i], h = new Float64Array(N);
    for (let r = 0; r < N; r++) { const er = e[r]; for (let c = 0; c < N; c++) h[c] += W[r * N + c] * er; }
    for (let c = 0; c < N; c++) out[c] = net.skip * e[c] + dphi(a[c]) * h[c];
    return out;
  }
  const layers = (L, T = Float64Array) => Array.from({ length: L + 1 }, () => new T(N));
  function forward(net, x0, T = Float64Array) {           // the free phase: every error is zero
    const x = layers(net.L, T); x[0].set(x0);
    for (let i = 1; i <= net.L; i++) predict(net, i, x[i - 1], x[i]);
    return x;
  }
  function backprop(net, x, y) {                          // delta_i = dC/dx_i, the reference
    const d = layers(net.L), L = net.L;
    for (let k = 0; k < N; k++) d[L][k] = x[L][k] - y[k];
    for (let i = L; i > 1; i--) vjp(net, i, x[i - 1], d[i], d[i - 1]);
    return d;
  }

  /* ---------- Fix 1: equilibrated precisions ---------- */
  const norm = (v) => { let s = 0; for (const a of v) s += a * a; return Math.sqrt(s); };
  function edgeGain(net, i, a, iters = 30) {              // spectral norm of J_i by power iteration
    let w = new Float64Array(N).fill(1).map((v, k) => v + 0.3 * Math.sin(3 * k + i)), t = new Float64Array(N);
    for (let n = 0; n < iters; n++) { jvp(net, i, a, w, t); vjp(net, i, a, t, w); const m = norm(w) || 1; for (let k = 0; k < N; k++) w[k] /= m; }
    return norm(jvp(net, i, a, w, t));
  }
  function precisions(net, x) {                           // sigma_i = sigma_{i-1} max(|J_i|, 1), sigma_L = 1, Pi = 1 / sigma^2
    const L = net.L, s = new Float64Array(L + 1).fill(1), g = new Float64Array(L + 1).fill(1);
    for (let i = 2; i <= L; i++) { g[i] = edgeGain(net, i, x[i - 1]); s[i] = s[i - 1] * Math.max(g[i], 1); }
    const ref = s[L]; for (let i = 0; i <= L; i++) s[i] /= ref;
    return { sigma: s, gain: g };
  }

  /* ---------- Fix 2: heavy ball on a spectral band ---------- */
  function heavyBall(lmin, lmax) {
    const a = Math.sqrt(lmax), b = Math.sqrt(lmin);
    return { alpha: 4 / (a + b) ** 2, mu: ((a - b) / (a + b)) ** 2 };
  }

  /* gradient of F with respect to the states, given errors e, at base state a: Pi e - J^T Pi e + beta dC/dx */
  function forces(net, base, e, pi, gC, beta, out) {
    const L = net.L, pe = new Float64Array(N), back = new Float64Array(N);
    for (let i = 1; i <= L; i++) {
      for (let k = 0; k < N; k++) out[i][k] = pi[i] * e[i][k];
      if (i < L) { for (let k = 0; k < N; k++) pe[k] = pi[i + 1] * e[i + 1][k]; vjp(net, i + 1, base[i], pe, back); for (let k = 0; k < N; k++) out[i][k] -= back[k]; }
      else for (let k = 0; k < N; k++) out[i][k] += beta * gC[k];
    }
    return out;
  }
  function lambdaMax(net, x, pi, s, iters = 80) {         // of S H S, H = D^T Pi D, D = I - J
    const L = net.L; let u = layers(L).map((v, i) => v.map((_, k) => Math.sin(1 + i * 1.7 + k * 2.3)));
    const d = layers(L), e = layers(L), f = layers(L), z = new Float64Array(N); let lam = 1;
    for (let n = 0; n < iters; n++) {
      let m = 0; for (let i = 1; i <= L; i++) for (const a of u[i]) m += a * a; m = Math.sqrt(m);
      for (let i = 1; i <= L; i++) for (let k = 0; k < N; k++) d[i][k] = s[i] * u[i][k] / m;
      for (let i = 1; i <= L; i++) { if (i > 1) jvp(net, i, x[i - 1], d[i - 1], e[i]); else e[i].fill(0); for (let k = 0; k < N; k++) e[i][k] = d[i][k] - e[i][k]; }
      forces(net, x, e, pi, z, 0, f);
      lam = 0; for (let i = 1; i <= L; i++) for (let k = 0; k < N; k++) { u[i][k] = s[i] * f[i][k]; lam += u[i][k] ** 2; }
      lam = Math.sqrt(lam);
    }
    return lam;
  }

  /* ---------- the relaxation: one object, one step() ---------- */
  /* form: 'pc'   errors from the activities themselves, eps = x - G(x), x = x* + dx rounded as one number
   *       'tan'  eps = dx - J(x*) dx     (TanPC: Jacobian and cost gradient frozen at the free state)
   *       'live' eps = dx - J(x) dx      (DeltaPC: both read at the live state)                          */
  class Relax {
    constructor(net, x0, y, o = {}) {
      Object.assign(this, { form: 'pc', prec: false, mom: false, beta: 0.05, f32: false, lmin: null, lmaxSafety: 1.05 }, o);
      const T = this.T = this.f32 ? Float32Array : Float64Array, L = net.L;
      this.net = net; this.y = T.from(y); this.t = 0;
      this.free = forward(net, x0, T); this.x = this.free.map((v) => T.from(v));
      this.u = layers(L, T); this.up = layers(L, T); this.d = layers(L, T); this.e = layers(L, T); this.f = layers(L, T);
      this.pred = layers(L, T); this.pred.forEach((p, i) => p.set(this.free[i]));
      const P = precisions(net, this.free); this.gain = P.gain; this.sigmaEq = P.sigma;
      this.s = this.prec ? P.sigma : new Float64Array(L + 1).fill(1);
      this.pi = this.s.map((v) => 1 / (v * v));
      this.lmax = o.lmax ?? this.lmaxSafety * lambdaMax(net, this.free, this.pi, this.s);   // o.lmax: a fixed band top, as in training
      const hb = this.mom ? heavyBall(this.lmin ?? 1 / L ** 2, this.lmax) : { alpha: 1 / this.lmax, mu: 0 };
      this.alpha = o.alpha ?? hb.alpha; this.mu = o.mu ?? hb.mu;
      this.gC0 = T.from(this.free[L], (v, k) => v - this.y[k]); this.gC = T.from(this.gC0);
      this.delta = backprop(net, forward(net, x0), Float64Array.from(y));
    }
    errors() {                                            // fills e (and pred) at the current state
      const { net, form, e, d, x, free, pred } = this, L = net.L, base = form === 'tan' ? free : x;
      for (let i = 1; i <= L; i++) {
        if (form === 'pc') { predict(net, i, x[i - 1], pred[i]); for (let k = 0; k < N; k++) e[i][k] = x[i][k] - pred[i][k]; }
        else { if (i > 1) jvp(net, i, base[i - 1], d[i - 1], pred[i]); else pred[i].fill(0); for (let k = 0; k < N; k++) e[i][k] = d[i][k] - pred[i][k]; }
      }
      return base;
    }
    step() {
      const { net, u, up, d, x, free, s, form, alpha, mu, beta } = this, L = net.L;
      const base = this.errors();
      for (let k = 0; k < N; k++) this.gC[k] = base[L][k] - this.y[k];
      forces(net, base, this.e, this.pi, this.gC, beta, this.f);
      for (let i = 1; i <= L; i++) for (let k = 0; k < N; k++) {
        const old = u[i][k], un = old + mu * (old - up[i][k]) - alpha * s[i] * this.f[i][k];
        up[i][k] = old; u[i][k] = un; d[i][k] = s[i] * u[i][k];
        if (form === 'live') x[i][k] += s[i] * (u[i][k] - old); else if (form === 'pc') x[i][k] = free[i][k] + d[i][k];
      }
      this.t++;
    }
    run(T) { for (let n = 0; n < T; n++) this.step(); this.errors(); return this; }
    layerEnergy() { return this.e.map((e, i) => (i ? 0.5 * this.pi[i] * e.reduce((s, v) => s + v * v, 0) : 0)); }
    energy() {                                            // the energy being descended: E + beta C (pc), or its quadratic model (tan, live)
      const E = this.layerEnergy().reduce((a, b) => a + b, 0), L = this.net.L; let c = 0;
      if (this.form === 'pc') for (let k = 0; k < N; k++) c += 0.5 * (this.x[L][k] - this.y[k]) ** 2;
      else for (let k = 0; k < N; k++) c += this.gC0[k] * this.d[L][k];
      return E + this.beta * c;
    }
    /* cosine between this method's weight update and backprop's, all weights and biases; perLayer: same, layer by layer */
    cosine(perLayer) {
      const L = this.net.L, base = this.form === 'tan' ? this.free : this.x, out = [0]; let ab = 0, aa = 0, bb = 0;
      for (let i = 1; i <= L; i++) {
        let pd = 0, pp = 0, dd = 0, hh = 1, hf = 1, ff = 1;
        for (let k = 0; k < N; k++) {
          const p = -this.pi[i] * this.e[i][k], q = this.delta[i][k], h = phi(base[i - 1][k]), g = phi(this.free[i - 1][k]);
          pd += p * q; pp += p * p; dd += q * q; hh += h * h; hf += h * g; ff += g * g;
        }
        ab += pd * hf; aa += pp * hh; bb += dd * ff; out.push(pp > 0 ? pd * hf / Math.sqrt(pp * hh * dd * ff) : 0);
      }
      return perLayer ? out : aa > 0 ? ab / Math.sqrt(aa * bb) : 0;
    }
    /* add this example's weight update (1/beta) dE/dtheta to an accumulator */
    addGrad(G) {
      const base = this.form === 'tan' ? this.free : this.x;
      for (let i = 1; i <= this.net.L; i++) for (let r = 0; r < N; r++) {
        const p = -this.pi[i] * this.e[i][r] / this.beta; G.b[i][r] += p;
        for (let c = 0; c < N; c++) G.W[i][r * N + c] += p * phi(base[i - 1][c]);
      }
    }
  }

  /* ---------- the exact bottom of the energy, by Gauss-Newton with a dense Cholesky (reference only) ---------- */
  function bottom(net, x0, y, { pi, beta, form = 'pc', iters = 25 }) {
    const L = net.L, n = L * N, free = forward(net, x0);
    let x = free.map((v) => v.slice());
    const F = (z) => { let E = 0; const p = new Float64Array(N); for (let i = 1; i <= L; i++) { predict(net, i, z[i - 1], p); for (let k = 0; k < N; k++) E += 0.5 * pi[i] * (z[i][k] - p[k]) ** 2; } for (let k = 0; k < N; k++) E += 0.5 * beta * (z[L][k] - y[k]) ** 2; return E; };
    if (form !== 'pc') {                                  // quadratic model: min = -(beta^2 / 2) sum delta^T Pi^-1 delta
      const dl = backprop(net, free, y); let s = 0; for (let i = 1; i <= L; i++) s += norm(dl[i]) ** 2 / pi[i]; return { F: -0.5 * beta * beta * s };
    }
    let cur = F(x);
    for (let it = 0; it < iters; it++) {
      const { A, g } = hessian(net, x, pi, beta, y); cholesky(A, n); const dx = cholSolve(A, n, g);
      let t = 1, ok = false;
      for (let h = 0; h < 25; h++, t /= 2) { const z = x.map((v, i) => (i ? v.map((a, k) => a - t * dx[(i - 1) * N + k]) : v)); const f = F(z); if (f < cur) { ok = cur - f > 1e-13 * Math.abs(cur); x = z; cur = f; break; } }
      if (!ok) break;
    }
    return { F: cur, x };
  }
  function hessian(net, x, pi, beta, y) {                 // Gauss-Newton: D^T Pi D + beta on the output, and the gradient
    const L = net.L, n = L * N, A = new Float64Array(n * n), g = new Float64Array(n), e = layers(L), p = new Float64Array(N);
    const J = [null, null]; for (let i = 2; i <= L; i++) { const m = new Float64Array(N * N); for (let c = 0; c < N; c++) for (let r = 0; r < N; r++) m[r * N + c] = net.W[i][r * N + c] * dphi(x[i - 1][c]) + (r === c ? net.skip : 0); J.push(m); }
    for (let i = 1; i <= L; i++) { predict(net, i, x[i - 1], p); for (let k = 0; k < N; k++) e[i][k] = x[i][k] - p[k]; }
    const f = forces(net, x, e, pi, y ? x[L].map((v, k) => v - y[k]) : p.fill(0), beta, layers(L));
    for (let i = 1; i <= L; i++) {
      const o = (i - 1) * N;
      for (let r = 0; r < N; r++) {
        g[o + r] = f[i][r]; A[(o + r) * n + o + r] += pi[i] + (i === L ? beta : 0);
        if (i < L) for (let c = 0; c < N; c++) {
          let s = 0; for (let k = 0; k < N; k++) s += J[i + 1][k * N + r] * J[i + 1][k * N + c]; A[(o + r) * n + o + c] += pi[i + 1] * s;
          const v = -pi[i + 1] * J[i + 1][c * N + r]; A[(o + r) * n + o + N + c] += v; A[(o + N + c) * n + o + r] += v;
        }
      }
    }
    return { A, g };
  }
  function cholesky(A, n) {                               // in place, lower; the matrix is block tridiagonal, so stay in the band
    const bw = 2 * N;
    for (let j = 0; j < n; j++) {
      const lo = Math.max(0, j - bw); let s = A[j * n + j]; for (let k = lo; k < j; k++) s -= A[j * n + k] ** 2; const q = Math.sqrt(Math.max(s, 1e-300)); A[j * n + j] = q;
      for (let i = j + 1; i < Math.min(n, j + bw); i++) { let t = A[i * n + j]; for (let k = Math.max(0, i - bw, lo); k < j; k++) t -= A[i * n + k] * A[j * n + k]; A[i * n + j] = t / q; }
    }
  }
  function cholSolve(A, n, b) {
    const x = Float64Array.from(b), bw = 2 * N;
    for (let i = 0; i < n; i++) { for (let k = Math.max(0, i - bw); k < i; k++) x[i] -= A[i * n + k] * x[k]; x[i] /= A[i * n + i]; }
    for (let i = n - 1; i >= 0; i--) { for (let k = i + 1; k < Math.min(n, i + bw); k++) x[i] -= A[k * n + i] * x[k]; x[i] /= A[i * n + i]; }
    return x;
  }
  function condition(net, x, s) {                         // kappa of S H S at the free state (cost curvature left out, as in the paper)
    const pi = s.map((v) => 1 / (v * v)), L = net.L, n = L * N, { A } = hessian(net, x, pi, 0, null);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) A[i * n + j] *= s[1 + ((i / N) | 0)] * s[1 + ((j / N) | 0)];
    cholesky(A, n); let v = Float64Array.from({ length: n }, (_, k) => Math.sin(1 + k)), m = 1;
    for (let it = 0; it < 80; it++) { v = cholSolve(A, n, v); m = norm(v); for (let k = 0; k < n; k++) v[k] /= m; }
    const lmax = lambdaMax(net, x, pi, s, 300); return { lmax, lmin: 1 / m, kappa: lmax * m };
  }

  /* ---------- learning ---------- */
  const zeros = (net) => ({ W: net.W.map((w) => w && new Float64Array(N * N)), b: net.b.map((w) => w && new Float64Array(N)) });
  class Trainer {                                         // Adam on the ten digits; opts null = backprop, else {form, prec, mom, steps, ...}
    constructor(net, opts, lr = 2e-3) { this.net = net; this.opts = opts; this.lr = lr; this.m = zeros(net); this.v = zeros(net); this.k = 0; }
    loss() { let s = 0; for (let q = 0; q < 10; q++) { const x = forward(this.net, digit(q))[this.net.L], y = digit(q + 1); for (let k = 0; k < N; k++) s += 0.5 * (x[k] - y[k]) ** 2; } return s / 10; }
    step() {
      const { net } = this, G = zeros(net);
      for (let q = 0; q < 10; q++) {
        if (this.opts) { const r = new Relax(net, digit(q), digit(q + 1), this.opts); r.run(this.opts.steps); r.addGrad(G); }
        else { const x = forward(net, digit(q)), d = backprop(net, x, digit(q + 1)); for (let i = 1; i <= net.L; i++) for (let r = 0; r < N; r++) { G.b[i][r] += d[i][r]; for (let c = 0; c < N; c++) G.W[i][r * N + c] += d[i][r] * phi(x[i - 1][c]); } }
      }
      let g2 = 0; for (const p of ['W', 'b']) for (let i = 1; i <= net.L; i++) for (const v of G[p][i]) g2 += (v / 10) ** 2;
      const clip = Math.min(1, 1 / Math.sqrt(g2 || 1)), k = ++this.k, c1 = 1 - 0.9 ** k, c2 = 1 - 0.999 ** k;
      for (const p of ['W', 'b']) for (let i = 1; i <= net.L; i++) for (let j = 0; j < G[p][i].length; j++) {
        const g = G[p][i][j] / 10 * clip, m = this.m[p][i], v = this.v[p][i];
        m[j] = 0.9 * m[j] + 0.1 * g; v[j] = 0.999 * v[j] + 0.001 * g * g; net[p][i][j] -= this.lr * (m[j] / c1) / (Math.sqrt(v[j] / c2) + 1e-8);
      }
    }
  }
  const cloneNet = (net) => ({ ...net, W: net.W.map((w) => w && w.slice()), b: net.b.map((w) => w && w.slice()) });

  return { N, AMP, digit, phi, dphi, makeNet, cloneNet, predict, jvp, vjp, forward, backprop, precisions, heavyBall, lambdaMax, condition, bottom, Relax, Trainer, norm };
});
