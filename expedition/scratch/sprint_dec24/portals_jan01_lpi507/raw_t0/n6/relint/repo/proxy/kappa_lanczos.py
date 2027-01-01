"""Condition number of the Hessian of the nudged phase at the training sequence length, on saved parameter snapshots,
by Lanczos without restarts and with full reorthogonalisation (Hessian-vector products in double precision). Used for
Figure 3d, where the dense Hessian (18 vertices x 64 tokens x 128 = 147k dimensions per sequence) is out of reach.

For every snapshot, on one validation sequence of --n_tok tokens at the free state:
    F_u   Hessian of E + beta C, uniform precisions
    E_e   Hessian of the energy with equilibrated precisions, in the scaled coordinates of the relaxation
    python kappa_lanczos.py SNAPSHOTS.pkl --out OUT.jsonl --quant F_u [E_e]
SNAPSHOTS.pkl is a list of {"step", "params"}; one JSON record per snapshot is appended to OUT.jsonl.
"""
import os, json, time, argparse, pickle
import numpy as np, jax, jax.numpy as jnp
from scipy.linalg import eigh_tridiagonal
import common as P

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("snaps")
ap.add_argument("--out", required=True)
ap.add_argument("--quant", nargs="+", required=True, choices=["F_u", "E_e"])
ap.add_argument("--n_tok", type=int, default=64)
ap.add_argument("--beta", type=float, default=0.05)
ap.add_argument("--m_max", type=int, default=6000, help="max Lanczos steps (memory m_max x n x 8 B)")
ap.add_argument("--check", type=int, default=250, help="test convergence every CHECK steps")
ap.add_argument("--ritz_tol", type=float, default=1e-3, help="stop when the residual bound < ritz_tol * |Ritz value| for both extremes")
args = ap.parse_args()

_, _, valid = P.build()
xs = jnp.asarray(valid[0][0])[:1, :args.n_tok]
ys = jnp.asarray(valid[0][1])[:1, :args.n_tok]


def extremes(hvp, n, tag):
    """(lambda_max, lambda_min, steps, seconds, converged) of the symmetric operator hvp on R^n. Every --check steps
    the Ritz values of the tridiagonal matrix are computed, and the run stops when the residual bounds of both extreme
    Ritz pairs are below --ritz_tol times the Ritz value, or at --m_max (then converged = False, lambda_min is an
    upper bound and kappa a lower bound). A restarted method with a small Krylov space does not resolve the bottom of
    a spectrum with kappa ~ 1e4-1e7; a space of a few thousand vectors does."""
    t0 = time.time()
    m_max = args.m_max
    V = jnp.zeros((m_max, n), jnp.float64)
    v = jax.random.normal(jax.random.PRNGKey(0), (n,), jnp.float64); v = v / jnp.linalg.norm(v)
    alphas, betas = [], []
    beta, v_prev = 0.0, jnp.zeros_like(v)

    @jax.jit
    def step(V, v, v_prev, beta, j):
        w = hvp(v) - beta * v_prev
        alpha = jnp.vdot(v, w); w = w - alpha * v
        mask = (jnp.arange(m_max) < j)[:, None]
        for _ in range(2):                                   # full reorthogonalisation, two passes
            w = w - (V * mask).T @ (V @ w)
        beta_new = jnp.linalg.norm(w)
        return alpha, beta_new, w / beta_new
    converged, m = False, 0
    for j in range(m_max):
        V = V.at[j].set(v)
        alpha, beta_new, v_new = step(V, v, v_prev, beta, j)
        alphas.append(float(alpha)); betas.append(float(beta_new)); m = j + 1
        v_prev, v, beta = v, v_new, float(beta_new)
        if beta < 1e-12:
            converged = True; break
        if m % args.check == 0 or m == m_max:
            d, e = np.array(alphas), np.array(betas[:-1])
            w_, S_ = eigh_tridiagonal(d, e, select="i", select_range=(0, 0)); r_min = beta * abs(S_[-1, 0]); lmin = w_[0]
            w_, S_ = eigh_tridiagonal(d, e, select="i", select_range=(m - 1, m - 1)); r_max = beta * abs(S_[-1, 0]); lmax = w_[0]
            print(f"      m {m:5d}: lmax {lmax:.4f} (res {r_max:.1e})  lmin {lmin:.3e} (res {r_min:.1e})  [{time.time()-t0:.0f} s]", flush=True)
            if r_min < args.ritz_tol * abs(lmin) and r_max < args.ritz_tol * lmax:
                converged = True; break
    d, e = np.array(alphas), np.array(betas[:-1]) if m > 1 else np.array([])
    ev = eigh_tridiagonal(d, e, eigvals_only=True) if m > 1 else d
    lmax, lmin = float(ev[-1]), float(ev[0])
    print(f"    {tag}: lmax {lmax:.4f}  lmin {lmin:.3e}  kappa {lmax/lmin:.1f}  m {m} converged {converged}  [{time.time()-t0:.0f} s]", flush=True)
    return lmax, lmin, m, time.time() - t0, converged


def unflatter(shapes):
    def unflat(v):
        out, i = [], 0
        for s in shapes:
            k = int(np.prod(s)); out.append(v[i:i + k].reshape(s)); i += k
        return tuple(out)
    return unflat


os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
out = open(args.out, "a")
for snap in pickle.load(open(args.snaps, "rb")):
    th, ps = snap["params"]["theta"], snap["params"]["psi"]
    z_free, x_inj = P.free_phase(th, xs)
    unflat = unflatter([a.shape for a in z_free]); v0 = P.flat(z_free); n = v0.shape[0]
    print(f"step {snap['step']}  n={n}", flush=True)
    rec = dict(n_tok=args.n_tok, beta=args.beta, step=snap["step"], n=int(n))
    for q in args.quant:
        if q == "E_e":
            prec_e, scale_e = P.equilibrate(th, z_free, x_inj)
            Q = P.quad_form(th, z_free, x_inj, prec_e, scale_e)
            g = jax.grad(lambda v: Q(unflat(v)))
            u0 = jnp.zeros_like(v0)
            hvp = jax.jit(lambda v: jax.jvp(g, (u0,), (v,))[1])
        else:
            g = jax.grad(lambda v: P.energy(th, unflat(v), x_inj) + args.beta * P.cost(ps, unflat(v), ys))
            hvp = jax.jit(lambda v: jax.jvp(g, (v0,), (v,))[1])
        lmax, lmin, mv, sec, conv = extremes(hvp, int(n), q)
        rec.update({f"lmax_{q}": lmax, f"lmin_{q}": lmin, f"kappa_{q}": lmax / lmin, f"m_{q}": mv, f"sec_{q}": sec,
                    f"converged_{q}": conv})
    out.write(json.dumps(rec) + "\n"); out.flush()
print("LANCZOS_DONE", flush=True)
