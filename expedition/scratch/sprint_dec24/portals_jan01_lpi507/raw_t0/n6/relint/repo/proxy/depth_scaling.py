"""Relaxation steps of TanPC across depth (the depth appendix, Figure 5): the reference transformer with n_block in
{2, 4, ..., 18} blocks (L = 3 n_block vertices).

  networks    at initialisation (seed 1) and after 1000 steps of backpropagation (seed 1, data slice 0, fp64: the
              recipe of the run bp of runs.py, which this reproduces at n_block = 6)
  relaxation  the TanPC nudged phase (equilibrated precisions, beta = 0.05), fp64, on 4 held-out batches of 16
              sequences, with three solvers:
                hb_paper   heavy ball on the band [0.1, 8] of every other experiment
                hb_theory  heavy ball on the worst-case band [L^-2, 8]
                gd         gradient descent, step 1/8
              every CH steps: relative error |g - g_BP| / |g_BP| and cosine of the update g with backpropagation
  spectrum    lambda_max and lambda_min of the equilibrated Hessian (in the scaled coordinates u of the relaxation), by
              Lanczos with full reorthogonalisation on 2 sequences of batch 0

    python depth_scaling.py run 18 8 6 2      -> depth_scaling/n{n}.json (and depth_scaling/bp_n{n}.pkl, the trained network)
"""
import os, sys, json, time, pickle
import jax, jax.numpy as jnp, numpy as np
import common as P

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "depth_scaling")
BETA, LMIN, LMAX = 0.05, P.LMIN, P.LMAX
STEPS_BP, N_SLICE, SEED = 1000, 16, 1
CH = 5
CAP = {"hb_paper": 3000, "hb_theory": 3000, "gd": 6000}
EPS = (1e-2, 1e-4, 1e-6)
LANCZOS_K, LANCZOS_B = 200, 2


def pieces(th, x):
    z_free, x_inj = P.free_phase(th, x)
    prec, scale = P.equilibrate(th, z_free, x_inj)
    return z_free, x_inj, prec, scale


@jax.jit
def chunk(alpha, mu, th, ps, x, y, z_free, x_inj, prec, scale, u, up):
    """CH steps of heavy ball from (u, up); returns the new pair and the update read out there."""
    gradF = P.tangent_grad(th, ps, z_free, x_inj, y, BETA, prec, scale)

    def step(c, _):
        u, up = c
        return (P.hb_update(u, up, gradF(u), alpha, mu), u), None
    (u, up), _ = jax.lax.scan(step, (u, up), None, length=CH)
    return u, up, P.tangent_readout(th, x, z_free, P.scaling(scale)(u), BETA, prec)


def rel_err(g, gbp):
    a, b = P.flat(g), P.flat(gbp)
    return float(jnp.linalg.norm(a - b) / jnp.linalg.norm(b)), float(P.cosine(g, gbp))


def relax_curve(alpha, mu, cap, th, ps, x, y, gbp):
    z_free, x_inj, prec, scale = jax.jit(pieces)(th, x)
    u = up = P.tmap(jnp.zeros_like, z_free)
    steps, rel, cos = [], [], []
    for k in range(CH, cap + 1, CH):
        u, up, g = chunk(alpha, mu, th, ps, x, y, z_free, x_inj, prec, scale, u, up)
        r, c = rel_err(g, gbp)
        steps.append(k); rel.append(r); cos.append(c)
        if r < 0.1 * EPS[-1] or not np.isfinite(r):
            break
    first = {f"{e:g}": next((s for s, r in zip(steps, rel) if r <= e), None) for e in EPS}
    return dict(steps=steps, rel=rel, cos=cos, steps_to=first)


def lanczos_extremes(th, ps, x, y):
    x, y = x[:LANCZOS_B], y[:LANCZOS_B]
    z_free, x_inj, prec, scale = jax.jit(pieces)(th, x)
    shapes = [a.shape for a in z_free]
    sizes = [int(np.prod(s)) for s in shapes]

    def unflat(v):
        out, i = [], 0
        for s, n in zip(shapes, sizes):
            out.append(v[i:i + n].reshape(s)); i += n
        return tuple(out)

    @jax.jit
    def hv(v):                                       # the energy is quadratic in u: H v = grad(v) - grad(0)
        gradF = P.tangent_grad(th, ps, z_free, x_inj, y, BETA, prec, scale)
        zero = P.tmap(jnp.zeros_like, z_free)
        return P.flat(gradF(unflat(v))) - P.flat(gradF(zero))

    n = sum(sizes)
    v = jax.random.normal(jax.random.PRNGKey(0), (n,), dtype=jnp.float64)
    v = v / jnp.linalg.norm(v)
    V, al, be = [v], [], []
    for i in range(LANCZOS_K):
        w = hv(V[-1])
        a = jnp.vdot(w, V[-1]); al.append(float(a))
        Vm = jnp.stack(V)
        w = w - Vm.T @ (Vm @ w)
        w = w - Vm.T @ (Vm @ w)                      # twice: full reorthogonalisation
        b = float(jnp.linalg.norm(w))
        if b < 1e-12 or i == LANCZOS_K - 1:
            break
        be.append(b); V.append(w / b)
    k = len(al)
    Tm = np.diag(al) + np.diag(be[:k - 1], 1) + np.diag(be[:k - 1], -1)
    ev = np.linalg.eigvalsh(Tm)
    return dict(lmax=float(ev[-1]), lmin=float(ev[0]), iters=k, dim=n)


def run_depth(nb):
    os.makedirs(OUT, exist_ok=True)
    out_path = os.path.join(OUT, f"n{nb}.json")
    if os.path.exists(out_path):
        print(f"[n{nb}] done already"); return
    t0 = time.time()
    _, stream, valid = P.build(n_block=nb)
    params0 = P.init_params(SEED)
    sl = stream[: len(stream) // N_SLICE]
    bp_path = os.path.join(OUT, f"bp_n{nb}.pkl")
    if os.path.exists(bp_path):
        rec = pickle.load(open(bp_path, "rb")); params_bp = P.tmap(jnp.asarray, rec["params"]); log = rec["log"]
    else:
        params_bp, log = P.train(params0, P.bp_grad, sl, valid, steps=STEPS_BP, seed=SEED, desc=f"bp n_block={nb}")
        pickle.dump({"params": P.tmap(np.asarray, params_bp), "log": log}, open(bp_path, "wb"))
    val_ppl = float(np.exp(log[-1]["val"]))
    print(f"[n{nb}] bp trained: val ppl {val_ppl:.2f} ({time.time() - t0:.0f} s)", flush=True)

    L = 3 * nb
    solvers = {"hb_paper": P.heavy_ball(LMIN, LMAX), "hb_theory": P.heavy_ball(L ** -2, LMAX), "gd": (1 / LMAX, 0.0)}
    batches = [tuple(jnp.asarray(a) for a in valid[k]) for k in range(4)]
    bpg = jax.jit(P.bp_grad)
    res = dict(n_block=nb, L=L, val_ppl_bp=val_ppl, solvers={k: dict(alpha=a, mu=m) for k, (a, m) in solvers.items()},
               nets={})
    for net, prm in (("init", params0), ("trained", params_bp)):
        th, ps = prm["theta"], prm["psi"]
        spec = lanczos_extremes(th, ps, *batches[0])
        spec["kappa"] = spec["lmax"] / spec["lmin"]
        print(f"[n{nb}] {net}: lmax {spec['lmax']:.3f} lmin {spec['lmin']:.4g} kappa {spec['kappa']:.1f} "
              f"(L^-2 = {L ** -2:.2e})", flush=True)
        curves = {}
        for sname, (a, m) in solvers.items():
            curves[sname] = []
            for b, (x, y) in enumerate(batches):
                c = relax_curve(a, m, CAP[sname], th, ps, x, y, bpg(th, ps, x, y))
                curves[sname].append(c)
                print(f"[n{nb}] {net} {sname} b{b}: steps to {c['steps_to']}, final rel {c['rel'][-1]:.2e}", flush=True)
        res["nets"][net] = dict(spectrum=spec, curves=curves)
    json.dump(res, open(out_path, "w"))
    print(f"[n{nb}] DONE in {time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__" and sys.argv[1:2] == ["run"]:
    for nb in map(int, sys.argv[2:]):
        run_depth(nb)
    print("ALL_DONE", flush=True)
