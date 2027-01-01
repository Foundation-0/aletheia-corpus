"""PC-EP on the reference transformer: the energy, equilibrated precisions, the relaxations of the nudged phase
(gradient descent and heavy ball on the nonlinear energy, TanPC, ΔPC), the readouts of the update, and the
training loop shared by every experiment of proxy/."""
import os, sys, math, time
from tqdm.auto import tqdm
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "pcep"))
import jax, jax.numpy as jnp, numpy as np, optax
import transformer as M, data as D

tmap = jax.tree_util.tree_map
bc = lambda s, a: s.reshape((-1,) + (1,) * (a.ndim - 1))      # per-sample scalar, broadcast over a
flat = lambda t: jnp.concatenate([a.ravel() for a in jax.tree_util.tree_leaves(t)])
predictions, forward, vertices, embed, cost = M.predictions, M.forward, M.vertices, M.embed, M.cost


def build(n_block=6, d_model=128, n_head=4, T=64, seed=0):
    """The reference transformer with `n_block` blocks, in double precision. Returns (params, the training stream,
    the 20 validation batches of 16 sequences)."""
    jax.config.update("jax_default_matmul_precision", "highest")
    jax.config.update("jax_enable_x64", True)
    M.configure(n_block=n_block, d_model=d_model, n_head=n_head, t_max=T)
    params = M.init_params(jax.random.PRNGKey(seed), n_token=D.vocab_size())
    return params, D.load_stream("train"), D.eval_batches(D.load_stream("valid"), 16, T, 20)


def init_params(seed, dtype="fp64"):
    p = M.init_params(jax.random.PRNGKey(seed), n_token=D.vocab_size())
    return tmap(lambda a: a.astype(jnp.float32), p) if dtype == "fp32" else p


def free_phase(theta, x):
    """The free phase of a feedforward graph is the forward pass."""
    x_inj = M.embed(theta, x)
    return M.forward(theta, x_inj), x_inj


def quad(r, prec=None):
    """1/2 sum_i pi_i |r_i|^2 over the vertices i (prec: per-vertex, per-sample precisions; None: all one)."""
    return 0.5 * sum(jnp.sum((1.0 if prec is None else bc(prec[i], a)) * a ** 2) for i, a in enumerate(r))


def energy(theta, z, x_inj, prec=None):
    """E = 1/2 sum_i pi_i |z_i - prediction_i|^2, summed over the batch."""
    return quad(tmap(jnp.subtract, z, M.predictions(theta, z, x_inj)), prec)


def bp_grad(theta, psi, x, y):
    loss = lambda p: M.ce_loss(p["psi"], M.forward(p["theta"], M.embed(p["theta"], x)), y)
    return jax.grad(loss)({"theta": theta, "psi": psi})["theta"]


def cosine(ga, gb):
    a, b = flat(ga), flat(gb)
    return a @ b / (jnp.linalg.norm(a) * jnp.linalg.norm(b) + 1e-30)


# ------------------------------------------------------------------ equilibrated precisions
def _op_norm(f, x, n_iter=10):
    """Per-sample |df/dx|_2 at x, by power iteration on J^T J."""
    B = x.shape[0]
    nrm = lambda a: jnp.sqrt(jnp.sum(a.reshape(B, -1) ** 2, axis=1))
    _, vjp = jax.vjp(f, x)
    def body(_, c):
        u = c[0] / bc(c[1] + 1e-30, x)
        w = vjp(jax.jvp(f, (x,), (u,))[1])[0]
        return w, nrm(w)
    u0 = jax.random.normal(jax.random.PRNGKey(0), x.shape, x.dtype)
    return jnp.sqrt(jax.lax.fori_loop(0, n_iter, body, (u0, nrm(u0)))[1])


def edge_gains(theta, z_free, x_inj, mlp=None):
    """Per block and per sample, the gains at the free state of the three edges that are not residual connections:
    attention f_{l-1} -> a_l, MLP input a_l -> h_l and output projection h_l -> f_l."""
    out, prev = [], x_inj
    for l in range(M.N_BLOCK):
        th = theta[f"b{l}"]
        hid, fout = (M.pred_h, M.pred_f) if mlp is None else mlp(l)
        a, h, f = z_free[3 * l: 3 * l + 3]
        out.append((_op_norm(lambda v: M.pred_a(th, v), prev),
                    _op_norm(lambda v: hid(th, v), a),
                    _op_norm(lambda v: fout(th, a, v), h)))
        prev = f
    return out


def equilibrate(theta, z_free, x_inj, mlp=None):
    """The per-edge rule on the graph of a block: s_a = g_att s_{f,prev}, s_h = g_up s_a, s_f = s_a + g_down s_h (the
    residual edge a -> f has gain one), gains floored at 1e-6, scales normalised so that the last vertex has s = 1.
    Returns the precisions pi_i = 1 / s_i^2 and the scales s_i, per vertex and per sample."""
    fl = jnp.asarray(1e-6, x_inj.dtype)
    s, s_stream = [], jnp.ones((x_inj.shape[0],), x_inj.dtype)
    for g_att, g_hid, g_out in edge_gains(theta, z_free, x_inj, mlp):
        s_a = jnp.maximum(g_att, fl) * s_stream
        s_h = jnp.maximum(g_hid, fl) * s_a
        s_f = s_a + jnp.maximum(g_out, fl) * s_h
        s += [s_a, s_h, s_f]
        s_stream = s_f
    s = [si / s[-1] for si in s]
    return tuple(1 / si ** 2 for si in s), tuple(s)


def scaling(scale):
    """d = S u: the displacement from the scaled coordinates u in which the equilibrated relaxation runs."""
    if scale is None:
        return lambda u: u
    return lambda u: tuple(bc(s, a) * a for s, a in zip(scale, u))


def heavy_ball(lmin, lmax):
    """Step size and momentum of heavy ball for a spectrum in [lmin, lmax]."""
    s1, s2 = math.sqrt(lmax), math.sqrt(lmin)
    return 4 / (s1 + s2) ** 2, ((s1 - s2) / (s1 + s2)) ** 2


LMIN, LMAX = 0.1, 8.0                       # the band of every equilibrated relaxation
ALPHA_HB, MU_HB = heavy_ball(LMIN, LMAX)


def hb_update(u, u_prev, g, alpha, mu):
    return tmap(lambda a, b, c: a + mu * (a - b) - alpha * c, u, u_prev, g)


# ------------------------------------------------------------------ Hessian of the nudged phase
def quad_form(theta, z_free, x_inj, prec=None, scale=None):
    """The energy to second order at the free state, in the scaled coordinates u:
    Q(u) = 1/2 sum_i pi_i |(S u)_i - (J S u)_i|^2, J the Jacobian of the predictions."""
    _, jvpG = jax.linearize(lambda zz: M.predictions(theta, zz, x_inj), z_free)
    S = scaling(scale)
    def Q(u):
        d = S(u)
        return quad(tmap(lambda a, b: a - b, d, jvpG(d)), prec)
    return Q


def _extremes(theta, z_free, x_inj, prec, scale, iters):
    H = jax.grad(quad_form(theta, z_free, x_inj, prec, scale))
    nrm = lambda t: jnp.sqrt(sum(jnp.sum(a.reshape(a.shape[0], -1) ** 2, 1) for a in t))
    def power(op):
        v = tmap(lambda a: jax.random.normal(jax.random.PRNGKey(1), a.shape, a.dtype), z_free)
        def body(_, c):
            w = op(c[0]); lam = nrm(w)
            return tmap(lambda a: a / bc(lam + 1e-30, a), w), lam
        return jax.lax.fori_loop(0, iters, body, (v, nrm(v)))[1]
    lmax = power(H)
    lmin = lmax - power(lambda v: tmap(lambda hv, vv: bc(lmax, vv) * vv - hv, H(v), v))
    return lmax, lmin


def extremes(theta, z_free, x_inj, prec=None, scale=None, iters=60):
    """Per-sample (lambda_max, lambda_min) of the Hessian of quad_form, by power iteration on H and on
    lambda_max I - H."""
    return jax.jit(_extremes, static_argnums=5)(theta, z_free, x_inj, prec, scale, iters)


# ------------------------------------------------------------------ nudged phase and readouts
def tangent_grad(theta, psi, z_free, x_inj, y, beta, prec, scale):
    """TanPC: the gradient in u of the energy of the tangent model,
    1/2 sum_i pi_i |d_i - (J d)_i|^2 + beta <dC/dz(z_free), d>, d = S u, J the Jacobian at the free state."""
    S = scaling(scale)
    _, J = jax.linearize(lambda z: M.predictions(theta, z, x_inj), z_free)
    gC = jax.grad(lambda z: M.cost(psi, z, y))(z_free)
    F = lambda d: quad(tmap(jnp.subtract, d, J(d)), prec) + beta * sum(jnp.vdot(g, a) for g, a in zip(gC, d))
    return jax.grad(lambda u: F(S(u)))


def relax(theta, psi, z_free, x_inj, y, beta, T, alpha, mu=0.0, prec=None, scale=None, tangent=False):
    """Nudged phase: T steps of heavy ball (gradient descent when mu = 0) from the free state, in the scaled
    coordinates u, on the energy E + beta C, or on the tangent model. Returns the displacement d = S u and the norm
    of the gradient at every step."""
    if tangent:
        gradF = tangent_grad(theta, psi, z_free, x_inj, y, beta, prec, scale)
    else:
        S = scaling(scale)
        F = lambda d: (lambda z: energy(theta, z, x_inj, prec) + beta * M.cost(psi, z, y))(tmap(jnp.add, z_free, d))
        gradF = jax.grad(lambda u: F(S(u)))

    def step(carry, _):
        u, u_prev = carry
        g = gradF(u)
        return (hb_update(u, u_prev, g, alpha, mu), u), jnp.linalg.norm(flat(g))

    u0 = tmap(jnp.zeros_like, z_free)
    (u, _), resid = jax.lax.scan(step, (u0, u0), None, length=T)
    return scaling(scale)(u), resid


def nudged_states(theta, psi, x, y, beta, precisions=None, **kw):
    """Free state and the states nudged by +beta and -beta (precisions: a function such as equilibrate, or None)."""
    z_free, x_inj = free_phase(theta, x)
    prec, scale = precisions(theta, z_free, x_inj) if precisions else (None, None)
    d_plus, _ = relax(theta, psi, z_free, x_inj, y, +beta, prec=prec, scale=scale, **kw)
    d_minus, _ = relax(theta, psi, z_free, x_inj, y, -beta, prec=prec, scale=scale, **kw)
    return z_free, tmap(jnp.add, z_free, d_plus), tmap(jnp.add, z_free, d_minus), prec


def ep_readout(theta, x, z_plus, z_minus, beta, prec=None):
    """Centred EP update (dE/dtheta(z_plus) - dE/dtheta(z_minus)) / (2 beta), averaged over the batch."""
    dE = lambda z: jax.grad(lambda th: energy(th, z, M.embed(th, x), prec))(theta)
    return tmap(lambda a, b: (a - b) / (2 * beta * x.shape[0]), dE(z_plus), dE(z_minus))


def tangent_readout(theta, x, z_free, d, beta, prec):
    """TanPC update: dE/dtheta to first order in the displacement d, divided by beta, averaged over the batch."""
    dE = lambda z: jax.grad(lambda th: energy(th, z, M.embed(th, x), prec))(theta)
    return tmap(lambda a: a / (beta * x.shape[0]), jax.jvp(dE, (z_free,), (d,))[1])


def live_problem(theta, psi, x_inj, y, beta, prec, scale):
    """ΔPC. Each vertex holds its live state z, which starts at the free state, and its displacement d = S u since the
    nudge began. With the Jacobian J(z) and the cost gradient taken at the live state:
        e     = d - J(z) d                                     the live prediction error
        force = Pi e - J(z)^T Pi e + beta dC/dz(z)
    Returns live_error(z, d) -> (e, J(z)) and grad_u(z, u) = S force, the gradient in u."""
    S = scaling(scale)
    pred = lambda z: M.predictions(theta, z, x_inj)

    def live_error(z, d):
        _, Jz = jax.linearize(pred, z)
        return tmap(jnp.subtract, d, Jz(d)), Jz

    def grad_u(z, u):
        e, Jz = live_error(z, S(u))
        pe = tuple(bc(p, a) * a for p, a in zip(prec, e))
        JTpe = jax.linear_transpose(Jz, z)(pe)[0]
        gC = jax.grad(lambda zz: M.cost(psi, zz, y))(z)
        return S(tmap(lambda a, b, c: a - b + beta * c, pe, JTpe, gC))
    return live_error, grad_u


def live_step(S, z, u, u_new):
    """The live state follows the displacement: z <- z + S (u_new - u)."""
    return tmap(jnp.add, z, S(tmap(jnp.subtract, u_new, u)))


def relax_live(theta, psi, z_free, x_inj, y, beta, T, alpha, mu, prec, scale):
    """T heavy-ball steps of ΔPC. Returns the live state z, the displacement d, the live error e and |grad| per step."""
    S = scaling(scale)
    live_error, grad_u = live_problem(theta, psi, x_inj, y, beta, prec, scale)

    def step(carry, _):
        z, u, u_prev = carry
        g = grad_u(z, u)
        u_new = hb_update(u, u_prev, g, alpha, mu)
        return (live_step(S, z, u, u_new), u_new, u), jnp.linalg.norm(flat(g))

    u0 = tmap(jnp.zeros_like, z_free)
    (z, u, _), resid = jax.lax.scan(step, (z_free, u0, u0), None, length=T)
    d = S(u)
    return z, d, live_error(z, d)[0], resid


def live_readout(theta, x, z, e, beta, prec):
    """ΔPC update: dE/dtheta to first order in the live error, at the live state, divided by beta, averaged over the
    batch."""
    ct = tuple(-bc(p, a) * a for p, a in zip(prec, e))
    _, vjp = jax.vjp(lambda th: M.predictions(th, z, M.embed(th, x)), theta)
    return tmap(lambda a: a / (beta * x.shape[0]), vjp(ct)[0])


# ------------------------------------------------------------------ training
def train(params, grad_fn, stream, valid, steps=1000, bs=32, T=64, every=100, snapshots=False,
          lr=2.5e-4, warmup=200, clip=0.25, wd=0.01, seed=0, desc=None):
    """AdamW on theta with the update grad_fn(theta, psi, x, y); the output layer psi gets the exact cross-entropy
    gradient at the free state. Every `every` steps: validation loss, cosine of the update with the backpropagation
    gradient on the first validation batch (and the parameters when snapshots=True)."""
    sched = optax.warmup_cosine_decay_schedule(0.0, lr, warmup, steps)
    opt = optax.chain(optax.clip_by_global_norm(clip), optax.adamw(sched, weight_decay=wd))

    @jax.jit
    def step(params, st, x, y):
        th, psi = params["theta"], params["psi"]
        z, _ = free_phase(th, x)
        g = {"theta": grad_fn(th, psi, x, y), "psi": jax.grad(lambda ps: M.ce_loss(ps, z, y))(psi)}
        upd, st = opt.update(g, st, params)
        return optax.apply_updates(params, upd), st

    @jax.jit
    def measure(p, x, y):
        return {"val": jnp.mean(jnp.stack([M.ce_loss(p["psi"], free_phase(p["theta"], jnp.asarray(a))[0], jnp.asarray(b))
                                           for a, b in valid])),
                "cos": cosine(grad_fn(p["theta"], p["psi"], x, y), bp_grad(p["theta"], p["psi"], x, y))}

    st, rng, log = opt.init(params), np.random.default_rng(seed), []
    px, py = (jnp.asarray(a) for a in valid[0])
    t0 = time.time()
    bar = tqdm(range(1, steps + 1), desc=desc, leave=True)
    for s in bar:
        x, y = (jnp.asarray(a) for a in D.sample_batch(stream, rng, bs, T))
        params, st = step(params, st, x, y)
        if s == 1 or s % every == 0:
            log.append({"step": s, **{k: float(v) for k, v in measure(params, px, py).items()}})
            if snapshots:
                log[-1]["params"] = params
            bar.set_postfix(ppl=f"{np.exp(log[-1]['val']):.1f}", cos=f"{log[-1]['cos']:.3f}")
    bar.close()
    print(f"{steps} steps in {time.time() - t0:.0f} s   validation ppl {np.exp(log[-1]['val']):.2f}   cos {log[-1]['cos']:.4f}")
    return params, log
