"""LPI-206 Track 2 CPU reference. stdout is deterministic JSON, wall time external."""
import ast
from fractions import Fraction as F
from itertools import chain, product
import json
import math
from pathlib import Path
import struct

import numpy as np
import torch as t

ROOT = Path(__file__).resolve().parents[2] / "portals/ml_wave_dec20"
A = 0.15


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def close(x, y, tol=1e-8):
    t.testing.assert_close(x, y, rtol=tol, atol=tol)


def bf(x):
    return x.bfloat16().double()


def norm(x):
    return t.linalg.vector_norm(x)


def op(x):
    return t.linalg.matrix_norm(x, ord=2)


def energy(e, h):
    return ((e @ h) * e).sum()


def normal(x):
    return ((x == 0) | ((x.abs() >= 2.**-126) & (x.abs() <= t.finfo(t.bfloat16).max))).all()


def gauge(w, x, k):
    s = 2.**k.double()
    require((k == k.round()).all() and (k.abs() <= 4).all(), "exponent")
    u, v = w * s, x / s[:, None]
    require(all(normal(z) for z in (w, x, u, v)), "range")
    require(t.equal(bf(u), u) and t.equal(bf(v), v), "inexact section")
    return s


def plan(h, block=2):
    # Work in original coordinates. Precompute all real tail solves.
    out = []
    for j in range(0, len(h), block):
        b, i = slice(j, j+block), slice(j+block, None)
        r = t.linalg.solve(h[i, i], h[i, b])
        out.append((b, i, r, h[b, b] - h[b, i] @ r))
    return out


def pack(w, s, steps, feedback=True):
    u = bf(w*s)
    scale = bf(u.abs().amax(1, keepdim=True)/7)
    scale = t.where(scale == 0, 1., scale)
    work = u/s
    q = t.empty_like(w)
    cost = 0.
    for b, i, r, lam in steps:
        v = work[:, b]
        codes = (v*s[b]/scale).round().clamp(-7, 7)
        q[:, b] = codes*scale
        e = v - q[:, b]/s[b]
        cost = cost + energy(e, lam)
        if feedback:
            work[:, i] += e @ r.T
    return q, cost


def integers(x):
    pairs = [v.as_integer_ratio() for v in x.flatten().tolist()]
    den = max(d for _, d in pairs)
    return np.array([n*(den//d) for n, d in pairs], dtype=object).reshape(x.shape), den


def exact_scorer(x):
    # H = (20 XX' + 3 N I)/(20 N), exactly over Q.
    z, d = integers(x)
    n = x.shape[1]
    h = 20*(z @ z.T) + (3*n*d*d)*np.eye(len(x), dtype=object)

    def score(e):
        y, f = integers(e)
        return F(int(((y @ h)*y).sum()), 20*n*d*d*f*f)
    return score


def dyadic(w, x, h, family):
    steps, score = plan(h), exact_scorer(x)
    best = None
    for k in family:
        s = gauge(w, x, k)
        q, cost = pack(w, s, steps)
        e = w - q/s
        close(cost, energy(e, h))
        value = score(e)
        require(math.isclose(float(value), float(cost), rel_tol=1e-8, abs_tol=1e-9), "exact J")
        if best is None or value < best[0]:
            best = value, s, q
    return best


def family(z):
    base = z.round()
    yield t.zeros_like(z)
    for shifts in product((-1, 0, 1), repeat=3):
        yield (base + t.tensor(shifts)[(z > -1).long() + (z > 1).long()]).clamp(-4, 4)


def fixed_codes(w, q, s, x, h):
    """Exact best responses for fixed reconstruction columns, no requantization."""
    # E = (256 W - Q diag(256/s)) / 256. Common integer units.
    both, den = integers(t.cat((w, q)))
    wi, qi = np.split(both, 2)
    z, dx = integers(x)
    n = x.shape[1]
    hi = 20*(z @ z.T) + (3*n*dx*dx)*np.eye(len(x), dtype=object)
    ticks = [int(256/v) for v in s]
    grid = [2**i for i in range(9)]
    e = wi*256 - qi*ticks
    eh = e @ hi
    cost = int((eh*e).sum())
    original = cost
    sweeps = 0
    while True:
        sweeps += 1
        before = cost
        for i, old in enumerate(ticks):
            u = qi[:, i]
            a = int(u @ u)*hi[i, i]
            b = int(eh[:, i] @ u)
            if a == 0:
                continue
            # Nearest grid point to old+b/a, with no logarithms or float ties.
            best = min(grid, key=lambda j: abs(a*(j-old)-b))
            change = best-old
            delta = a*change**2-2*b*change
            require(delta == min(a*(j-old)**2-2*b*(j-old) for j in grid), "best response")
            if delta < 0:
                ticks[i] = best
                cost += delta
                e[:, i] -= change*u
                eh -= np.outer(change*u, hi[i])
        if before == cost:
            break
    require(cost <= original and cost == int(((e @ hi)*e).sum()), "descent")
    d = 256/t.tensor(ticks, dtype=t.float64)
    gauge(w, x, d.log2())
    exact = F(cost, 20*n*dx*dx*(256*den)**2)
    close(energy(w-q/d, h), t.tensor(float(exact)))
    return d, str(exact), sweeps


def rational_metric(w, q, s, x):
    # Exact effective W-Q diag(1/s), including non-power BF16 scales.
    y, den = integers(t.cat((w, q)))
    wi, qi = np.split(y, 2)
    inv = [1/F(v) for v in s.tolist()]
    common = math.lcm(*(v.denominator for v in inv))
    e = wi*common-qi*[int(common*v) for v in inv]
    z, dx = integers(x)
    n = x.shape[1]
    h = 20*(z @ z.T) + (3*n*dx*dx)*np.eye(len(x), dtype=object)
    return F(int(((e @ h)*e).sum()), 20*n*dx*dx*(common*den)**2)


def quant():
    # Independent exact tiny exhaustive check, including a full off-diagonal metric.
    w = bf(t.randn(5, 4))
    x = bf(t.randn(4, 17))
    h = x @ x.T/17 + A*t.eye(4)
    grid = [t.tensor(k) for k in product(range(-1, 2), repeat=4)]
    val, _, _ = dyadic(w, x, h, grid)

    def brute(k):
        s = 2.**k.double()
        e = w - pack(w, s, plan(h))[0]/s
        return float((e @ x).square().sum()/17 + A*e.square().sum())
    require(math.isclose(float(val), min(map(brute, grid)), rel_tol=1e-12), "global grid")
    val_tiny = val
    d, _, sweeps = fixed_codes(w, 2*w, t.ones(4), x, h)
    require(sweeps > 1 and energy(w-2*w/d, h) < energy(w, h), "nontrivial response")
    try:
        gauge(t.full((1, 1), 2.**-126), t.ones(1, 1), t.tensor([-1]))
    except RuntimeError as err:
        require(str(err) == "range", "wrong guard")
    else:
        raise RuntimeError("subnormal accepted")
    # Nested bit-prefix clock and a midpoint in the PC-WSC metric.
    v = t.tril(t.ones(8, 8)) * 2.**(-t.arange(1, 9).double()/2)
    clock = (2.**-t.arange(1, 9).double()).cumsum(0)
    close(v @ v.T, t.minimum(clock[:, None], clock))
    a, b = w[:2], w[2:4]
    close(energy((a+b)/2, h), (energy(a, h)+energy(b, h))/2-energy(a-b, h)/4)
    rows = []
    for seed in (205, 206, 207):
        t.manual_seed(seed)
        n = 64
        gain = 2.**t.linspace(-3, 3, n)
        mix = t.randn(n, 8)/math.sqrt(8)

        def panel():
            g = t.randn(8, 512) / t.randn(3, 8, 512).square().mean(0).sqrt()
            return bf(gain[:, None]*(mix @ g + .04*t.randn(n, 512)))
        x, test = panel(), panel()
        w = bf(t.randn(n, n)/t.randn(4, n, n).square().mean(0).sqrt()/gain.sqrt()/8)
        h = x @ x.T/512 + A*t.eye(n)
        steps = plan(h)
        smooth = (x.abs().amax(1)/w.abs().amax(0)).sqrt()
        val, s, q = dyadic(w, x, h, family(smooth.log2()))
        require((s != 1).any(), "vacuous gauge")
        e = w - q/s
        close(energy(e*s, h/s[:, None]/s), energy(e, h))
        probe = test[:, 0]
        require(norm(e @ probe)**2 <= energy(e, h)*(probe @ t.linalg.solve(h, probe))+1e-10,
                "pointwise operator bound")
        require(energy(2*e, h/4 + .75*A*t.eye(n)) > energy(e, h), "ridge witness")
        require(t.equal((w*s) @ (x/s[:, None]), w @ x), "paired drift")
        refined, optimal, sweeps = fixed_codes(w, q, s, x, h)
        z = smooth.log2()
        sq_grid = [t.ones_like(z)] + [
            bf(smooth*2.**t.tensor(shifts)[(z > -1).long() + (z > 1).long()])
            for shifts in product((-1, 0, 1), repeat=3)]
        tuned = min(sq_grid, key=lambda a: float(energy(w-pack(w, a, steps)[0]/a, h)))
        rows.append(dict(sweeps=sweeps, refined_exact=optimal, seed=seed, cond=float(t.linalg.cond(h)), moved=int((s != 1).sum()),
                         exact=str(val)))
        for key, d, bits in (("PC", t.ones(n), 0), ("SQ", bf(smooth), 16),
                             ("SQ_search", tuned, 16), ("D", s, 4), ("D_fixed", refined, 4),
                             ("D_static", s, 4)):
            if key == "D_fixed":
                packed = q
            else:
                packed, cost = pack(w, d, steps, key != "D_static")
            err = w - packed/d
            loss = energy(err, h)
            if key not in ("D_static", "D_fixed"):
                close(cost, energy(bf(w*d)/d-packed/d, h))
            if key == "D":
                require(float(loss) <= rows[-1]["PC"]["J"]+1e-8, "identity candidate")
            drift = bf(w*d) @ bf(x/d[:, None]) - w @ x
            rt = int((bf(bf(w*d)/d) != w).sum() + (bf(bf(x/d[:, None])*d[:, None]) != x).sum())
            if key in ("D", "D_fixed"):
                require(rt == 0 and drift.abs().max() == 0, "gauge")
            exact = rational_metric(w, packed, d, x)
            close(loss, t.tensor(float(exact)))
            if key == "D_fixed":
                require(str(exact) == optimal, "rational refinement")
            if key == "SQ":
                require(rt > 0 and drift.abs().max() > 0, "inactive continuous control")
            held = w @ test - packed @ bf(test/d[:, None])
            rows[-1][key] = dict(J=float(exact), rational=str(exact), held=float(held.square().sum()/512),
                                  drift=float(drift.abs().max()), rt=rt, bpw=4+(16+bits)/n)
    return dict(tiny=str(val_tiny), panels=rows), q/refined


def resolver(b, lam):
    d = b.shape[1]
    eye = t.eye(d)
    # Eliminate y in ||x||² + ||Bx-y||² + ||y||².
    s = eye + b.T @ b - b.T @ t.linalg.solve(2*t.eye(len(b)), b)
    close(s, eye + b.T @ b/2)
    return t.linalg.solve(eye+lam*s, eye), s


def fl(s, lam):
    eye = t.eye(len(s))
    coeff = adj = eye
    det = 1.
    for j in range(1, len(s)+1):
        z = s @ coeff
        e = z.trace()/j
        coeff = e*eye-z
        det = det+lam**j*e
        if j < len(s):
            adj = adj+lam**j*coeff
    close(det, t.linalg.det(eye+lam*s))
    return adj/det


def reset(h, x, m, radius):
    return x + norm(x)*(m @ h)/norm(h).clamp_min(radius)


def holo(h, x, m, radius):
    return (h+reset(h, x, m, radius))/2


def loops():
    t.manual_seed(2062)
    d = 8
    x = t.randn(d)
    w = 2.4*t.linalg.qr(t.randn(d, d)).Q
    r, s = resolver(t.randn(5, d)/math.sqrt(d), 4.)
    close(r, fl(s, 4.))
    m, radius = r @ w, .75*norm(x)
    l = float(norm(x)*op(m)/radius)
    lo, hi = (1-l)/2, (1+l)/2
    require(l < 1 and 1+l < 2, "step bound")
    close(reset(2*x, x, m, radius), reset(x, x, m, radius))
    require(norm(reset(.1*x, x, m, radius)-reset(x, x, m, radius)) > .001, "floor witness")
    sphere = t.eye(2)
    for mid in (sphere[1], -sphere[1]):
        close(t.acos(mid @ sphere[0]), t.tensor(math.pi/2))
        close(t.acos(mid @ -sphere[0]), t.tensor(math.pi/2))
    starts = [x, 2*x, .01*x, -x] + list(t.randn(12, d))
    probe = t.randn(d)
    probe = probe/norm(probe)
    arms = {"res": lambda h: h+.5*(w @ h),
            "rms": lambda h: h+.5*(reset(h, x, w, 0.)-x),
            "fern": lambda h: reset(h, x, w, 0.),
            "fern_eps": lambda h: x + norm(x)*(w @ h)/(h.square().sum()+d*1e-6).sqrt(),
            "mid_only": lambda h: holo(h, x, w, radius),
            "holo": lambda h: holo(h, x, m, radius)}
    data = {}
    for name, step in arms.items():
        states = starts[:]
        jac = [t.eye(d)]*len(states)
        track = []
        for depth in range(1, 17):
            prev = states
            states = [step(h) for h in prev]
            for i, h in enumerate(prev):
                local = t.autograd.functional.jacobian(step, h, vectorize=True)
                jac[i] = local @ jac[i]
                if name == "holo":
                    ident = t.eye(d)
                    nr = norm(h)
                    proj = ident if nr < radius else ident-t.outer(h, h)/nr**2
                    close(local, (ident+norm(x)*m @ proj/max(nr, radius))/2)
                    require(op(local-ident) <= .5*(1+l)+1e-10, "residual Jacobian")
            sv = t.linalg.svdvals(t.stack(jac))
            grad = t.linalg.vector_norm(probe @ t.stack(jac), dim=-1)
            pair = norm(states[0]-states[1])/norm(x)
            ratios = t.pdist(t.stack(states))/t.pdist(t.stack(starts))
            record = dict(depth=depth, peak=float(max(map(norm, states))/norm(x)),
                          var=float(grad.var(correction=0)), mean=float(grad.mean()),
                          smin=float(sv.min()), smax=float(sv.max()), ray=float(pair),
                          pairmin=float(ratios.min()), pairmax=float(ratios.max()))
            require(all(math.isfinite(v) for v in record.values()), "loop finite")
            if name == "holo":
                require(min(sv.min(), ratios.min()) >= lo**depth-1e-12 and
                        max(sv.max(), ratios.max()) <= hi**depth+1e-12, "bi-Lipschitz")
                require((t.linalg.slogdet(t.stack(jac)).sign > 0).all(), "orientation")
            if name == "fern":
                require(pair == 0, "ray collision")
            track.append(record)
        data[name] = track
    require(data["fern_eps"][0]["ray"] > 0, "epsilon leakage")
    return dict(L=l, K=1+l, lower=lo, upper=hi, trace=data)


def page_pairs(name):
    blob = (ROOT / "weird_silicon_repo/02-pte-tuning/adapters" / f"adapter_{name}.pte").read_bytes()
    magic, ver, mode, size, count, width, rows = struct.unpack("<8s6I", blob[:32])
    pairs = list(struct.iter_unpack("<II", blob[32:]))
    require((magic, ver, mode, size, count, width, rows) ==
            (b"PTEADPT1", 1, 1, 4096, len(pairs), 4096, 12288), "header")
    require(len(set(chain(*pairs))) == 2*count and
            all(a//24576 == b//24576 < 8 and a%2 == b%2 for a, b in pairs), "illegal view")
    chosen = [(a, b) for a, b in pairs if a < 24576 and a%2 == 0][:8]
    ids = sorted(chain(*chosen))
    require(len(ids) == 16, "pages")
    return [(ids.index(a), ids.index(b)) for a, b in chosen]


def lowrank(y, weight, rank):
    u, s, vt = t.linalg.svd(y*weight.sqrt(), full_matrices=False)
    left = u[:, :rank]*s[:rank]
    right = vt[:rank]/weight.sqrt()
    close(((y-left @ right).square()*weight).sum(), s[rank:].square().sum())
    return bf(left) @ bf(right), float(s[rank:].square().sum()), (bf(left), bf(right))


def discrete(w, target, pairs, weight):
    perm = t.arange(len(w))
    exp = t.zeros(len(w))
    for a, b in pairs:
        def best(i, j):
            return min((float(((target[i]-2.**k*w[j]).square()*weight).sum()), k)
                       for k in (-1, 0, 1))
        def option(i, j):
            c, k = best(a, i)
            d, l = best(b, j)
            return c+d, i, j, k, l
        _, i, j, k, l = min(option(a, b), option(b, a))
        perm[a], perm[b], exp[a], exp[b] = i, j, k, l
    require(t.equal(perm[perm], t.arange(len(w))), "involution")
    base = 2.**exp[:, None]*w[perm]
    close(bf(base), base)
    return base, (perm, exp)


def wire_check(w, view, factors, expected, pure, budget):
    """Compact-panel index space, little endian. Round trip both BF16 payloads."""
    perm, exp = view
    pairs = [(i, j) for i, j in enumerate(perm.tolist()) if i < j]
    def encode(ab):
        return b"".join(v.bfloat16().view(t.int16).numpy().astype("<i2").tobytes() for v in ab)
    def decode(blob, r):
        z = t.from_numpy(np.frombuffer(blob, dtype="<i2").copy()).view(t.bfloat16).double()
        cut = len(w)*r
        return z[:cut].reshape(len(w), r) @ z[cut:].reshape(r, -1)
    rank = factors[0].shape[1]
    header = struct.pack("<8s6I", b"BRAID001", 1, rank, 4096, len(pairs), *w.shape)
    body = b"".join(struct.pack("<II", i, j) for i, j in pairs)
    blob = header+body+exp.to(t.int8).numpy().tobytes()+encode(factors)
    ref = encode(pure)
    require(len(blob) <= len(ref) == budget, "adapter bytes")
    envelope = blob.ljust(budget, b"\0")
    offset = 32+8*len(pairs)
    idx = t.arange(len(w))
    for i, j in struct.iter_unpack("<II", envelope[32:offset]):
        idx[i], idx[j] = j, i
    end = offset+len(w)
    scales = 2.**t.tensor(struct.unpack(f"<{len(w)}b", envelope[offset:end])).double()
    close(scales[:, None]*w[idx]+decode(envelope[end:len(blob)], rank), expected)
    close(decode(ref, rank+1), pure[0] @ pure[1])
    return len(blob)


def braid():
    t.manual_seed(2063)
    n, d = 16, 2048
    weight = t.tensor([1.15, 2.15]*(d//2))
    def loss(z):
        return (z.square()*weight).sum()
    stats = {}
    for name in ("sql_json", "style_math"):
        pairs = page_pairs(name)
        for seed in range(4):
            w = bf(t.randn(n, d))
            perm = t.arange(n)
            for i, j in pairs[::2]:
                perm[i], perm[j] = j, i
            p = t.eye(n)[perm]
            proj = (t.eye(n)-p)/2
            close(proj @ proj, proj)
            diff = w[perm]-w
            close(diff, -2*proj @ w)
            close(loss(diff), 2*((w*w-w*w[perm])*weight).sum())
            i, j = pairs[0]
            u = t.eye(n)[i]-t.eye(n)[j]
            single = t.outer(u, w[j]-w[i])
            close((single*weight).sum(0), t.zeros(d))
            require(t.linalg.matrix_rank(single) == 1, "rank-one counterexample")
            planted = 2.**t.tensor([1., -1., 0., 0.]*4)[:, None]*w[perm]
            for r in (2, 3, 4):
                lr = .08*t.randn(n, r) @ t.randn(r, d)
                for arm, target in (("hybrid", planted+lr), ("rank", w+lr),
                                    ("dense", w+.1*t.randn(n, d))):
                    base, view = discrete(w, target, pairs, weight)
                    fit, _, factors = lowrank(target-base, weight, r)
                    plain, _, _ = lowrank(target-w, weight, r)
                    strong, bound, pure = lowrank(target-w, weight, r+1)
                    budget = 2*(r+1)*(n+d)
                    size = wire_check(w, view, factors, base+fit, pure, budget)
                    denom = loss(target-w)
                    sample = [float(loss(target-z)/denom) for z in
                              (base+fit, w+plain, w+strong)] + [float(bound/denom), size]
                    require(sample[2]+1e-10 >= sample[3], "rank bound")
                    stats.setdefault(f"{arm}{r}", []).append(sample)
    return {k: dict(mean=t.tensor(v).mean(0).tolist(), wins=sum(a[0]+1e-12 < a[2] for a in v),
                    maxbytes=max(a[4] for a in v)) for k, v in stats.items()}


C = math.log(1.25)


def safe(reward):
    a = reward-reward.mean()
    return t.where(reward <= 0, a.clamp_max(0), a)


def band_loss(logratio, advantage, mask, beta=.1):
    """[batch, time], broadcast detached advantages, at least one valid token per row."""
    require(mask.dtype == t.bool and mask.any(1).all() and
            t.isfinite(logratio[mask]).all() and t.isfinite(advantage).all(), "panel")
    z = logratio.masked_fill(~mask, 0.).clamp(-C, C)
    return (-(z.exp()*advantage.detach()*mask).sum(1)/mask.sum(1)).mean() + (
        .5*beta*z[mask].square().mean())


def orthogonal(g, u):
    require(norm(u) > 0, "zero protected direction")
    return g-u*((g*u).sum()/(u*u).sum())


def band():
    def variance(a, b, q):
        return q*(1-q)*(a-b)**2
    high, low = F(5, 4), F(4, 5)
    def clamp(w):
        return max(low, min(high, w))
    out = {}
    for k in range(4, 13):
        p = F(1, 2**k)
        q = p**3
        u, v = p/q, (1-p)/(1-q)
        var = variance(u, v, q)
        null = (1-2*q)/(1-q)
        eps = float(q)*math.log(2)**2 + float(1-q)*math.log(null)**2
        require((.5/math.log(2))**2*eps <= variance(2, null, q)
                <= eps/math.log(2)**2, "in-band sandwich")
        require(p*var >= F(9, 10) and
                variance(clamp(u), clamp(v), q) <= (high-low)**2/4, "variance")
        if k == 4:
            require(var == F(1445, 91), "seed 205")
            out["ratio"] = [str(var), str(variance(clamp(u), clamp(v), q)),
                            str(q*clamp(u)+(1-q)*clamp(v))]
            for label, rewards in (("bad", [-1., 1.]), ("wrong", [0., -2.]),
                                   ("good", [1., -1.])):
                r = t.tensor(rewards)
                a = list(map(int, (r-r.mean()).tolist()))
                b = list(map(int, safe(r).tolist()))
                weights = (u, v)
                raw = [w*i for w, i in zip(weights, a)]
                grpo = [min(y, max(low, min(F(6, 5), w))*i)
                        for y, w, i in zip(raw, weights, a)]
                both = [clamp(w)*i for w, i in zip(weights, b)]
                only = [clamp(w)*i for w, i in zip(weights, a)]
                matched = [min(y, c) for y, c in zip(raw, only)]
                panel = (raw, grpo, only, both, matched)
                out[label] = dict(var=[str(variance(*z, q)) for z in panel],
                                  mean=[str(q*z[0]+(1-q)*z[1]) for z in panel])
                require(variance(*both, q) <= high**2, "advantage range")
                # Independent autograd for the policy terms of raw and sign-aware GRPO.
                for name, expected in (("raw", raw), ("grpo", grpo)):
                    logw = t.tensor([math.log(u), math.log(v)], requires_grad=True)
                    raw_gain = logw.exp()*(r-r.mean())
                    gain = raw_gain if name == "raw" else t.minimum(
                        raw_gain, logw.exp().clamp(.8, 1.2)*(r-r.mean()))
                    close(gain, t.tensor(list(map(float, expected))))
                    g, = t.autograd.grad(gain.sum(), logw)
                    close(g, t.tensor([float(raw[0]) if name == "raw" or a[0] < 0 else 0.,
                                       float(raw[1])]))
                z = t.tensor([math.log(u), math.log(v)], requires_grad=True)
                gains = z.clamp(-C, C).exp()*safe(r)
                close(gains, t.tensor(list(map(float, both))))
                grad, = t.autograd.grad(gains.sum(), z)
                close(grad, t.tensor([0., float(both[1])]))
                if label == "bad":
                    require(variance(*both, q) < variance(*grpo, q) == variance(*raw, q),
                            "negative tail")
                if label == "good":
                    require(variance(*grpo, q) < variance(*both, q), "positive tail")
    # Orthant projection has disjoint residual support. Test every 8-tuple.
    r = t.tensor(list(product((-1., 0., 1.), repeat=8)))
    a = r-r.mean(1, keepdim=True)
    b = t.stack([safe(row) for row in r])
    require((b[r <= 0] <= 0).all() and (b[r > 0] == a[r > 0]).all(), "safe")
    close((b*(a-b)).sum(1), t.zeros(len(r)))
    z = t.tensor([[1000., 0.], [.1, -1000.]], requires_grad=True)
    mask = t.tensor([[True, False], [True, True]])
    loss = band_loss(z, t.tensor([[-1.], [1.]]), mask)
    close(loss, t.tensor(.5*(1.25-(math.exp(.1)+.8)/2)+.05*(2*C*C+.01)/3))
    grad, = t.autograd.grad(loss, z)
    close(grad, t.tensor([[0., 0.], [-math.exp(.1)/4+.01/3, 0.]]))
    return out


def recipes(q):
    # Reduced interfaces. Fixed prefix and frozen surrounding blocks.
    t.manual_seed(2065)
    x = t.randn(64)
    gate = t.nn.functional.silu(t.randn(64))
    adapter = .01*t.randn(64, 2) @ t.randn(2, 64)
    glimmer = q @ (gate*x) + adapter @ (gate*x)
    close(glimmer, (q+adapter) @ (gate*x))
    w = bf(t.randn(16, 2048))
    goal = w.clone()
    pairs = page_pairs("sql_json")
    i, j = pairs[0]
    goal[i], goal[j] = 2*w[j], w[i]/2
    goal += .02*t.randn(16, 2) @ t.randn(2, 2048)
    metric = t.ones(2048)
    base, page_view = discrete(w, goal, pairs, metric)
    require((page_view[0] != t.arange(16)).sum() == 2, "controller page")
    delta, _, _ = lowrank(goal-base, metric, 2)
    views = {"inkling": (base+delta)[:, :16], "hone": q[:16, :16]}
    out = {"glimmer_norm": float(norm(glimmer))}
    for name, view in views.items():
        anchor = x[:16]
        radius = .75*norm(anchor)
        res, _ = resolver(t.randn(4, 16)/4, 4.)
        controller = view.clone().requires_grad_()
        m = res @ (controller*2.4/op(controller))
        require(norm(anchor)*op(m)/radius <= .64000001, "controller guard")
        h = anchor
        # Compare against an independently evaluated perturbed controller.
        alt = m.detach()*.99
        ref = anchor
        delta_bound = norm(anchor)*op(alt-m.detach())/2
        steps = 3 if name == "inkling" else 2
        for depth in range(1, steps+1):
            h = holo(h, anchor, m, radius)
            ref = holo(ref, anchor, alt, radius)
            require(norm(h.detach()-ref) <= delta_bound*(1-.82**depth)/.18+1e-12,
                    "composed error bound")
        logits = h[:4]
        logp = logits.log_softmax(0)
        logq = (logits.detach()+t.tensor([.05, -.05, .02, -.02])).log_softmax(0)
        adv = safe(t.tensor([-1., 0., -1., 1.]))
        loss = band_loss((logp-logq)[:, None], adv[:, None], t.ones(4, 1, dtype=t.bool))
        g, = t.autograd.grad(loss, controller)
        u = t.eye(16)
        projected = orthogonal(g, u)
        close((projected*u).sum(), t.tensor(0.))
        require(0 < norm(projected) <= norm(g)+1e-10, "gradient")
        out[name] = dict(depth=steps, loss=float(loss.detach()), grad=float(norm(projected)),
                         state=float(norm(h.detach())))
    return out


def gates():
    # Exact proposed maximum or minimum values on the original card panels.
    targets = {
        "glimmer": [("41", "1", 1), ("51", "0", 1), ("0", "0", -1)],
        "inkling": [("2.442325", "0", -1), ("1.237713", "-0.020", -1),
                    ("1.085959", "-0.010", -1)],
        "hone": [("48.1224", "-1", -1), ("69.7154", "-1", -1), ("22.583", "0", -1)]}
    case = {}
    for name, rows in targets.items():
        goal = [F(a)+F(b) for a, b, _ in rows]
        def passes(observed):
            return len(observed) == len(rows) and all(
                sign*(v-g) >= 0 for v, g, (_, _, sign) in zip(observed, goal, rows))
        require(passes(goal) and not passes(goal[:-1]), "incomplete panel")
        for i, (_, _, sign) in enumerate(rows):
            bad = goal[:]
            bad[i] -= sign*F(1, 10**6)
            require(not passes(bad), "kill threshold")
        case[name] = list(map(str, goal))
    return case


def main():
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))),
            "bare assertion")
    t.set_num_threads(1)
    t.set_num_interop_threads(1)
    t.use_deterministic_algorithms(True)
    t.set_default_dtype(t.float64)
    t.manual_seed(206)
    scores, q = quant()
    results = dict(quant=scores, loop=loops(), braid=braid(), band=band(), recipes=recipes(q), gates=gates())
    print(json.dumps(results, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
