"""Deterministic CPU-only synthetic channels. Run with Python 3.12+."""
import math
from fractions import Fraction as F
from random import Random
from math import exp, log, sqrt, sumprod as dot

D = 32
N = 1024
DEV = 384
TEST = 1536
I = [[float(i == j) for j in range(D)] for i in range(D)]


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def tr(a):
    return list(zip(*a, strict=True))


def mul(a, b):
    cols = tr(b)
    return [[dot(x, y) for y in cols] for x in a]


def add(a, b, scale=1):
    return [[x + scale*y for x, y in zip(s, t)] for s, t in zip(a, b)]


def center(a):
    mu = [math.fsum(c)/len(a) for c in tr(a)]
    return add(a, [mu]*len(a), -1), mu


def chol(a):
    l = [[0.]*D for _ in I]
    for i, row in enumerate(l):
        for j in range(i+1):
            z = a[i][j] - dot(row, l[j])
            row[j] = sqrt(z) if i == j else z/l[j][j]
    return l


def solve(l, b):
    """L^-1 B"""
    def column(y):
        x = [0.]*D
        for i, row in enumerate(l):
            x[i] = (y[i] - dot(row, x))/row[i]
        return x
    return tr([column(c) for c in tr(b)])


def eigen(a):
    """Symmetric Jacobi rotations. Return descending eigenvalues and row vectors."""
    b, q = [list(r) for r in a], [r[:] for r in I]
    for _ in range(60):
        off = 0.
        for i in range(D):
            for j in range(i):
                x = b[i][j]
                off = max(off, abs(x))
                if abs(x) < 1e-12:
                    continue
                tau = (b[j][j]-b[i][i])/(2*x)
                t = math.copysign(1, tau)/(abs(tau)+math.hypot(1, tau))
                c = 1/sqrt(1+t*t)
                s = c*t
                b[i][i] -= t*x
                b[j][j] += t*x
                b[i][j] = b[j][i] = 0.
                for k in range(D):
                    if k != i and k != j:
                        u, v = b[k][i], b[k][j]
                        b[k][i] = b[i][k] = c*u-s*v
                        b[k][j] = b[j][k] = s*u+c*v
                    u, v = q[i][k], q[j][k]
                    q[i][k], q[j][k] = c*u-s*v, s*u+c*v
        if off < 1e-11:
            break
    check(off < 1e-10, "Jacobi convergence")
    order = sorted(range(D), key=lambda k: -b[k][k])
    return [b[k][k] for k in order], [q[k] for k in order]


def norm(a):
    return sqrt(sum(dot(x, x) for x in a))


def fit(clean, raw, rng):
    x, mx = center(clean)
    y, my = center(raw)
    err = add(x, y, -1)
    bias = add([mx], [my], -1)[0]
    # Row observations. L L' = Y'Y + lambda I in unnormalized units.
    gram = mul(tr(y), y)
    a = add(gram, I, .002*sum(gram[i][i] for i in range(D))/D)
    l = chol(a)
    il = solve(l, I)
    rhs = mul(tr(y), x)
    w = mul(tr(il), mul(il, rhs))
    # An independent signed change of measurement basis must commute with ridge.
    perm = list(reversed(I))
    perm[3] = [-z for z in perm[3]]
    rot = mul(tr(perm), mul(a, perm))
    inv = solve(chol(rot), I)
    other = mul(perm, mul(tr(inv), mul(inv, mul(tr(perm), rhs))))
    check(norm(add(w, other, -1)) < 1e-9, "basis equivariance")
    check(norm(add(mul(a, w), rhs, -1)) < 1e-10*norm(rhs), "normal equations")
    # Reduced rank regression on the residual, including a free mean.
    b = mul(il, mul(tr(y), err))
    vals, u = eigen(mul(tr(b), b))
    maps = {"dark": (I, bias), "wiener": (w, bias)}
    for r in (4, 8, 16):
        p = mul(tr(u[:r]), u[:r])
        delta = mul(tr(il), mul(b, p))
        residual = add(b, mul(tr(l), delta), -1)
        check(abs(norm(residual)**2-sum(vals[r:])) < 1e-7, "rank optimum")
        maps[f"r{r}"] = (add(I, delta), bias)
        if r == 8:
            # Orthogonal signed permutations preserve spectrum, rank and norm.
            perm = rng.sample(range(D), D)
            flip = [rng.choice((-1, 1)) for _ in I]
            fake = [[row[j]*flip[j] for j in perm] for row in delta]
            check(abs(norm(fake)-norm(delta)) < 1e-12, "matched norm")
            maps["null8"] = (add(I, fake), bias)
            maps["shuffle"] = (I, [bias[j]*flip[j] for j in perm])
    cov = mul(tr(err), err)
    ev, v = eigen(cov)
    # Blind symmetric inverse square root, normalized to unit RMS gain.
    scale = sqrt(D/sum(1/z for z in ev))
    white = mul(tr(v), [[a*scale/sqrt(z) for a in row] for row, z in zip(v, ev)])
    maps["white"] = (white, bias)
    print("residual_kappa %.6f" % (ev[0]/ev[-1]))
    return maps, my


def soft(z):
    m = max(z)
    a = [exp(v-m) for v in z]
    total = sum(a)
    return [v/total for v in a]


def had(x):
    v = x[:]
    step = 1
    while step < D:
        for j in range(D):
            if not j & step:
                a, b = v[j], v[j+step]
                v[j], v[j+step] = a+b, a-b
        step *= 2
    return [a/sqrt(D) for a in v]


def quant(w, scale):
    out = []
    for row in w:
        z = had([a*b for a, b in zip(row, scale)])
        step = max(map(abs, z))/7.5
        codes = [max(0, min(15, round(a/step+7.5))) for a in z]
        out.append([a/b for a, b in zip(had([(c-7.5)*step for c in codes]), scale)])
    return out


def loss(z, y, beta):
    m = max(z)
    return log(sum(exp(beta*(v-m)) for v in z)) + beta*(m-z[y])


def metrics(zs, ref, labels, tail):
    lo, hi = .25, 4.
    for _ in range(22):
        mid = (lo+hi)/2
        slope = sum(dot(z, soft([mid*a for a in z]))-z[y] for z, y in zip(zs[:DEV], labels))
        if slope > 0:
            hi = mid
        else:
            lo = mid
    total = [0.]*5
    for i in range(DEV, len(zs)):
        z, t, y = zs[i], ref[i], labels[i]
        raw = loss(z, y, 1.)
        kl = loss(z, 0, 1.)-loss(t, 0, 1.) + z[0]-t[0] + dot(soft(t), [a-b for a, b in zip(t, z)])
        total[0] += kl
        total[1] += z.index(max(z)) == t.index(max(t))
        total[2] += raw
        total[3] += loss(z, y, (lo+hi)/2)
        total[4] += raw if i in tail else 0
    k, acc, n, f, h = total
    return k/TEST, 100*acc/TEST, exp(n/TEST), exp(f/TEST), h/len(tail)


def run(kind, seed):
    rng = Random(seed)

    def normal():
        return [rng.gauss(0, 1) for _ in I]

    def features():
        a = normal()
        shock = rng.gauss(0, 1) * (5 if rng.random() < .04 else 1)
        for j in range(6):
            a[j] = (a[j]+shock)*(.9 if j > 1 else 2.)
        if kind == "mlp":
            return [v/(1+exp(-v)) for v in a]
        return a

    def sample():
        if kind != "attention":
            return features(), 0.
        q = normal()
        keys = [normal() for _ in range(6)]
        scores = [dot(q, k)/sqrt(D) for k in keys]
        scores[0] += 1.4
        prob = soft(scores)
        values = [features() for _ in keys]
        return [1.6*dot(prob, c) for c in tr(values)], prob[0]

    w = [[v*.19 for v in normal()] for _ in I]
    data = [sample() for _ in range(N+DEV+TEST)]
    inputs = [x for x, _ in data]
    rms = [sqrt(dot(c, c)/N) for c in tr(inputs[:N])]
    signs = [rng.choice((-1, 1)) for _ in I]
    wr = quant(w, signs)
    wd = quant(w, [s*v**.75 for s, v in zip(signs, rms)])
    pattern = normal()
    color = normal()
    noise = []
    for _, mass in data:
        g = rng.gauss(0, .085)
        noise.append([.04*z + g*c + (.14+.36*mass)*b for z, c, b in zip(normal(), color, pattern)])
    clean = mul(inputs, tr(w))
    raw = add(mul(inputs, tr(wr)), noise)
    diag = add(mul(inputs, tr(wd)), noise)
    ref = clean[N:]
    labels = [rng.choices(range(D), soft(t))[0] for t in ref]
    tail = set(sorted(range(DEV, len(ref)), key=lambda i: -loss(ref[i], labels[i], 1.))[:77])
    print(kind, seed)
    maps, my = fit(clean[:N], raw[:N], rng)
    methods = {"raw":raw[N:], "rms":diag[N:]}
    for key, (m, offset) in maps.items():
        shift = add([my], [offset])[0]
        methods[key] = add(mul(add(raw[N:], [my]*len(ref), -1), m), [shift]*len(ref))
    scores = {}
    for key, z in methods.items():
        scores[key] = metrics(z, ref, labels, tail)
        print("%-8s" % key, " ".join("%.6f" % v for v in scores[key]))
    return scores


def tail_witness():
    # 200 common records and one rare record. The same proportions in a
    # separate calibration split give the RMS ratio and temperature fit.
    teacher = [-.05, .29*.8]
    w = [[1, .29] + [0.]*(D-2)]

    def ce(z, p):
        return math.log1p(exp(z)) - p*z

    def kl(t, z):
        p = 1/(1+exp(-t))
        return ce(z, p)-ce(t, p)

    rows = []
    for name, d in (("raw", 1.), ("rms", (.4/sqrt(200))**.75)):
        a, b = quant(w, [1., d]+[1.]*(D-2))[0][:2]
        common, rare = 2*a-2.05, .8*b

        def risk(beta):
            return (200*ce(common*beta, .49) + ce(rare*beta, 1))/201

        divergence = (200*kl(teacher[0], common)+kl(teacher[1], rare))/201
        hits = 200*(common <= 0) + (rare > 0)
        fitted = min(risk(i/100) for i in range(25, 401))
        rows.append((divergence, hits, exp(risk(1)), exp(fitted), ce(rare, 1)))
        print("rare", name, " ".join("%.9f" % v for v in rows[-1]))
    raw, rms = rows
    check(raw[0] > rms[0] and all(a < b for a, b in zip(raw[1:], rms[1:])), "rare tradeoff")


def exact():
    # Independent two-point signal and noise, exact rational scalar risk.
    a = F(1, 2)
    for s in (1, 3, 9):
        risk = lambda g: (1-g)**2*s + g*g
        best = F(s, s+1)
        change = risk(a)-risk(F(1))
        check(change == F(s-3, 4) and risk(best) <= min(1, risk(a)), "SNR boundary")
        print("snr", s, "blind_minus_raw", change, "wiener_risk", risk(best))
    for rho in (F(1, 4), F(1, 2), F(3, 4)):
        delta = 1-2*rho
        check(1-rho*rho <= min(1, 1+delta), "pilot regression")
        print("rho", rho, "unit_pilot_minus_raw", delta, "optimal_risk", 1-rho*rho)


if __name__ == "__main__":
    exact()
    tail_witness()
    print("arm KL top1_pct raw_ppl fitted_ppl teacher_tail_nll")
    runs = [run(("linear", "mlp", "attention")[i % 3], i) for i in range(411, 420)]
    for arm in ("dark", "wiener", "r4", "r8", "r16", "white"):
        wins = sum(all(s[arm][j] < min(s["raw"][j], s["rms"][j])
                       for j in (0, 2, 3)) for s in runs)
        print("joint_wins", arm, wins, "of", len(runs))
    check(all(s["r8"][0] < s["null8"][0] for s in runs), "rank null")
    check(all(s["dark"][0] < s["shuffle"][0] for s in runs), "offset null")
