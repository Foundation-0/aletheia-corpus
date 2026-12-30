"""verify_cloud_u7.py -- run with Python 3.10+ and NumPy."""
import ast
import heapq
import inspect
import sys
import numpy as np
import tri_arch_deconv_graph_csp1 as a

L, N = 512, 18
rho, q = a.RHO, a.Q
I = np.eye(4)
H = np.array([I, I[[1, 0, 3, 2]]*np.array([-1, 1, -1, 1])[:, None],
              I[[2, 3, 0, 1]]*np.array([-1, 1, 1, -1])[:, None],
              I[[3, 2, 1, 0]]*np.array([-1, -1, 1, 1])[:, None]])
T = H.sum(0)/2


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def oracle(edges, s, t):
    adj = [[] for _ in range(N)]
    weak = [set() for _ in range(N)]
    for (i, j), w in edges.items():
        adj[i].append((j, w))
        weak[i].add(j)
        weak[j].add(i)
    todo, seen = [s], {s}
    while todo:
        for j in weak[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    queue, done = [(0, s)], {}
    while queue:
        cost, i = heapq.heappop(queue)
        if i not in done:
            done[i] = cost
            for j, w in adj[i]:
                heapq.heappush(queue, (cost+w, j))
    return done.get(t), t in seen


def sample(rng):
    letters = np.array([rng.permutation(5) for _ in range(L)])
    p = list(range(5))
    edges = {}
    states, events, truth, x, frames = [], [], [], [], []
    prev = np.zeros(4)
    for perm in letters:
        p = [int(perm[i]) for i in p]
        states.append(p)
        if len(edges) >= 30 or (len(edges) >= 12 and rng.random() < .49):
            u, v = list(edges)[int(rng.integers(len(edges)))]
            del edges[u, v]
            w = 0
        else:
            u, v = map(int, rng.choice(N, 2, replace=False))
            w = int(rng.integers(1, 10))
            edges[u, v] = w
        s, t = map(int, rng.choice(N, 2, replace=False))
        events.append((u, v, w, s, t))
        d, weak = oracle(edges, s, t)
        truth.append((d, weak))
        frames.append(H[(p[0]+2*p[1]+(-1 if d is None else d)) % 4])
        prev = rho*T @ prev + np.sqrt(q)*rng.normal(size=4)
        x.append(prev)
    x, frames = np.array(x), np.array(frames)
    sd = rng.permutation(np.tile([.12, 1.25], L//2))
    delta = .48
    r = sd**2 + delta**2/12
    clean = np.einsum("tij,tj->ti", frames, x)
    y = clean + sd[:, None]*rng.normal(size=x.shape)
    u = delta*(rng.random(x.shape)-.5)
    y = delta*np.rint((y+u)/delta)-u
    z = np.einsum("tji,tj->ti", frames, y)
    return letters, events, np.array(states), truth, x, y, r, z


def serial(z, r):
    m, P = np.zeros(4), np.zeros((4, 4))
    out, var = [], []
    for v, noise in zip(z, r):
        m = rho*T @ m
        P = rho**2*T @ P @ T.T + q*I
        K = np.linalg.solve(P+noise*I, P)
        m = m + K @ (v-m)
        P = (I-K) @ P
        out.append(m)
        var.append(P[0, 0])
    return np.array(out), np.array(var)


def controls(z, r, beta):
    lag = np.arange(L)[:, None] - np.arange(L)
    power = rho**np.maximum(lag, 0)
    rot = np.array([np.linalg.matrix_power(T, i) for i in range(L)])
    aligned = np.einsum("tji,tj->ti", rot, z)

    def output(w):
        return np.einsum("tij,tj->ti", rot, (w*power) @ aligned)

    def score(w):
        tail = np.cumsum(w[:, ::-1], 1)[:, ::-1]
        risk = np.sum(power**2 * (w*w*r + q*(1-tail)**2)*(lag >= 0), 1)
        return output(w), risk.mean()

    p = 0.
    for _ in range(L):
        pred = rho**2*p + q
        k = pred/(pred+r.mean())
        p = (1-k)*pred
    ema = np.tril(k*(1-k)**np.maximum(lag, 0))
    att = np.tril(np.exp(-lag/2)/r)
    att /= att.sum(1, keepdims=True)
    c = np.cumsum(np.log1p(-beta))
    w = np.tril(beta*np.exp(c[:, None]-c[None, :]))
    check(np.max(abs(w.sum(1)+np.exp(c)-1)) < 1e-12, "mass")
    logits = np.where(lag >= 0, aligned @ aligned.T/2 - lag/2 - np.log(r), -np.inf)
    dot = np.exp(logits-logits.max(1, keepdims=True))
    dot /= dot.sum(1, keepdims=True)
    return score(ema), score(att), score(w), output(dot)


def growth(z, beta, m, x, answers):
    # Two identical new branches, each with one head and one graph read.
    slots = [{i: bit for i, bit in enumerate(answers)} for _ in range(2)]

    def branch(slot, t, g):
        reads = np.array([slot[i] for i in range(L)])
        A = (np.exp(t)*rho*(1-beta))[:, None]*a.U
        h = a.prefix(a.affine, A, beta[:, None]*z)[1]
        v = 1/(1+np.exp(-g))
        out = h[:, 0] + v*reads
        dh = a.prefix(a.affine, A, a.mul(A, np.vstack((np.zeros(4), h[:-1]))))[1]
        return out, np.array([dh[:, 0], v*(1-v)*reads])

    def loss(w):
        plus, J = branch(slots[0], *w[:2])
        minus, K = branch(slots[1], *w[2:])
        err = (m[:, 0]+(plus-minus))-x[:, 0]
        return np.mean(err**2)/2, np.vstack((J, -K)) @ err/L

    w = np.zeros(4)
    old = np.mean((m[:, 0]-x[:, 0])**2)/2
    birth, grad = loss(w)
    D = 1e-5*np.eye(4)
    fd = np.array([(loss(d)[0]-loss(-d)[0])/2e-5 for d in D])
    check(birth == old and np.min(abs(grad)) > 1e-9, "birth")
    check(np.max(abs(fd-grad)) < 1e-8, "gradient")
    check(loss(w-.01*grad)[0] < birth, "step")
    single = branch(slots[0], 0., 0.)[0]
    shock = np.mean((m[:, 0]+single-x[:, 0])**2)/2-old
    check(abs(shock) > 1e-5, "uncancelled birth")
    return birth-old, grad[:2], shock


def extras(rng):
    A, B = rng.normal(size=(2, 1025, 4))
    A /= np.linalg.norm(A, axis=1, keepdims=True)
    A[1::2] *= .997
    a1, b1 = a.prefix(a.affine, A, B)
    v, h = I[0], np.zeros(4)
    err = 0.
    for i, (u, b) in enumerate(zip(A, B)):
        mat = np.einsum("i,ijk->jk", u, H)
        v, h = mat @ v, mat @ h + b
        err = max(err, abs(v-a1[i]).max(), abs(h-b1[i]).max())
    check(err < 1e-12, "noncommuting scan")
    for _ in range(64):
        x, y = (int.from_bytes(rng.bytes(16), "little") for j in range(2))
        check(a.add_bits(x, y, 128) == x+y, "carry")
        check(a.horner([x, 3, y], 11, 97) == (121*x+33+y) % 97, "mod")
    check(a.add_bits(2**128-1, 1, 128) == 2**128, "full carry")
    check(a.same_poly([0, 1, 2], [1, 2]) and
          not a.same_poly([1, 0], [0]), "polynomial")
    logits = np.array([0., 1.])
    hard, grad = a.route(logits, I[:2], I[0])
    check(np.array_equal(hard, I[1]) and abs(grad[0]-np.e/(1+np.e)**2) < 1e-14,
          "surrogate")
    return err


def dynamic(rng, letters):
    # Each layer has one outgoing edge per wire.
    perm = letters.copy()
    costs = rng.integers(1, 10, perm.shape)

    def layer(i):
        w = np.full((5, 5), np.inf, dtype=object)
        w[np.arange(5), perm[i]] = costs[i].tolist()
        return w

    tree = a.PathTree([layer(i) for i in range(L)])
    tested = 0
    for i in rng.permutation(L):
        perm[i] = rng.permutation(5)
        costs[i] = rng.integers(1, 10, 5)
        row = tree.replace(int(i), layer(i))[0]
        j, d = 0, 0
        for p, c in zip(perm, costs):
            d += int(c[j])
            j = p[j]
        check(row[j] == d and sum(row != np.inf) == 1, "dynamic min-plus")
        tested += 1
    return tested


def trial(seed):
    rng = np.random.default_rng(seed)
    letters, events, states, truth, x, y, r, ref = sample(rng)
    p, ans, z, m, var = a.run(N, letters, events, y, r)
    def counts(result):
        pairs = list(zip(result, truth, strict=True))
        return (sum((d is None) == (e is None) for (d, _), (e, _) in pairs),
                sum(d == e for (d, _), (e, _) in pairs),
                sum(b == c for (_, b), (_, c) in pairs))

    group = np.all(p == states, 1).sum()
    conn, path, weak = counts(ans)
    check(group == conn == path == weak == L, "exact tasks")
    check(np.array_equal(z, ref), "unmix")
    directed = np.array([d is not None for d, _ in ans])
    check(50 < directed.sum() < L-50 and sum(e[2] == 0 for e in events) > 100,
          "coverage")
    m0, v0 = serial(ref, r)
    beta = var/r
    A = (rho*(1-beta))[:, None]*a.U
    h = a.prefix(a.affine, A, beta[:, None]*z)[1]
    (ema, re), (att, ra), (equal, rk), dot = controls(z, r, beta)
    diff = max(abs(m-m0).max(), abs(var-v0).max(), abs(m-h).max(),
               abs(m-equal).max(), abs(rk-var.mean()))
    check(diff < 1e-12 and np.all((beta > 0) & (beta < 1)), "observer")
    badp, _, _, pm, _ = a.run(N, letters, events, y, r, reverse=True)
    _, badg, _, gm, _ = a.run(N, letters, events, y, r, shift=1)
    _, _, _, rm, _ = a.run(N, letters, events, y, r[::-1])
    hits = np.all(badp == states, 1).sum()
    reach, dist, _ = counts(badg)
    check(hits < L//10 and dist <= reach < .9*L, "routing nulls")
    mse = lambda v: np.mean((x-v)**2)
    db = lambda v: 10*np.log10(v)
    base = mse(m)
    gains = [db(mse(v)/base) for v in (z, ema, att, dot, pm, gm, rm)]
    check(np.all(np.isfinite(gains)) and min(gains) > 0, "SNR")
    check(abs(base/rk-1) < .25 and rk < min(re, ra), "risk")
    jump, grad, shock = growth(z, beta, m, x, directed.astype(float))
    err = extras(rng)
    tested = dynamic(rng, letters)
    check(tested == L, "tree count")
    print(f"seed={seed} S5={group}/{L} reach={conn}/{L} dist={path}/{L} "
          f"weak={weak}/{L} tree={tested}/{L} "
          f"reachable={directed.sum()} nullHits={hits},{reach},{dist}")
    print(f"scan={err:.3e} observer={diff:.3e} jump={jump:.1f} "
          f"grad={grad[0]:+.6e},{grad[1]:+.6e} step=down singleJump={shock:.6f}")
    print(f"mse={base:.6f} risk={rk:.6f} SNR={db(np.mean(x*x)/base):.3f} "
          f"expectedGain={db(re/rk):.3f},{db(ra/rk):.3f}")
    print("gain(raw,EMA,att,dot,order,slots,noise)=" +
          ",".join(f"{g:.3f}" for g in gains) + " PASS")


if __name__ == "__main__":
    for mod in (a, sys.modules[__name__]):
        tree = ast.parse(inspect.getsource(mod))
        check(not any(isinstance(v, ast.Assert) for v in ast.walk(tree)), "assert")
    print("Python", sys.version.split()[0], "NumPy", np.__version__, "asserts=0")
    for seed in (17, 29, 43):
        trial(seed)
    print("R4 3/3 PASS")
