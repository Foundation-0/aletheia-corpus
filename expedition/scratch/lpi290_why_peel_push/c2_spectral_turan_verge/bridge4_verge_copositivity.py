"""Bridge 4: exact copositivity adapter for the Verge search and firewall primitives.

For integer directions x_i and a graph G with clique number <= omega put
    K_ij = <x_i,x_j>^2,  K+_ij = max(<x_i,x_j>,0)^2,  M = (1-1/omega) K - A_G o K+.
A vector p >= 0 with p^T M p < 0 is an exact violation of the weighted rank-l spectral
Turan inequality. Search state never reaches the certificate: `verify_independent`
rebuilds everything from the payload, and `verify_terminal` is the only exit.

inputs/ holds only two Verge modules. Their four sibling imports (verge.exact,
verge.lakatos, verge.reverse_math, verge.lean_axiom_auditor) are not supplied, so the
helpers they need are replaced by the small local stand-ins below. Gate 0 and live M9 are
disabled, not emulated.
"""
from fractions import Fraction
from itertools import combinations, product
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))


def _load_verge():
    def require(cond, msg):
        if not cond:
            raise ValueError(msg)

    def di1(allowed, used):
        ok = all(set(used[g]) <= set(allowed.get(g, ())) for g in used)
        return {"admitted": ok, "verdict": "DI1_OK" if ok else "DI1_AXIOM_INFLATION"}

    def disabled(*_a, **_k):
        raise RuntimeError("Gate 0 is not available in this adapter")

    def module(name, **attrs):
        m = types.ModuleType(name)
        m.__dict__.update(attrs)
        sys.modules[name] = m
        return m

    module("verge", __path__=[])
    module("verge.exact", require=require, frac_str=lambda q: f"{q.numerator}/{q.denominator}")
    module("verge.lakatos", exact_psd_or_refute_all=disabled, run_lakatos_loop=disabled)
    module("verge.reverse_math", check_di1_per_goal=di1)
    loaded = []
    for short in ("meta_firewall", "meta_search"):
        path = os.path.join(HERE, "inputs", short + ".py")
        m = module("verge." + short, __file__=path)
        with open(path, encoding="utf-8") as f:
            exec(compile(f.read(), short + ".py", "exec"), m.__dict__)
        loaded.append(m)
    return loaded


FW, MS = _load_verge()
RULE = "EXACT_COPOSITIVE_WITNESS"


def has_clique(adj, k):
    n = len(adj)

    def go(cand, need):
        if need == 0:
            return True
        while cand:
            v = cand.bit_length() - 1
            cand &= ~(1 << v)
            if go(cand & adj[v], need - 1):
                return True
        return False

    return go((1 << n) - 1, k)


def valid_graph(adj):
    n = len(adj)
    return all(type(a) is int and 0 <= a < 1 << n and not a >> i & 1 for i, a in enumerate(adj)) and all(
        (adj[i] >> j & 1) == (adj[j] >> i & 1) for i in range(n) for j in range(i)
    )


def gram(X):
    return [[sum(a * b for a, b in zip(u, v)) for v in X] for u in X]


def matrices(adj, X, omega):
    """Integer matrices (K, A o K+, omega*M)."""
    G, R = gram(X), range(len(adj))
    K = [[G[i][j] ** 2 for j in R] for i in R]
    P = [[K[i][j] if adj[i] >> j & 1 and G[i][j] > 0 else 0 for j in R] for i in R]
    return K, P, [[(omega - 1) * K[i][j] - omega * P[i][j] for j in R] for i in R]


def form(M, p):
    s = [i for i, v in enumerate(p) if v]
    return sum(p[i] * p[j] * M[i][j] for i in s for j in s)


class CopositivityProblem:
    """Finite layer or product of nonnegative integer weights p against one (X, G, omega)."""

    def __init__(self, adj, X, omega, layer=None, levels=None):
        self.adj, self.X, self.omega = list(adj), [list(x) for x in X], omega
        self.K, self.P, self.M = matrices(adj, X, omega)
        self.layer = layer
        if levels is not None:
            self.q = (levels,) * len(adj)
        self.size = len(layer) if layer is not None else levels ** len(adj)

    def weights(self, x):
        return tuple(self.layer[x]) if type(x) is int else tuple(x)

    def evaluate(self, x):
        p = self.weights(x)
        d = form(self.K, p)
        if d == 0:
            return FW.OracleFeedback(10**9 + 1)
        v = form(self.M, p)
        return FW.OracleFeedback(0 if v < 0 else 1 + 10**9 * v // (self.omega * d))

    def certificate(self, x):
        p = self.weights(x)
        return [{"rule": RULE, "omega": self.omega, "adj": list(self.adj), "X": [list(r) for r in self.X],
                 "p": list(p), "num": form(self.P, p), "den": form(self.K, p)}]

    @staticmethod
    def verify_independent(payload):
        (s,) = payload["steps"]
        adj, X, p, w = s["adj"], s["X"], s["p"], s["omega"]
        n = len(adj)
        if type(w) is not int or w < 2 or not n == len(X) == len(p) or len({len(x) for x in X}) != 1:
            return False
        if len(X[0]) > max(w, 3) or not valid_graph(adj) or has_clique(adj, w + 1):
            return False
        if any(type(v) is not int or v < 0 for v in p) or any(type(c) is not int for x in X for c in x):
            return False
        N = D = 0
        for i, j in product(range(n), repeat=2):
            g = sum(a * b for a, b in zip(X[i], X[j]))
            t = p[i] * p[j] * g * g
            D += t
            if g > 0 and adj[i] >> j & 1:
                N += t
        return (N, D) == (s["num"], s["den"]) and w * N > (w - 1) * D


def manifest(name, kind, budget, key=None, K=None, seed=0):
    spec = None if key is None else FW.OrbitKeySpec(key, True, K)
    return FW.SearchManifest(name, kind, budget, seed, frozenset({RULE}), "violate_" + name, spec)


def twin_classes(prob):
    """Classes of indices whose transpositions are exact automorphisms of M."""
    n, M, classes = len(prob.adj), prob.M, []
    for i in range(n):
        for c in classes:
            j = c[0]
            if M[i][i] == M[j][j] and all(M[i][k] == M[j][k] for k in range(n) if k not in (i, j)):
                c.append(i)
                break
        else:
            classes.append([i])
    return classes


# omega = 3, ten vertices; omega = 4, fourteen vertices (seven doubled directions in Z^3)
W3 = ([124, 908, 619, 407, 489, 917, 917, 634, 634, 486],
      [[-1, 5, 6], [1, -4, 7], [-3, 1, 8], [-2, -1, 8], [5, 6, 3], [8, -1, 2], [2, 7, 4], [7, 4, 2], [5, -5, 5],
       [7, -4, 4]])
W4 = ([15934, 11645, 8139, 13287, 14275, 8139, 15550, 12156, 15550, 11453, 5111, 13287, 11645, 7131],
      [[5, 1, -2], [5, 3, 1], [2, -1, 5], [4, -3, -3], [5, 3, 1], [3, -5, 0], [2, -4, 3], [3, -5, 0], [4, 2, 4],
       [4, -3, -3], [4, 2, 4], [2, -4, 3], [2, -1, 5], [5, 1, -2]])


def ratio_of(receipt):
    s = receipt.payload["steps"][0]
    return Fraction(s["num"], s["den"])


def run():
    out = []

    def check(label, ok, detail):
        if ok is not True:
            raise RuntimeError("FAILED " + label + " " + str(detail))
        out.append(f"PASS {label}: {detail}")

    # 1. Gate 3 product search over p in {0,1,2,3}^10.
    prob = CopositivityProblem(*W3, 3, levels=4)
    r = MS.search(manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000), prob)
    check("omega3 product search", r.admitted and ratio_of(r) > Fraction(2, 3),
          f"{r.regime_selected} evals={r.evals_used} p={r.payload['steps'][0]['p'] if r.admitted else None} "
          f"ratio={ratio_of(r) if r.admitted else None} > 2/3")
    good = r.payload

    # 2. Gate 1 raw sweep of supports for the omega = 4 witness (it has no exact twins).
    layer = list(product((0, 1), repeat=14))
    prob4 = CopositivityProblem(*W4, 4, layer=layer)
    r4 = MS.search(manifest("omega4_n14", MS.FINITE_LAYER, len(layer)), prob4)
    check("omega4 support sweep", r4.admitted and ratio_of(r4) > Fraction(3, 4),
          f"{r4.regime_selected} layer=16384 evals={r4.evals_used} ratio={ratio_of(r4) if r4.admitted else None} > 3/4")

    # 2b. Hard orbit quotient. Three vertices of the omega = 3 witness are cloned, so the
    # clone swaps are automorphisms of M; twin_classes checks that exactly before use.
    src = list(range(10)) + [0, 1, 2]
    adjc = [sum(1 << j for j in range(13) if W3[0][src[i]] >> src[j] & 1) for i in range(13)]
    layc = list(product((0, 1), repeat=13))
    probc = CopositivityProblem(adjc, [W3[1][v] for v in src], 3, layer=layc)
    cl = twin_classes(probc)
    check("clone automorphisms", sorted(map(len, cl)) == [1] * 7 + [2] * 3, "three exact transpositions fix M")
    mc = manifest("omega3_clones", MS.FINITE_LAYER, 4096,
                  lambda i: tuple(sum(layc[i][v] for v in c) for c in cl), 3456)
    rc = MS.search(mc, probc)
    check("omega3 orbit quotient", rc.admitted and rc.regime_selected == "GATE1_HARD_ORBIT" and not rc.flags,
          f"{rc.regime_selected} raw=8192 orbits=3456 evals={rc.evals_used} "
          f"ratio={ratio_of(rc) if rc.admitted else None} > 2/3")

    # 3. Rank 2, omega = 2: the 5-cycle, every p in {0,1,2}^5, on several planar fans.
    c5 = [18, 5, 10, 20, 9]
    lay5 = list(product(range(3), repeat=5))
    fans = [[[1, 0], [1, 1], [0, 1], [-1, 1], [1, -1]], [[4, 0], [3, 1], [2, 2], [1, 3], [0, 4]],
            [[5, 0], [2, 5], [-4, 3], [-4, -3], [2, -5]], [[3, 1], [3, 2], [1, 1], [2, 3], [1, 3]],
            [[1, 0]] * 5, [[7, 1], [5, 5], [1, 7], [6, 3], [3, 6]]]
    best, total = Fraction(0), 0
    for t, X in enumerate(fans):
        q = CopositivityProblem(c5, X, 2, layer=lay5)
        rr = MS.search(manifest(f"rank2_{t}", MS.FINITE_LAYER, len(lay5)), q)
        if rr.admitted or rr.evals_used != len(lay5):
            raise RuntimeError("FAILED rank 2 control")
        total += rr.evals_used
        best = max([best] + [Fraction(form(q.P, p), form(q.K, p)) for p in lay5 if form(q.K, p)])
    check("rank2 omega2 control", best <= Fraction(1, 2), f"{total} exact evaluations, max ratio={best}, none admitted")

    # 4. PSD is the wrong test: copositive M with a mixed-sign negative direction.
    _, _, M = matrices([2, 1, 0], [[1, 0]] * 3, 2)
    check("PSD relaxation false alarm", form(M, (1, 1, -1)) < 0 and min(form(M, p) for p in product(range(5), repeat=3)) >= 0
          and M == [[1, -1, 1], [-1, 1, 1], [1, 1, 1]],
          "2M(p)=(p1-p2)^2+p3^2+2p3(p1+p2) >= 0 on p>=0, but 2M(1,1,-1)=-3")

    # 5. Firewall tampers.
    man = manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000)

    def verdict(mutate):
        import copy
        bad = copy.deepcopy(good)
        mutate(bad["steps"][0])
        return FW.verify_terminal(man, prob, bad).verdict

    check("firewall accepts original", FW.verify_terminal(man, prob, good).verdict == "ADMITTED", "ADMITTED")

    def k4(s):
        s.update(adj=[14, 13, 11, 7], X=[[1, 0, 0]] * 4, p=[1] * 4, num=12, den=16)

    def extra_edge(s):
        for i, j in combinations(range(10), 2):
            if not s["adj"][i] >> j & 1:
                b = list(s["adj"])
                b[i] |= 1 << j
                b[j] |= 1 << i
                if has_clique(b, 4):
                    q = CopositivityProblem(b, s["X"], 3, levels=4)
                    s.update(adj=b, num=form(q.P, s["p"]), den=form(q.K, s["p"]))
                    return
    replay = "REJECTED:EXACT_REPLAY_FAILED"
    for name, fn, want in (
        ("K4 with ratio 3/4", k4, replay),
        ("added edge creating K4, ratio recomputed", extra_edge, replay),
        ("numerator off by one", lambda s: s.update(num=s["num"] + 1), replay),
        ("negative weight", lambda s: s["p"].__setitem__(0, -1), replay),
        ("float weight", lambda s: s["p"].__setitem__(0, 1.0), "REJECTED:NON_EXACT_PAYLOAD"),
        ("undeclared rule", lambda s: s.update(rule="FLOAT_EIGENVALUES"), "REJECTED:DI1_AXIOM_INFLATION"),
    ):
        got = verdict(fn)
        check("tamper " + name, got == want, got)
    return out


if __name__ == "__main__":
    print("\n".join(run()))
