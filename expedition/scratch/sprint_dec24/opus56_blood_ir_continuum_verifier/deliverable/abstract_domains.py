"""Exact-rational abstract domains and the fixed-point solver of blood-continuum-ai.

1. Interval domain        [lo, hi] over Q with +/-infinity
2. Affine/zonotope domain c + sum a_i e_i, e_i in [-1, 1], exact rational coefficients
3. Lyapunov/barrier domain: slope vectors S with f(x) - f(y) = S (x - y), feeding matrix
   inequalities, Nagumo face conditions and sign/range claims

Block entry states are {x : W x in box} for a fixed invertible rational W. The solver's own answer
is never trusted: it is re-checked here, exported, and checked again by check_certificate.py.
`num=float` gives the naive floating-point comparison column of the benchmark table (NOT sound).
"""
import heapq
from fractions import Fraction as Q
from itertools import combinations, product

from blood_continuum_ir import (INF, IRInvalid, ProofInvalid, enc, enc_mat, identity, inverse, rpo,
                                rational, verify_structure)

TOP = (-INF, INF)


# ---------------------------------------------------------------- 1. intervals
def e_add(a, b):
    if a in (INF, -INF):
        return a
    return b if b in (INF, -INF) else a + b


def e_mul(a, b):
    if a == 0 or b == 0:
        return a * 0 if a not in (INF, -INF) else b * 0
    if a in (INF, -INF) or b in (INF, -INF):
        return INF if (a > 0) == (b > 0) else -INF
    return a * b


def iv_add(a, b): return (e_add(a[0], b[0]), e_add(a[1], b[1]))
def iv_neg(a): return (-a[1], -a[0])


def iv_mul(a, b):
    c = [e_mul(p, q) for p in a for q in b]
    return (min(c), max(c))


def iv_sq(a):
    lo, hi = iv_mul(a, a)
    return (max(lo, 0), hi) if a[0] < 0 < a[1] else tuple(sorted((e_mul(a[0], a[0]), e_mul(a[1], a[1]))))


def iv_inv(a, one):
    if a[0] <= 0 <= a[1]:
        raise ProofInvalid(f"denominator range [{enc(a[0])}, {enc(a[1])}] contains 0")
    unit = rational(one) if type(one) is not float else one
    return tuple(unit * 0 if v in (INF, -INF) else unit / v for v in (a[1], a[0]))


def iv_join(a, b): return (min(a[0], b[0]), max(a[1], b[1]))
def iv_meet(a, b): return (max(a[0], b[0]), min(a[1], b[1]))
def iv_leq(a, b): return b[0] <= a[0] and a[1] <= b[1]


def round_out(v, grid):
    """Outward rounding to the dyadic grid 2^-grid; exact values already on a coarser grid stay."""
    lo, hi = v
    m = 1 << grid
    if lo not in (INF, -INF) and lo.denominator > m:
        lo = Q((lo.numerator * m) // lo.denominator, m)
    if hi not in (INF, -INF) and hi.denominator > m:
        hi = Q(-((-hi.numerator * m) // hi.denominator), m)
    return (lo, hi)


# ---------------------------------------------------------------- 2. affine forms, reduced product
class Dom:
    """Values are pairs (interval, affine form or None), the reduced product of domains 1 and 2."""

    def __init__(self, affine=True, num=Q):
        self.affine, self.num, self.syms = affine, num, 0

    def fresh(self):
        self.syms += 1
        return self.syms

    @staticmethod
    def rng(af):
        r = sum(abs(v) for v in af[1].values())
        return (af[0] - r, af[0] + r)

    def mk(self, iv, af):
        if self.num is Q:                                  # a leaked float would void every proof
            for v in iv if af is None else (*iv, af[0], *af[1].values()):
                if type(v) is float and v not in (INF, -INF):
                    raise TypeError("float in the exact domain")
        if af is None or not self.affine:
            return (iv, None)
        return (iv_meet(iv, self.rng(af)), af)

    def const(self, v):
        v = rational(v) if self.num is Q else self.num(v if type(v) is float else rational(v))
        return ((v, v), (v, {}) if self.affine else None)

    def span(self, lo, hi):
        """An unknown in [lo, hi], with its own noise symbol."""
        if self.num is Q:
            lo = -INF if lo == -INF else rational(lo)
            hi = INF if hi == INF else rational(hi)
        if lo > hi:
            raise ProofInvalid("empty interval")
        if lo == hi:
            return self.const(lo)
        if not self.affine or -INF == lo or hi == INF:
            return ((lo, hi), None)
        return ((lo, hi), ((lo + hi) / 2, {self.fresh(): (hi - lo) / 2}))

    def neg(self, a):
        return (iv_neg(a[0]), a[1] and (-a[1][0], {k: -v for k, v in a[1][1].items()}))

    def add(self, a, b):
        af = None
        if a[1] and b[1]:
            t = dict(a[1][1])
            for k, v in b[1][1].items():
                t[k] = t.get(k, 0) + v
            af = (a[1][0] + b[1][0], {k: v for k, v in t.items() if v != 0})
        return self.mk(iv_add(a[0], b[0]), af)

    def sub(self, a, b): return self.add(a, self.neg(b))

    def mul(self, a, b, same=False):
        iv, af = (iv_sq(a[0]) if same else iv_mul(a[0], b[0])), None
        if a[1] and b[1]:
            (a0, s), (b0, t) = a[1], b[1]
            lin = {k: a0 * t.get(k, 0) + b0 * s.get(k, 0) for k in [*s, *(k for k in t if k not in s)]}
            diag = [s[k] * t[k] for k in s if k in t]                      # e_i^2 in [0, 1]
            up = sum((d for d in diag if d > 0), self.num(0))              # typed zero: 0 / 2 is a float
            dn = sum((d for d in diag if d < 0), self.num(0))
            rad = (up - dn) / 2
            if s and t:
                rad += sum(abs(s.get(i, 0) * t.get(j, 0) + s.get(j, 0) * t.get(i, 0))
                           for i, j in combinations(lin, 2))              # e_i e_j in [-1, 1]
            if rad != 0:
                lin[self.fresh()] = rad
            af = (a0 * b0 + (up + dn) / 2, {k: v for k, v in lin.items() if v != 0})
        return self.mk(iv, af)

    def inv(self, a):
        lo, hi = a[0]
        iv, af = iv_inv(a[0], self.num(1)), None
        if a[1] and lo > -INF and hi < INF:
            p = -1 / max(lo * lo, hi * hi)                 # 1/x - p x is monotone on [lo, hi]
            g = sorted((1 / lo - p * lo, 1 / hi - p * hi))
            t = {k: p * v for k, v in a[1][1].items()}
            if g[0] != g[1]:
                t[self.fresh()] = (g[1] - g[0]) / 2
            af = (p * a[1][0] + (g[0] + g[1]) / 2, t)
        return self.mk(iv, af)

    def div(self, a, b): return self.mul(a, self.inv(b))

    def dot(self, row, vals):
        if len(row) != len(vals):
            raise ProofInvalid("linear form dimension mismatch")
        out = self.const(0)
        for c, v in zip(row, vals):
            if c != 0:
                out = self.add(out, v if c == 1 else self.mul(self.const(c), v))
        return out

    def op(self, name, args, vals):
        if name == "mul":
            return self.mul(*vals, same=args[0] == args[1])
        return getattr(self, name)(*vals)

    def assume_le(self, a, b, strict, live):
        """Refine `live` values by a <= b (closure of a < b). None means the guard is infeasible."""
        d = self.sub(a, b)
        if d[0][0] > 0 or (strict and d[0][0] >= 0):
            return None
        sub = {}
        if d[1]:
            low = self.rng(d[1])[0]
            for k, c in d[1][1].items():                   # c e_k <= -(c0 - sum_{j != k} |c_j|)
                lo, hi = (-1, min(1, -low / c - 1)) if c > 0 else (max(-1, 1 - low / c), 1)
                if (lo, hi) != (-1, 1):
                    sub[k] = (self.num(lo + hi) / 2, self.num(hi - lo) / 2)
        out = []
        for v in live:
            iv, af = v
            if v is a:
                iv = (iv[0], min(iv[1], b[0][1]))
            if v is b:
                iv = (max(iv[0], a[0][0]), iv[1])
            if af:
                c0, t = af[0], {}
                for k, c in af[1].items():
                    mid, rad = sub.get(k, (0, 1))
                    c0 += c * mid
                    if rad != 0:
                        t[k] = c * rad
                af = (c0, t)
            out.append(self.mk(iv, af))
        return None if any(v[0][0] > v[0][1] for v in out) else out


# ---------------------------------------------------------------- block transfer and slopes (domain 3)
def eval_block(dom, block, xs):
    env = {p: v for (p, _), v in zip(block.params, xs)}
    for inst in block.insts:
        dst, op, args = inst[0], inst[1], inst[2:]
        if op == "const":
            env[dst] = dom.const(args[0])
        elif op == "input":
            env[dst] = dom.span(dom.num(rational(args[0])), dom.num(rational(args[1])))
        elif op in ("le", "lt"):
            env[dst] = (env[args[0]], env[args[1]], op == "lt")
        else:
            env[dst] = dom.op(op, args, [env[a] for a in args])
    return env


def eval_slopes(dom, block, ex, ey):
    """slope[r] = S with r(x) - r(y) = S (x - y). With ey = ex these are the partial derivatives.

    None marks a register with no slope (an `input`); it is absorbed only by an exact zero factor."""
    n = len(block.params)
    out = {p: [dom.const(int(i == j)) for j in range(n)] for i, (p, _) in enumerate(block.params)}
    zero = [dom.const(0)] * n

    def scale(v, s): return s and [dom.mul(v, c) for c in s]
    for inst in block.insts:
        dst, op, args = inst[0], inst[1], inst[2:]
        if op in ("const", "input", "le", "lt"):
            out[dst] = zero if op == "const" else None
            continue
        a, sa = args[0], out[args[0]]
        if op == "neg":
            out[dst] = sa and [dom.neg(c) for c in sa]
            continue
        b, sb = args[1], out[args[1]]
        if op == "mul" and ey[a][0] == (0, 0):
            out[dst] = scale(ex[b], sa)                    # f g - 0 g* = (f - f*) g
        elif op == "mul" and ey[b][0] == (0, 0):
            out[dst] = scale(ex[a], sb)
        elif sa is None or sb is None:
            out[dst] = None
        elif op in ("add", "sub"):
            out[dst] = [dom.add(p, q) if op == "add" else dom.sub(p, q) for p, q in zip(sa, sb)]
        elif op == "mul":
            out[dst] = [dom.add(p, q) for p, q in zip(scale(ex[a], sb), scale(ey[b], sa))]
        else:                                              # (f/g - f*/g*) = (S_f - (f*/g*) S_g) / g
            r, num = dom.inv(ex[b]), scale(ey[dst], sb)
            out[dst] = scale(r, [dom.sub(p, q) for p, q in zip(sa, num)])
    return out


# ---------------------------------------------------------------- solver
class Config:
    """Per-program knobs: header bases W, cell splits, widening thresholds/delay, narrowing passes."""

    def __init__(self, basis=None, split=None, thresholds=(), delay=4, narrow=2, grid=40):
        self.basis, self.split = basis or {}, split or {}
        self.thresholds = sorted(rational(t) for t in thresholds)
        self.delay, self.narrow, self.grid = delay, narrow, grid


class Solver:
    def __init__(self, prog, cfg, domain="affine"):
        verify_structure(prog)
        if domain not in ("float", "interval", "affine"):
            raise IRInvalid("unknown domain")
        if (set(cfg.split) | set(cfg.basis)) - set(prog.by_id):
            raise IRInvalid("configuration for unknown block")
        self.prog, self.cfg, self.domain = prog, cfg, domain
        self.num = float if domain == "float" else Q
        self.affine = domain != "interval"
        self.W, self.Winv = {}, {}
        for b in prog.blocks:
            n = len(b.params)
            w = cfg.basis.get(b.id) if self.affine else None
            if w is None and self.affine and b is prog.blocks[0]:
                w = inverse(prog.pre_basis)
            if w is not None and len(w) != n:
                raise IRInvalid("wrong basis dimension")
            self.W[b.id] = [[rational(v) for v in row] for row in (w if w is not None else identity(n))]
            self.Winv[b.id] = inverse(self.W[b.id])
        self.state = {b.id: None for b in prog.blocks}     # None is bottom (unreachable)
        self.stats = {"visits": 0, "widened": 0, "narrowed": 0}

    def cells(self, bid, box):
        split = self.cfg.split.get(bid, [1] * len(box))
        if (not isinstance(split, (tuple, list)) or len(box) != len(self.W[bid]) or len(split) != len(box)
                or any(type(k) is not int or k < 1 for k in split)):
            raise ProofInvalid("bad cell cover")
        axes = []
        for (lo, hi), k in zip(box, split):
            if k == 1 or lo == hi or lo == -INF or hi == INF:
                axes.append([(lo, hi)])
            else:
                axes.append([(lo + (hi - lo) * i / k, lo + (hi - lo) * (i + 1) / k) for i in range(k)])
        return product(*axes)

    def enter(self, dom, winv, box):
        ys = [dom.span(lo, hi) if self.num is Q else dom.span(float(lo), float(hi)) for lo, hi in box]
        return [dom.dot(row, ys) for row in winv]

    def image(self, dom, target, vals):
        return [dom.dot(row, vals)[0] for row in self.W[target]]

    def out_edges(self, bid, box):
        """Abstract image of every feasible outgoing edge: yields (target, box in the target basis)."""
        block = self.prog.by_id[bid]
        if block.term[0] == "trap":
            raise ProofInvalid(f"trap block {bid} is reachable")
        for cell in self.cells(bid, box):
            dom = Dom(self.affine, self.num)
            env = eval_block(dom, block, self.enter(dom, self.Winv[bid], cell))
            for target, args, guard in block.edges():
                vals = [env[a] for a in args]
                if guard:
                    a, b, strict = env[guard[0]]
                    vals = (dom.assume_le(a, b, strict, vals) if guard[1]
                            else dom.assume_le(b, a, not strict, vals))
                    if vals is None:
                        continue
                yield target, self.image(dom, target, vals)

    def pre_image(self):
        dom, entry = Dom(self.affine, self.num), self.prog.blocks[0].id
        return self.image(dom, entry, self.enter(dom, self.prog.pre_basis, self.prog.pre_box))

    def widen(self, old, new):
        out = []
        for (ol, oh), (nl, nh) in zip(old, new):
            if nl < ol:
                nl = max([t for t in self.cfg.thresholds if t <= nl], default=-INF)
            if nh > oh:
                nh = min([t for t in self.cfg.thresholds if t >= nh], default=INF)
            out.append((nl, nh))
        return out

    def solve(self):
        """Worklist Kleene iteration in reverse postorder, widening at loop headers, then narrowing."""
        order = {b: i for i, b in enumerate(rpo(self.prog))}
        entry, visits = self.prog.blocks[0].id, {}
        self.state[entry] = self.pre_image()
        work = [order[entry]]
        names = {i: b for b, i in order.items()}
        while work:
            bid = names[heapq.heappop(work)]
            self.stats["visits"] += 1
            for target, box in self.out_edges(bid, self.state[bid]):
                old = self.state[target]
                if old and all(iv_leq(n, o) for n, o in zip(box, old)):
                    continue
                if self.num is Q:
                    box = [n if o and iv_leq(n, o) else round_out(n, self.cfg.grid)
                           for n, o in zip(box, old or [None] * len(box))]
                new = [iv_join(o, n) for o, n in zip(old, box)] if old else box
                visits[target] = visits.get(target, 0) + 1
                if old and self.prog.by_id[target].loop == target and visits[target] > self.cfg.delay:
                    new = self.widen(old, new)
                    self.stats["widened"] += 1
                self.state[target] = new
                if order[target] not in work:
                    heapq.heappush(work, order[target])
        for _ in range(self.cfg.narrow):
            if not self.narrow_once():
                break
        self.check_post_fixpoint()

    def f_sharp(self):
        out = {b: None for b in self.state}
        out[self.prog.blocks[0].id] = self.pre_image()
        for bid, box in self.state.items():
            if box is not None:
                for target, img in self.out_edges(bid, box):
                    out[target] = [iv_join(o, n) for o, n in zip(out[target], img)] if out[target] else img
        return out

    def narrow_once(self):
        """One decreasing step X := X meet F#(X), kept only if the result is still a post-fixed point."""
        keep, nxt = dict(self.state), self.f_sharp()
        rnd = (lambda v: round_out(v, self.cfg.grid)) if self.num is Q else (lambda v: v)
        self.state = {b: x and nxt[b] and [iv_meet(o, rnd(n)) for o, n in zip(x, nxt[b])] for b, x in keep.items()}
        try:
            self.check_post_fixpoint()
        except ProofInvalid:
            self.state = keep
            return False
        self.stats["narrowed"] += self.state != keep
        return self.state != keep

    def check_post_fixpoint(self):
        """F#(X) <= X, the only property soundness rests on."""
        for b, img in self.f_sharp().items():
            if img and not (self.state[b] and all(iv_leq(n, o) for n, o in zip(img, self.state[b]))):
                raise ProofInvalid(f"not a post-fixed point at {b}")

    # ------------------------------------------------------------ claims
    def environments(self, bid, box=None):
        box = box or self.state[bid]
        if box is None:
            raise ProofInvalid(f"claim on unreachable block {bid}")
        for cell in self.cells(bid, box):
            dom = Dom(self.affine, self.num)
            yield dom, eval_block(dom, self.prog.by_id[bid], self.enter(dom, self.Winv[bid], cell))

    def in_range(self, iv, claim):
        lo, hi = (bound(claim.get("lo", "-inf")), bound(claim.get("hi", "inf")))
        ok = lo < iv[0] and iv[1] < hi if claim.get("strict") else lo <= iv[0] and iv[1] <= hi
        if not ok:
            raise ProofInvalid(f"{claim['type']} {claim['reg']}: [{show(iv[0])}, {show(iv[1])}] not within "
                               f"{'(' if claim.get('strict') else '['}{enc(lo)}, {enc(hi)}]")

    def check_claim(self, c):
        kind, bid = c["type"], c["block"]
        allowed = {"range": {"lo", "hi", "strict", "reg"}, "slope": {"lo", "hi", "strict", "reg", "param"},
                   "nagumo": set(), "quad": {"P", "gamma", "kappa", "at", "level"}}
        if kind not in allowed or set(c) - allowed[kind] - {"type", "block"} or self.state.get(bid) is None:
            raise ProofInvalid("bad claim or block")
        block = self.prog.by_id[bid]
        if kind in ("range", "slope"):
            if (type(c.get("strict", False)) is not bool or
                    any(dst == c["reg"] and op in ("lt", "le") for dst, op, *_ in block.insts)):
                raise ProofInvalid("bounds require a real register and boolean strictness")
            if kind == "slope" and (type(c["param"]) is not int or c["param"] not in range(len(block.params))):
                raise ProofInvalid("bad slope index")
        getattr(self, "claim_" + kind)(c, block)

    def claim_range(self, c, block):
        for _, env in self.environments(block.id):
            self.in_range(env[c["reg"]][0], c)

    def claim_slope(self, c, block):
        self.smooth(block)
        for dom, env in self.environments(block.id):
            s = eval_slopes(dom, block, env, env)[c["reg"]]
            if s is None:
                raise ProofInvalid("register has no derivative")
            self.in_range(s[c["param"]][0], c)

    def smooth(self, block):
        if block.term[0] == "branch":
            raise ProofInvalid("slope claims need an unguarded block")

    def claim_quad(self, c, block):
        """Matrix inequality for V(e) = e' P e.

        map : kappa P - gamma I - S'PS >= 0   =>  V(f(x)-f(y)) <= kappa V(x-y) - gamma |x-y|^2
        flow: -(S'P + PS) - gamma I >= 0      =>  dV/dt <= -gamma |x-y|^2
        `at` = rational equilibrium (y = x*), or absent for the pairwise form (S = Jacobian, convex state).
        `level` (with `at`) also claims that {V(x - x*) <= level} is inside the state.
        """
        self.smooth(block)
        n, flow = len(block.params), self.prog.kind == "flow"
        if (not isinstance(c["P"], list) or len(c["P"]) != n
                or any(not isinstance(row, list) or len(row) != n for row in c["P"])
                or ("at" in c and (not isinstance(c["at"], list) or len(c["at"]) != n))
                or ("level" in c and "at" not in c) or (flow and "kappa" in c)):
            raise ProofInvalid("bad quadratic parameters")
        P = [[rational(v) for v in r] for r in c["P"]]
        kappa, gamma = rational(c.get("kappa", 1)), rational(c.get("gamma", 0))
        if any(P[i][j] != P[j][i] for i in range(n) for j in range(n)) or any(
                det(Dom(), [[Dom().const(v) for v in r[:k]] for r in P[:k]])[0][0] <= 0 for k in range(1, n + 1)):
            raise ProofInvalid("P is not symmetric positive definite")
        if gamma < 0 or not 0 <= kappa <= 1 or (gamma == 0 and (flow or kappa == 1)):
            raise ProofInvalid("claim states no strict decrease")
        maps = [block.term[1]] if flow else [a for t, a, _ in block.edges() if t == block.id]
        if not maps or (not flow and len(maps) != len(block.edges())):
            raise ProofInvalid("no self-loop to contract")
        star = c.get("at")
        if star is not None:
            star = [rational(v) for v in star]
            self.member(block.id, star)
            if "level" in c:
                self.sublevel(block.id, star, P, rational(c["level"]))
            dom = Dom()
            fix = eval_block(dom, block, [dom.const(v) for v in star])
            for args in maps:
                want = [Q(0)] * n if flow else star
                if [fix[a][0] for a in args] != [(v, v) for v in want]:
                    raise ProofInvalid("claimed equilibrium is not one")
        for dom, env in self.environments(block.id):
            ey = env if star is None else eval_block(dom, block, [dom.const(v) for v in star])
            slopes = eval_slopes(dom, block, env, ey)
            for args in maps:
                S = [slopes[a] for a in args]
                if None in S:
                    raise ProofInvalid("step has no slope form")
                cols = [[S[k][j] for k in range(n)] for j in range(n)]
                PS = [[dom.dot(P[i], cols[j]) for j in range(n)] for i in range(n)]
                M = [[None] * n for _ in range(n)]
                for i, j in product(range(n), repeat=2):
                    base = dom.const((0 if flow else kappa * P[i][j]) - (gamma if i == j else 0))
                    if flow:
                        quad = dom.add(PS[i][j], PS[j][i])
                    else:
                        quad = dom.const(0)
                        for k in range(n):
                            quad = dom.add(quad, dom.mul(cols[i][k], PS[k][j], same=cols[i][k] is PS[k][j]))
                    M[i][j] = dom.sub(base, quad)
                for size in range(1, n + 1):
                    for idx in combinations(range(n), size):
                        m = det(dom, [[M[i][j] for j in idx] for i in idx])[0]
                        if m[0] < 0:
                            raise ProofInvalid(f"quad: principal minor {idx} only bounded below by {show(m[0])}")

    def member(self, bid, x):
        for row, (lo, hi) in zip(self.W[bid], self.state[bid] or []):
            if not lo <= sum(a * b for a, b in zip(row, x)) <= hi:
                raise ProofInvalid("equilibrium outside the invariant set")

    def claim_nagumo(self, c, block):
        """Flow invariance: on each face of {W x in box} the field does not point outward."""
        if self.prog.kind != "flow" or "nondet" in self.prog.needs:
            raise ProofInvalid("nagumo needs a deterministic flow")
        box = self.state[block.id]
        for i, face in enumerate(box):
            for side in (0, 1):
                if face[side] in (INF, -INF):
                    continue
                flat = [(face[side], face[side]) if j == i else v for j, v in enumerate(box)]
                for dom, env in self.environments(block.id, flat):
                    v = dom.dot(self.W[block.id][i], [env[a] for a in block.term[1]])[0]
                    if (v[1] > 0) if side else (v[0] < 0):
                        raise ProofInvalid(f"nagumo: field may leave face {i}{'+' if side else '-'}")

    def sublevel(self, bid, star, P, level):
        """{V(x - x*) <= level} lies inside the state, so the decrease of V makes it invariant."""
        Pinv = inverse(P)
        for row, (lo, hi) in zip(self.W[bid], self.state[bid]):
            mid = sum(a * b for a, b in zip(row, star))
            reach = level * sum(a * Pinv[i][j] * b for i, a in enumerate(row) for j, b in enumerate(row))
            if level <= 0 or any(m < 0 or reach > m * m for m in (mid - lo, hi - mid)):
                raise ProofInvalid("sublevel set leaves the certified region")

    def certificate(self, claims):
        out = []
        for c in claims:
            c = dict(c)
            if "level" in c:
                c["Pinv"] = enc_mat(inverse(c["P"]))
            out.append(c)
        return {"format": "blood-continuum-cert/1", "program": self.prog.to_json(), "claims": out,
                "states": {b: None if box is None else {
                    "W": enc_mat(self.W[b]), "Winv": enc_mat(self.Winv[b]),
                    "split": self.cfg.split.get(b, [1] * len(box)),
                    "box": [[enc(lo), enc(hi)] for lo, hi in box]} for b, box in self.state.items()}}


def bound(v):
    return {"inf": INF, "-inf": -INF}.get(v) or rational(v)


def show(v):
    return str(v) if type(v) is float else enc(v)


def det(dom, m):
    if len(m) == 1:
        return m[0][0]
    out = dom.const(0)
    for j, v in enumerate(m[0]):
        minor = det(dom, [r[:j] + r[j + 1:] for r in m[1:]])
        term = dom.mul(v, minor, same=v is minor)
        out = dom.sub(out, term) if j % 2 else dom.add(out, term)
    return out


def analyze(prog, claims, cfg=None, domain="affine"):
    """Return (verdict, reason, certificate or None, stats)."""
    try:
        s = Solver(prog, cfg or Config(), domain)
        claims = list(claims)
    except (IRInvalid, TypeError, ValueError, KeyError, IndexError) as e:
        return False, f"structural: {e}", None, {}
    try:
        s.solve()
        for c in claims:
            s.check_claim(c)
    except (ProofInvalid, IRInvalid, TypeError, ValueError, KeyError, IndexError) as e:
        return False, str(e), None, s.stats
    return True, "proved" if s.num is Q else "float estimate", s.certificate(claims) if s.num is Q else None, s.stats
