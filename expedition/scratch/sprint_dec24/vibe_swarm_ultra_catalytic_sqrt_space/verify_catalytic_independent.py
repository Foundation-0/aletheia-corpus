#!/usr/bin/env python3
r"""verify_catalytic_independent.py — independent adversarial oracle (0-shared-code).

Independent exact verifier for catalytic register borrowing (Cook-Mertz style
tree evaluation), the Williams block-graph time->sqrt-space reduction, exact
space accounting, crossover t*, matched nulls, and a black-box crosscheck of
the sibling implementation in this directory (driven only through its public
API; all ground truth is computed independently here).

Discipline:
  * Zero shared code: every algorithm below is re-derived from the public
    paper text / public interface document and implemented from scratch.
    The sibling modules are loaded as black boxes and only driven through
    their documented entry points.
  * Zero bare `assert` statements: all checks go through Oracle.check().
  * Zero floats ANYWHERE (even in the lossy null): the float32 precision-cliff
    null uses an integer soft-float (bit-pattern arithmetic, round-to-nearest-
    even) validated against hardcoded IEEE-754 binary32 vectors. Exact checks
    use only int and Fraction.
  * Deterministic output: fixed LCG seeds, sorted iteration, no clocks, no
    hash-order dependence. Byte-identical stdout under -I -B / -I -O -B /
    -I -B -W error.

Run modes (see run_3mode.sh):
  python3 -I -B verify_catalytic_independent.py
  python3 -I -O -B verify_catalytic_independent.py
  python3 -I -B -W error verify_catalytic_independent.py
"""
from __future__ import annotations

import hashlib
import os
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Check framework (no bare asserts anywhere in this file)
# ---------------------------------------------------------------------------


class Oracle:
    def __init__(self) -> None:
        self.checks = 0
        self.failures: list[str] = []
        self.notes: list[str] = []
        self.section = "init"

    def set_section(self, name: str) -> None:
        self.section = name
        self.notes.append("== " + name)

    def check(self, cond: bool, msg) -> bool:
        self.checks += 1
        if not cond:
            text = msg() if callable(msg) else msg
            if len(self.failures) < 64:
                self.failures.append(self.section + ": " + str(text))
        return bool(cond)

    def note(self, msg: str) -> None:
        self.notes.append(msg)


def log2_ceil(n: int) -> int:
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def L(x: int) -> int:
    """ceil(log2(x)) for x >= 1, matching the public interface definition."""
    return (x - 1).bit_length()


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


class Lcg:
    """Deterministic LCG (no library PRNG, no version dependence)."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0x7FFFFFFF

    def next(self) -> int:
        self.state = (self.state * 1103515245 + 12345) & 0x7FFFFFFF
        return self.state

    def below(self, n: int) -> int:
        return self.next() % n


def factor_distinct(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Section A: exact GF(2^q) arithmetic from scratch (polynomial basis)
# ---------------------------------------------------------------------------


def poly_deg(p: int) -> int:
    return p.bit_length() - 1


def poly_mod(a: int, m: int) -> int:
    dm = poly_deg(m)
    while a and poly_deg(a) >= dm:
        a ^= m << (poly_deg(a) - dm)
    return a


def poly_mulmod(a: int, b: int, m: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return poly_mod(r, m)


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_powmod(base: int, e: int, m: int) -> int:
    r = 1
    b = poly_mod(base, m)
    while e:
        if e & 1:
            r = poly_mulmod(r, b, m)
        b = poly_mulmod(b, b, m)
        e >>= 1
    return r


def is_irreducible(p: int, q: int) -> bool:
    """Rabin irreducibility test over GF(2) for degree-q polynomial p."""
    x = 2
    if poly_powmod(x, 1 << q, p) != x:
        return False
    for r in factor_distinct(q):
        if poly_gcd(poly_powmod(x, 1 << (q // r), p) ^ x, p) != 1:
            return False
    return True


def find_irreducible(q: int) -> int:
    low = 1
    while low < (1 << q):
        p = (1 << q) | low
        if is_irreducible(p, q):
            return p
        low += 2
    return 0


class GF2q:
    """GF(2^q) with log/exp tables built from a primitive element."""

    def __init__(self, q: int) -> None:
        self.q = q
        self.size = 1 << q
        self.mod = find_irreducible(q)
        self.order = self.size - 1  # m = |F| - 1
        self.m = self.order
        self.gen = self._find_generator()
        self.exp = [0] * self.order
        self.log = [0] * self.size
        e = 1
        for i in range(self.order):
            self.exp[i] = e
            self.log[e] = i
            e = self._mul_slow(e, self.gen)
        self.opow = [self.exp[i % self.order] for i in range(self.order + 1)]
        self.oinv = [self.exp[(-i) % self.order] for i in range(self.order + 1)]

    def _mul_slow(self, a: int, b: int) -> int:
        r = 0
        aa = a
        bb = b
        while bb:
            if bb & 1:
                r ^= aa
            bb >>= 1
            aa <<= 1
            if aa & self.size:
                aa ^= self.mod
        return r

    def _find_generator(self) -> int:
        primes = factor_distinct(self.order)
        for g in range(2, self.size):
            ok = True
            for r in primes:
                if self._pow_slow(g, self.order // r) == 1:
                    ok = False
                    break
            if ok:
                return g
        return 0

    def _pow_slow(self, a: int, e: int) -> int:
        r = 1
        b = a
        while e:
            if e & 1:
                r = self._mul_slow(r, b)
            b = self._mul_slow(b, b)
            e >>= 1
        return r

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % self.order]

    def div(self, a: int, b: int) -> int:
        if a == 0:
            return 0
        return self.exp[(self.log[a] - self.log[b]) % self.order]

    def from_bit(self, bit: int) -> int:
        return bit & 1

    def inv(self, a: int) -> int:
        return self.exp[(self.order - self.log[a]) % self.order]


class PrimeRing:
    """Z/pZ for odd prime p (matched null: unweighted orbit sum must FAIL)."""

    def __init__(self, p: int) -> None:
        self.p = p
        self.order = p - 1
        self.m = self.order
        self.gen = self._primitive_root()
        self.opow = [pow(self.gen, i, p) for i in range(self.order + 1)]

    def _primitive_root(self) -> int:
        primes = factor_distinct(self.p - 1)
        for g in range(2, self.p):
            ok = True
            for r in primes:
                if pow(g, (self.p - 1) // r, self.p) == 1:
                    ok = False
                    break
            if ok:
                return g
        return 0

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def div(self, a: int, b: int) -> int:
        return (a * pow(b, self.p - 2, self.p)) % self.p

    def from_bit(self, bit: int) -> int:
        return bit % self.p


def horner(ring, coeffs: list[int], x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = ring.add(ring.mul(acc, x), c)
    return acc


def eval_bivar(ring, c2d: list[list[int]], z1: int, z2: int) -> int:
    acc = 0
    for j, row in enumerate(c2d):
        p1 = 1
        for _ in range(j):
            p1 = ring.mul(p1, z1)
        acc_row = 0
        for k, c in enumerate(row):
            if c:
                p2 = 1
                for _ in range(k):
                    p2 = ring.mul(p2, z2)
                acc_row = ring.add(acc_row, ring.mul(c, p2))
        acc = ring.add(acc, ring.mul(p1, acc_row))
    return acc


_FIELD_CACHE: dict[int, GF2q] = {}


def get_field(q: int) -> GF2q:
    if q not in _FIELD_CACHE:
        _FIELD_CACHE[q] = GF2q(q)
    return _FIELD_CACHE[q]


def section_field_identity(oracle: Oracle) -> None:
    oracle.set_section("A: GF(2^q) construction + Eq.5 interpolation identity")
    for q in (2, 3, 4, 8, 16):
        F = get_field(q)
        oracle.check(F.mod != 0 and is_irreducible(F.mod, q), f"q={q}: irreducible modulus found")
        oracle.check(F.gen != 0, f"q={q}: primitive element found")
        oracle.check(F._pow_slow(F.gen, F.order) == 1, f"q={q}: gen^order == 1")
        ok = True
        for r in factor_distinct(F.order):
            if F._pow_slow(F.gen, F.order // r) == 1:
                ok = False
        oracle.check(ok, f"q={q}: gen has full order {F.order}")
        ok = all(F.exp[F.log[a]] == a for a in range(1, F.size))
        oracle.check(ok, f"q={q}: exp/log tables consistent")
        rng = Lcg(1000 + q)
        ok = True
        for _ in range(200):
            a = rng.below(F.size)
            b = rng.below(F.size)
            c = rng.below(F.size)
            if F.mul(a, F.add(b, c)) != F.add(F.mul(a, b), F.mul(a, c)):
                ok = False
            if a != 0 and F.mul(a, F.inv(a)) != 1:
                ok = False
        oracle.check(ok, f"q={q}: distributivity + inverse spot checks (200 random triples)")

    # Eq. 5: sum_{i=1}^{m} P(w^i * x + v) == P(v) for deg P < m, char 2.
    for q in (2, 3, 4, 8, 16):
        F = get_field(q)
        m = F.order
        maxdeg = min(m - 1, 10)
        cases = 0
        bad = 0
        for seed in range(4):
            rng = Lcg(seed * 7919 + 17 + q)
            deg = 1 + rng.below(maxdeg)
            coeffs = [rng.below(F.size) for _ in range(deg + 1)]
            alt = 0
            for k in range(0, q, 2):
                alt |= 1 << k
            xs = [0, F.size - 1, alt, alt ^ (F.size - 1), rng.below(F.size), F.opow[rng.below(m)]]
            vs = [0, F.size - 1, alt, rng.below(F.size), F.opow[rng.below(m)]]
            for x in xs:
                for v in vs:
                    s = 0
                    for i in range(1, m + 1):
                        arg = F.add(F.mul(F.opow[i], x), v)
                        s = F.add(s, horner(F, coeffs, arg))
                    expect = horner(F, coeffs, v)
                    cases += 1
                    if s != expect:
                        bad += 1
        oracle.check(bad == 0, lambda: f"q={q}: Eq.5 univariate identity {cases} cases, {bad} failures")
        oracle.note(f"q={q}: Eq.5 univariate cases={cases} failures={bad}")

    # Eq. 5 bivariate spot check (total degree strictly < m).
    for q in (2, 3, 4):
        F = get_field(q)
        m = F.order
        bad = 0
        cases = 0
        for seed in range(3):
            rng = Lcg(seed * 104729 + 3 + q)
            deg = min(3, m - 1)
            c2d = [[0] * (deg + 1) for _ in range(deg + 1)]
            for j in range(deg + 1):
                for k in range(deg + 1 - j):
                    c2d[j][k] = rng.below(F.size)
            for _ in range(4):
                x1 = rng.below(F.size)
                x2 = rng.below(F.size)
                v1 = rng.below(F.size)
                v2 = rng.below(F.size)
                s = 0
                for i in range(1, m + 1):
                    w = F.opow[i]
                    s = F.add(s, eval_bivar(F, c2d, F.add(F.mul(w, x1), v1), F.add(F.mul(w, x2), v2)))
                expect = eval_bivar(F, c2d, v1, v2)
                cases += 1
                if s != expect:
                    bad += 1
        oracle.check(bad == 0, lambda: f"q={q}: Eq.5 bivariate (total deg < m) {cases} cases, {bad} failures")

    # Matched null: the unweighted orbit identity in odd characteristic FAILS.
    for p in (7, 13, 101, 65521):
        R = PrimeRing(p)
        m = R.order
        maxdeg = min(m - 1, 6)
        rng = Lcg(p)
        deg = 1 + rng.below(maxdeg)
        coeffs = [rng.below(p) for _ in range(deg + 1)]
        theor_ok = True
        holds = 0
        nonzero = 0
        for _ in range(3):
            x = rng.below(p)
            v = rng.below(p)
            s = 0
            for i in range(1, m + 1):
                arg = R.add(R.mul(R.opow[i], x), v)
                s = R.add(s, horner(R, coeffs, arg))
            pv = horner(R, coeffs, v)
            if s != (m % p) * pv % p:
                theor_ok = False
            if pv % p != 0:
                nonzero += 1
                if s == pv:
                    holds += 1
        oracle.check(theor_ok, f"p={p}: odd-char orbit sum equals m*P(v) = -P(v) (mod p), theory confirmed")
        oracle.check(nonzero > 0 and holds == 0,
                     f"p={p}: unweighted Eq.5 identity FAILS in odd char on all {nonzero} nonzero cases (null confirmed)")
        oracle.note(f"p={p}: odd-char unweighted identity holds in {holds}/{nonzero} nonzero cases (expected 0)")


# ---------------------------------------------------------------------------
# Section B: independent catalytic tree evaluator (Add procedure) + attacks
# ---------------------------------------------------------------------------


def make_fn(kind: str, d: int, b: int):
    mask = (1 << b) - 1
    if kind == "xor":
        def fn(xs):
            r = 0
            for x in xs:
                r ^= x
            return r & mask
        return fn
    if kind == "and":
        def fn(xs):
            r = mask
            for x in xs:
                r &= x
            return r & mask
        return fn
    if kind == "or":
        def fn(xs):
            r = 0
            for x in xs:
                r |= x
            return r & mask
        return fn
    if kind == "addmod":
        def fn(xs):
            return sum(xs) & mask
        return fn
    if kind == "nand":
        def fn(xs):
            r = mask
            for x in xs:
                r &= x
            return (~r) & mask
        return fn
    if kind == "wsum":
        def fn(xs):
            return sum((i + 1) * x for i, x in enumerate(xs)) & mask
        return fn
    if kind == "first":
        def fn(xs):
            return xs[0] & mask
        return fn
    raise ValueError(kind)


FN_KINDS = ("xor", "and", "or", "addmod", "nand", "wsum", "first")


class CatConfig:
    """A concrete tree-evaluation instance + precomputed multilinear extensions."""

    def __init__(self, oracle: Oracle, d: int, b: int, h: int, seed: int, ring) -> None:
        self.d = d
        self.b = b
        self.h = h
        self.ring = ring
        self.n = d * b
        self.m = ring.m
        oracle.check(self.m > self.n, f"cfg d={d} b={b} h={h}: need m={self.m} > d*b={self.n} (deg f~ < m)")
        rng = Lcg(seed)
        children: list[tuple[int, ...]] = [()]
        kinds: list[str] = [""]
        leaf_val = [0]
        level = [0]
        frontier = [0]
        for lev in range(h):
            nxt: list[int] = []
            for u in frontier:
                ch = []
                for _ in range(d):
                    children.append(())
                    kinds.append("")
                    leaf_val.append(0)
                    level.append(lev + 1)
                    ch.append(len(children) - 1)
                    nxt.append(len(children) - 1)
                children[u] = tuple(ch)
                kinds[u] = FN_KINDS[rng.below(len(FN_KINDS))]
            frontier = nxt
        for u in frontier:
            leaf_val[u] = rng.below(1 << b)
        self.N = len(children)
        self.children = children
        self.level = level
        self.leaf_val = leaf_val
        self.kinds = kinds
        direct = [0] * self.N
        for u in range(self.N - 1, -1, -1):
            if not children[u]:
                direct[u] = leaf_val[u]
            else:
                fn = make_fn(kinds[u], d, b)
                direct[u] = fn(tuple(direct[c] for c in children[u]))
        self.direct = direct
        self.fpolys: dict[int, list[list[int]]] = {}
        mask_b = (1 << b) - 1
        for u in range(self.N):
            if not children[u]:
                continue
            fn = make_fn(kinds[u], d, b)
            n = self.n
            size = 1 << n
            monos_per_bit: list[list[int]] = []
            for j in range(b):
                tab = [0] * size
                for a in range(size):
                    xs = tuple((a >> (r * b)) & mask_b for r in range(d))
                    tab[a] = (fn(xs) >> j) & 1
                c = tab[:]
                for k in range(n):
                    bit = 1 << k
                    for s in range(size):
                        if s & bit:
                            c[s] ^= c[s ^ bit]
                monos_per_bit.append([s for s in range(size) if c[s]])
            self.fpolys[u] = monos_per_bit
        v = 1
        for _ in range(h):
            v = 1 + 2 * d * self.m * v
        self.expected_visits = v


def snapshot(regs) -> tuple[int, ...]:
    return tuple(x for reg in regs for x in reg)


def eval_fpoly(ring, monos: list[int], z: list[int]) -> int:
    acc = ring.from_bit(0)
    one = ring.from_bit(1)
    for s in monos:
        prod = one
        mm = s
        while mm:
            low = mm & (-mm)
            k = low.bit_length() - 1
            prod = ring.mul(prod, z[k])
            mm &= mm - 1
        acc = ring.add(acc, prod)
    return acc


class DepthExceeded(Exception):
    pass


def cat_add(cfg: CatConfig, ring, u: int, regs: list[list[int]], depth: int,
            audit, max_depth: int) -> None:
    """Independent implementation of the catalytic Add procedure (paper Appx A).

    Contract: on return, regs[0..d-1] are bit-for-bit identical to entry and
    regs[d] (the output block) has v_u added into it (ring addition).
    """
    if depth > max_depth:
        raise DepthExceeded("depth limit")
    d = cfg.d
    b = cfg.b
    before = snapshot(regs)
    children = cfg.children[u]
    if not children:
        v = cfg.leaf_val[u]
        reg = regs[d]
        for j in range(b):
            reg[j] = ring.add(reg[j], ring.from_bit((v >> j) & 1))
        audit(u, depth, before, snapshot(regs), v)
        return
    m = ring.m
    opow = ring.opow
    for i in range(1, m + 1):
        w = opow[i]
        for r in range(d):
            regs.append(regs.pop(0))
            last = regs[d]
            for j in range(b):
                last[j] = ring.mul(last[j], w)
            cat_add(cfg, ring, children[r], regs, depth + 1, audit, max_depth)
        z: list[int] = []
        for r in range(1, d + 1):
            z.extend(regs[r])
        yreg = regs[0]
        monos = cfg.fpolys[u]
        for j in range(b):
            yreg[j] = ring.add(yreg[j], eval_fpoly(ring, monos[j], z))
        for r in range(d - 1, -1, -1):
            cat_add(cfg, ring, children[r], regs, depth + 1, audit, max_depth)
            last = regs[d]
            for j in range(b):
                last[j] = ring.div(last[j], w)
            regs.insert(0, regs.pop())
    audit(u, depth, before, snapshot(regs), cfg.direct[u])


def make_pattern(cfg: CatConfig, ring, pat: str) -> list[list[int]]:
    d = cfg.d
    b = cfg.b
    size = getattr(ring, "size", 1 << cfg.n)
    m = ring.m
    flat = (d + 1) * b
    if pat == "zeros":
        vals = [ring.from_bit(0)] * flat
    elif pat == "ones":
        vals = [size - 1] * flat
    elif pat == "alt":
        q = max(1, (size - 1).bit_length())
        a = 0
        for k in range(0, q, 2):
            a |= 1 << k
        a &= size - 1
        bb = a ^ (size - 1)
        vals = [(a if p % 2 == 0 else bb) for p in range(flat)]
    elif pat == "omega":
        vals = [ring.opow[p % m] for p in range(flat)]
    elif pat == "nearmax":
        vals = [size - 1 - (p % 4) for p in range(flat)]
    elif pat == "xeqv":
        v = cfg.direct[0]
        vals = [ring.from_bit((v >> (p % b)) & 1) for p in range(flat)]
    elif pat == "walk0":
        vals = [ring.from_bit(1) if p == 0 else ring.from_bit(0) for p in range(flat)]
    elif pat == "walkN":
        vals = [ring.from_bit(1) if p == flat - 1 else ring.from_bit(0) for p in range(flat)]
    elif pat.startswith("prng"):
        rng = Lcg(int(pat[4:]))
        vals = [rng.below(size) for _ in range(flat)]
    else:
        raise ValueError(pat)
    it = iter(vals)
    regs = []
    for _ in range(d + 1):
        regs.append([next(it) for _ in range(b)])
    return regs


def run_catalytic_attack(oracle: Oracle, cfg: CatConfig, ring, pat: str,
                         label: str, double: bool) -> None:
    d = cfg.d
    b = cfg.b
    flat = (d + 1) * b
    regs = make_pattern(cfg, ring, pat)
    initial = snapshot(regs)
    events: list[tuple] = []

    def audit(u, depth, before, after, v):
        events.append((u, depth, before, after, v))

    cat_add(cfg, ring, 0, regs, 0, audit, 1000)
    bad = 0
    first = ""
    for (u, depth, before, after, v) in events:
        if len(before) != flat or len(after) != flat:
            bad += 1
            continue
        for p in range(flat):
            if p >= d * b:
                exp = ring.add(before[p], ring.from_bit((v >> (p - d * b)) & 1))
            else:
                exp = before[p]
            if after[p] != exp:
                bad += 1
                if not first:
                    first = f"node={u} depth={depth} pos={p} before={before[p]} after={after[p]} exp={exp}"
                break
    oracle.check(bad == 0, lambda: f"{label}/{pat}: {bad} audit violations; first {first}")
    final = snapshot(regs)
    v_root = cfg.direct[0]
    ok = True
    for p in range(flat):
        if p >= d * b:
            exp = ring.add(initial[p], ring.from_bit((v_root >> (p - d * b)) & 1))
        else:
            exp = initial[p]
        if final[p] != exp:
            ok = False
    oracle.check(ok, f"{label}/{pat}: final tape != initial(+v_root in output block)")
    visited = set(u for (u, _, _, _, _) in events)
    oracle.check(visited == set(range(cfg.N)), f"{label}/{pat}: node coverage {len(visited)}/{cfg.N}")
    depthok = all(depth == cfg.level[u] for (u, depth, _, _, _) in events)
    oracle.check(depthok, f"{label}/{pat}: depth==level for all {len(events)} events")
    oracle.check(len(events) == cfg.expected_visits,
                 f"{label}/{pat}: event count {len(events)} != expected {cfg.expected_visits}")
    if double:
        events2: list[tuple] = []

        def audit2(u, depth, before, after, v):
            events2.append((u, depth, before, after, v))

        cat_add(cfg, ring, 0, regs, 0, audit2, 1000)
        oracle.check(snapshot(regs) == initial,
                     f"{label}/{pat}: double-call full-tape restoration FAILED")
        oracle.check(len(events2) == cfg.expected_visits,
                     f"{label}/{pat}: double-call event count mismatch")


def section_catalytic(oracle: Oracle) -> None:
    oracle.set_section("B: adversarial catalytic tape-restoration attack (independent Add)")
    configs = [
        (2, 1, 2, 4, 11, ["zeros", "ones", "alt", "omega", "nearmax", "xeqv", "prng0", "prng1", "prng2"], True),
        (2, 2, 3, 3, 22, ["ones", "alt", "prng0", "prng1"], True),
        (2, 2, 3, 2, 23, ["zeros", "ones", "alt", "omega", "nearmax", "xeqv", "walk0", "walkN", "prng0", "prng1", "prng2", "prng3"], False),
        (3, 1, 3, 3, 33, ["ones", "prng0"], True),
        (3, 1, 3, 2, 34, ["zeros", "ones", "alt", "omega", "xeqv", "prng0", "prng1"], False),
        (2, 2, 4, 2, 44, ["ones", "alt", "prng0", "prng1"], True),
        (2, 1, 8, 1, 55, ["ones", "omega", "prng0"], False),
        (2, 1, 16, 1, 66, ["ones"], False),
    ]
    for (d, b, q, h, seed, pats, double) in configs:
        F = get_field(q)
        cfg = CatConfig(oracle, d, b, h, seed, F)
        label = f"d={d},b={b},GF(2^{q}),h={h}"
        oracle.note(f"config {label}: nodes={cfg.N} m={cfg.m} expected_events={cfg.expected_visits}")
        for pat in pats:
            run_catalytic_attack(oracle, cfg, F, pat, label, double and pat == pats[0])


# ---------------------------------------------------------------------------
# Section C: Williams block-graph reduction on a concrete multi-tape TM
# ---------------------------------------------------------------------------


class CopyTM:
    """Concrete deterministic 2-tape TM: copy n bits tape1->tape2, return, halt."""

    def __init__(self, n: int, input_bits: list[int]) -> None:
        self.n = n
        self.p = 2
        self.input_bits = input_bits
        self.q0 = (0, 0)

    def num_states(self) -> int:
        return 3 * (self.n + 1)

    def delta(self, state, reads):
        phase, pos = state
        r1, r2 = reads
        if phase == 0:
            if pos < self.n:
                return (0, pos + 1), (r1, r1), (1, 1)
            return (1, pos), (r1, r2), (0, 0)
        if phase == 1:
            if pos > 0:
                return (1, pos - 1), (r1, r2), (-1, -1)
            return (2, 0), (r1, r2), (0, 0)
        return (2, 0), (r1, r2), (0, 0)


def simulate_tm(tm: CopyTM, T: int):
    tapes = [{}, {}]
    for c in range(tm.n):
        tapes[0][c] = tm.input_bits[c]
    heads = [0, 0]
    state = tm.q0
    trace = []
    snaps = []
    for s in range(T):
        reads = (tapes[0].get(heads[0], 0), tapes[1].get(heads[1], 0))
        new_state, writes, moves = tm.delta(state, reads)
        trace.append((state, tuple(heads), reads, writes, moves, new_state))
        for h in range(2):
            tapes[h][heads[h]] = writes[h]
            heads[h] += moves[h]
        state = new_state
        snaps.append((state, tuple(heads), [dict(t) for t in tapes]))
    final = (state, tuple(heads), [dict(t) for t in tapes])
    return trace, snaps, final


class FailGraph(Exception):
    pass


def block_index_of(cell: int, b: int) -> int:
    return cell // b


def section_williams(oracle: Oracle) -> dict:
    oracle.set_section("C: Williams block-graph reduction vs direct multi-tape trace")
    n = 16
    b = 4
    rng = Lcg(777)
    input_bits = [rng.below(2) for _ in range(n)]
    tm = CopyTM(n, input_bits)
    T = 2 * n + 2
    p = tm.p
    trace, snaps, final = simulate_tm(tm, T)
    B = ceil_div(T, b)
    oracle.note(f"TM: n={n} b={b} T={T} B={B} p={p} |Q|={tm.num_states()}")

    def heads_at_step(s: int):
        if s < T:
            return trace[s][1]
        return final[1]

    block = [[0] * (B + 1) for _ in range(p)]
    for h in range(p):
        for i in range(B + 1):
            block[h][i] = block_index_of(heads_at_step(i * b)[h], b)
    m_labels = [[block[h][i + 1] - block[h][i] for i in range(B)] for h in range(p)]
    ok = all(abs(m_labels[h][i]) <= 1 for h in range(p) for i in range(B))
    oracle.check(ok, "block-respecting: all |m(h,i)| <= 1 on concrete trace")

    ok = True
    for h in range(p):
        run = block[h][0]
        for i in range(B + 1):
            if i > 0:
                run += m_labels[h][i - 1]
            if run != block[h][i]:
                ok = False
    oracle.check(ok, "Eq.1 prefix-sum block index holds on concrete trace (all h,i)")

    touched_label = [[sorted(set((block[h][i], block[h][i + 1]))) for i in range(B)] for h in range(p)]
    touched_trace = [[set() for _ in range(B)] for _ in range(p)]
    for i in range(B):
        s0 = i * b
        s1 = min((i + 1) * b, T)
        for s in range(s0, s1):
            for h in range(p):
                touched_trace[h][i].add(block_index_of(trace[s][1][h], b))
        for h in range(p):
            touched_trace[h][i].add(block[h][i + 1])
    ok = all(sorted(touched_trace[h][i]) == touched_label[h][i] for h in range(p) for i in range(B))
    oracle.check(ok, "touched blocks from m-labels alone == touched blocks from full trace (monotone heads)")

    def cells_of(tape: dict, beta: int) -> tuple[int, ...]:
        return tuple(tape.get(beta * b + k, 0) for k in range(b))

    def content_from_trace(h: int, i: int):
        s1 = min((i + 1) * b, T) - 1
        st, hd, tp = snaps[s1]
        return (h, i, st, hd, tuple((beta, cells_of(tp[h], beta)) for beta in touched_label[h][i]))

    def build_edges(touched):
        preds: dict[tuple[int, int], list[tuple]] = {}
        for j in range(B):
            for h in range(p):
                lst: list[tuple] = []
                if j >= 1:
                    for hp in range(p):
                        lst.append(("node", hp, j - 1))
                for hpp in range(p):
                    for beta in touched[hpp][j]:
                        last = -1
                        for i in range(j - 1, -1, -1):
                            if beta in touched[hpp][i]:
                                last = i
                                break
                        if last >= 0:
                            lst.append(("node", hpp, last))
                        else:
                            lst.append(("src", hpp, beta))
                preds[(h, j)] = lst
        return preds

    preds_label = build_edges(touched_label)
    preds_trace = build_edges([[sorted(t) for t in row] for row in touched_trace])
    ok = all(sorted(preds_label[k]) == sorted(preds_trace[k]) for k in preds_label)
    oracle.check(ok, "Claim 3.5 analog: edge set from O(B)-bit labels == edge set from full trace")
    max_indeg = max(len(v) for v in preds_label.values())
    oracle.note(f"FINDING: max indegree = {max_indeg} = 3p (temporal p + <=2 block-reaccess per tape); "
                f"spec summary claims <= 2p = {2 * p}. My independent model counts state-carrying "
                f"temporal edges from all p tapes; flag for reconciliation.")

    init_tapes = [{}, {}]
    for c in range(n):
        init_tapes[0][c] = input_bits[c]

    def initial_cells(h: int, beta: int) -> tuple[int, ...]:
        return cells_of(init_tapes[h], beta)

    def evaluate(preds, touched, labels_block):
        contents: dict[tuple[int, int], tuple] = {}
        for j in range(B):
            s0 = j * b
            s1 = min((j + 1) * b, T)
            for h in range(p):
                if j == 0:
                    state_start = tm.q0
                    heads_start = (0, 0)
                else:
                    st_set = set()
                    hd_set = set()
                    for pr in preds[(h, j)]:
                        if pr[0] == "node" and pr[2] == j - 1:
                            c = contents[(pr[1], pr[2])]
                            st_set.add(c[2])
                            hd_set.add(c[3])
                    if len(st_set) != 1 or len(hd_set) != 1:
                        raise FailGraph(f"inconsistent temporal preds at block {j}")
                    state_start = next(iter(st_set))
                    heads_start = next(iter(hd_set))
                local = [dict(), dict()]
                for pr in preds[(h, j)]:
                    if pr[0] == "src":
                        _, hpp, beta = pr
                        cells = initial_cells(hpp, beta)
                        for k in range(b):
                            local[hpp][beta * b + k] = cells[k]
                    else:
                        _, hpp, i = pr
                        c = contents[(hpp, i)]
                        for (beta, cells) in c[4]:
                            if beta in touched[hpp][j]:
                                for k in range(b):
                                    local[hpp][beta * b + k] = cells[k]
                state = state_start
                heads = list(heads_start)
                for s in range(s0, s1):
                    reads = []
                    for hpp in range(p):
                        cell = heads[hpp]
                        beta = block_index_of(cell, b)
                        if beta not in touched[hpp][j]:
                            raise FailGraph(f"read outside provided blocks: tape {hpp} block {beta} step {s}")
                        reads.append(local[hpp].get(cell, 0))
                    new_state, writes, moves = tm.delta(state, tuple(reads))
                    for hpp in range(p):
                        cell = heads[hpp]
                        beta = block_index_of(cell, b)
                        if beta not in touched[hpp][j]:
                            raise FailGraph(f"write outside provided blocks: tape {hpp} block {beta} step {s}")
                        local[hpp][cell] = writes[hpp]
                        heads[hpp] += moves[hpp]
                    state = new_state
                for hpp in range(p):
                    if block_index_of(heads[hpp], b) != labels_block[hpp][j + 1]:
                        raise FailGraph(f"head block inconsistent with label at block {j} tape {hpp}")
                contents[(h, j)] = (h, j, state, tuple(heads),
                                    tuple((beta, cells_of(local[h], beta)) for beta in touched[h][j]))
        return contents

    contents = evaluate(preds_label, touched_label, block)
    bad = 0
    for h in range(p):
        for i in range(B):
            if contents[(h, i)] != content_from_trace(h, i):
                bad += 1
    oracle.check(bad == 0, f"graph evaluation == direct trace content at every node ({p * B} nodes, {bad} mismatches)")

    st_f = contents[(0, B - 1)][2]
    hd_f = contents[(0, B - 1)][3]
    ok = (st_f == final[0]) and (hd_f == final[1])
    oracle.check(ok, "final state + head positions from graph == direct simulation")
    bad = 0
    compared = 0
    for h in range(p):
        recon: dict[int, int] = {}
        if h == 0:
            for c in range(n):
                recon[c] = input_bits[c]
        for i in range(B):
            for (beta, cells) in contents[(h, i)][4]:
                for k in range(b):
                    recon[beta * b + k] = cells[k]
        allcells = set(recon) | set(final[2][h])
        for cell in allcells:
            compared += 1
            if recon.get(cell, 0) != final[2][h].get(cell, 0):
                bad += 1
    oracle.check(bad == 0, f"final tape contents from graph == direct simulation bit-for-bit ({compared} cells, {bad} mismatches)")

    detected = 0
    trials = 0
    for seed in range(6):
        rng2 = Lcg(9000 + seed)
        scrambled = [row[:] for row in m_labels]
        h = rng2.below(p)
        i = rng2.below(B)
        scrambled[h][i] += 1 if rng2.below(2) == 0 else -1
        sblock = [[0] * (B + 1) for _ in range(p)]
        for hh in range(p):
            sblock[hh][0] = block[hh][0]
            for ii in range(B):
                sblock[hh][ii + 1] = sblock[hh][ii] + scrambled[hh][ii]
        stouched = [[sorted(set((sblock[hh][ii], sblock[hh][ii + 1]))) for ii in range(B)] for hh in range(p)]
        spreds = build_edges(stouched)
        trials += 1
        try:
            c2 = evaluate(spreds, stouched, sblock)
            if c2[(0, B - 1)][2] != final[0] or c2[(0, B - 1)][3] != final[1]:
                detected += 1
        except FailGraph:
            detected += 1
    oracle.check(detected == trials, f"scrambled-label null: {detected}/{trials} scrambles detected (FAIL or wrong final config)")
    oracle.note(f"scrambled-label null: detected {detected}/{trials}")

    Q = tm.num_states()
    maxblock = max(block[h][i] for h in range(p) for i in range(B + 1))

    def content_bits(h: int, i: int) -> int:
        return (log2_ceil(p) + log2_ceil(B) + log2_ceil(Q)
                + p * log2_ceil(T + 1)
                + len(touched_label[h][i]) * (log2_ceil(maxblock + 1) + b))

    cbits = [content_bits(h, i) for h in range(p) for i in range(B)]
    sum_cbits = sum(cbits)
    max_cbits = max(cbits)
    encoding_bits = 2 * p * B + p * log2_ceil(B + 1)
    dprime = max_indeg
    bprime = max_cbits
    qf = 2
    while (1 << qf) < dprime * dprime * bprime * bprime:
        qf += 2
    t_reg = ceil_div(bprime, qf // 2)
    global_bits = (dprime + 1) * t_reg * qf
    m_field = (1 << qf) - 1
    per_level = log2_ceil(m_field) + log2_ceil(dprime) + 2
    local_bits = B * per_level + B * log2_ceil(dprime)
    scratch_bits = bprime + qf
    counter_bits = log2_ceil(B) + log2_ceil(b) + log2_ceil(T + 1)
    total = encoding_bits + sum_cbits + global_bits + local_bits + scratch_bits + counter_bits
    claimed = b + ceil_div(T, b) * max(1, log2_ceil(b))
    oracle.note(f"space bits: encoding={encoding_bits} contents_sum={sum_cbits} contents_max={max_cbits} "
                f"registers={global_bits} (qf={qf}, t_reg={t_reg}) local={local_bits} scratch={scratch_bits} counters={counter_bits}")
    oracle.note(f"space total={total} vs claimed term b+(t/b)*log2(b)={claimed} ratio={Fraction(total, claimed)}")
    enc_term = ceil_div(T, b) * max(1, log2_ceil(b))
    oracle.note(f"hidden-bit check: encoding {encoding_bits} vs (t/b)*log2(b) term {enc_term} ratio {Fraction(encoding_bits, enc_term)}")
    oracle.note(f"hidden-bit check: local stack {local_bits} vs (t/b)*log2(b) term {enc_term} ratio {Fraction(local_bits, enc_term)}")

    outgoing: dict[tuple[int, int], list[int]] = {}
    for (h, j), lst in preds_label.items():
        for pr in lst:
            if pr[0] == "node":
                outgoing.setdefault((pr[1], pr[2]), []).append(j)
    live_bits_max = 0
    for j in range(B):
        live = 0
        for h in range(p):
            for i in range(B):
                cons = outgoing.get((h, i), [])
                until = max(cons) if cons else i
                if i <= j <= until:
                    live += content_bits(h, i)
        if live > live_bits_max:
            live_bits_max = live
    oracle.note(f"liveness baseline: max simultaneous live content bits = {live_bits_max}")

    return {
        "T": T, "b": b, "B": B, "p": p, "Q": Q, "max_indeg": max_indeg,
        "max_cbits": max_cbits, "encoding_bits": encoding_bits,
        "total": total, "live_bits_max": live_bits_max,
    }


# ---------------------------------------------------------------------------
# Section D: matched nulls (lossy rings, scrambled DAG, baselines)
# ---------------------------------------------------------------------------

def f32_decode(u: int):
    s = (u >> 31) & 1
    e = (u >> 23) & 0xFF
    f = u & 0x7FFFFF
    if e == 0:
        return (s, -149, f)
    if e == 0xFF:
        return (s, 128, (1 << 23) | f)
    return (s, e - 150, (1 << 23) | f)


def round_shift_right(M: int, s: int) -> int:
    if s <= 0:
        return M << (-s)
    r = M & ((1 << s) - 1)
    q = M >> s
    half = 1 << (s - 1)
    if r > half or (r == half and (q & 1)):
        q += 1
    return q


def f32_encode(sign: int, M: int, E: int) -> int:
    if M == 0:
        return sign << 31
    Lb = M.bit_length()
    if Lb > 24:
        s = Lb - 24
        M = round_shift_right(M, s)
        E += s
        if M.bit_length() > 24:
            M >>= 1
            E += 1
    elif Lb < 24:
        M <<= (24 - Lb)
        E -= (24 - Lb)
    e_field = E + 150
    if e_field >= 255:
        return (sign << 31) | 0x7F800000
    if e_field <= 0:
        sh = -(E + 149)
        m_sub = round_shift_right(M, sh) if sh > 0 else (M << (-sh))
        if m_sub >= (1 << 23):
            return (sign << 31) | (1 << 23)
        return (sign << 31) | m_sub
    return (sign << 31) | (e_field << 23) | (M & 0x7FFFFF)


def f32_add_bits(ua: int, ub: int) -> int:
    sa, ea, ma = f32_decode(ua)
    sb, eb, mb = f32_decode(ub)
    if ma == 0 and mb == 0:
        return (sa & sb) << 31
    if ma == 0:
        return ub
    if mb == 0:
        return ua
    e = min(ea, eb)
    Ma = ma << (ea - e)
    Mb = mb << (eb - e)
    if sa == sb:
        return f32_encode(sa, Ma + Mb, e)
    if Ma >= Mb:
        return f32_encode(sa, Ma - Mb, e)
    return f32_encode(sb, Mb - Ma, e)


def f32_mul_bits(ua: int, ub: int) -> int:
    sa, ea, ma = f32_decode(ua)
    sb, eb, mb = f32_decode(ub)
    if ma == 0 or mb == 0:
        return (sa ^ sb) << 31
    return f32_encode(sa ^ sb, ma * mb, ea + eb)


def f32_div_bits(ua: int, ub: int) -> int:
    sa, ea, ma = f32_decode(ua)
    sb, eb, mb = f32_decode(ub)
    if ma == 0:
        return (sa ^ sb) << 31
    SH = 26
    num = ma << SH
    q = num // mb
    rem = num - q * mb
    Lb = q.bit_length()
    if Lb > 24:
        s = Lb - 24
        round_bit = (q >> (s - 1)) & 1
        sticky = (q & ((1 << (s - 1)) - 1)) != 0 or rem != 0
        q >>= s
        if round_bit and (sticky or (q & 1)):
            q += 1
        E = ea - eb - SH + s
    else:
        q <<= (24 - Lb)
        E = ea - eb - SH - (24 - Lb)
    if q >= (1 << 24):
        q >>= 1
        E += 1
    return f32_encode(sa ^ sb, q, E)


F32_VECTORS = [
    ("add", 1105138999, 3267231462, 3263576472),
    ("mul", 1105138999, 3267231462, 3307573449),
    ("div", 1105138999, 3267231462, 3197520499),
    ("add", 3258186239, 3260903025, 3267933240),
    ("mul", 3258186239, 3260903025, 1159441526),
    ("div", 3258186239, 3260903025, 1062212301),
    ("add", 1111305550, 1108171790, 1118127278),
    ("mul", 1111305550, 1108171790, 1154542581),
    ("div", 1111305550, 1108171790, 1068190811),
    ("add", 1117577008, 3265608055, 3229983856),
    ("mul", 1117577008, 3265608055, 3318382113),
    ("div", 1117577008, 3265608055, 3211988720),
    ("add", 3245988261, 3267105988, 3269152761),
    ("mul", 3245988261, 3267105988, 1152880665),
    ("div", 3245988261, 3267105988, 1042942354),
    ("add", 3261142769, 1065949291, 3260861998),
    ("mul", 3261142769, 1065949291, 3262190974),
    ("div", 3261142769, 1065949291, 3260164105),
    ("add", 3267191479, 3262180877, 3273321695),
    ("mul", 3267191479, 3262180877, 1169308839),
    ("div", 3267191479, 3262180877, 1070152524),
    ("add", 1106235562, 1091555344, 1109122137),
    ("mul", 1106235562, 1091555344, 1132902519),
    ("div", 1106235562, 1091555344, 1079341648),
    ("add", 3261048259, 1099879225, 3256368166),
    ("mul", 3261048259, 1099879225, 3296300275),
    ("div", 3261048259, 1099879225, 3225972450),
    ("add", 1115130716, 3267716743, 3256041906),
    ("mul", 1115130716, 3267716743, 3317621090),
    ("div", 1115130716, 3267716743, 3206579139),
    ("add", 1069547520, 1069547520, 1077936128),
    ("mul", 1069547520, 1069547520, 1074790400),
    ("div", 1069547520, 1069547520, 1065353216),
    ("add", 1036831949, 1045220557, 1050253722),
    ("mul", 1036831949, 1045220557, 1017370379),
    ("div", 1036831949, 1045220557, 1056964608),
    ("add", 1077936128, 1088421888, 1092616192),
    ("mul", 1077936128, 1088421888, 1101529088),
    ("div", 1077936128, 1088421888, 1054567863),
    ("add", 1065353216, 1077936128, 1082130432),
    ("mul", 1065353216, 1077936128, 1077936128),
    ("div", 1065353216, 1077936128, 1051372203),
    ("add", 1073741824, 1056964608, 1075838976),
    ("mul", 1073741824, 1056964608, 1065353216),
    ("div", 1073741824, 1056964608, 1082130432),
    ("add", 1123477881, 981668463, 1123478012),
    ("mul", 1123477881, 981668463, 1039980161),
    ("div", 1123477881, 981668463, 1206984703),
]

BITS_F32_ONE = 0x3F800000
BITS_F32_ZERO = 0x00000000
BITS_F32_1_5 = 0x3FC00000


class F32Ring:
    """Lossy 'field': IEEE binary32 via integer soft-float. Restoration must FAIL."""

    def __init__(self, m: int = 7) -> None:
        self.m = m
        self.opow = [BITS_F32_ONE]
        for _ in range(m):
            self.opow.append(f32_mul_bits(self.opow[-1], BITS_F32_1_5))

    def add(self, a: int, b: int) -> int:
        return f32_add_bits(a, b)

    def mul(self, a: int, b: int) -> int:
        return f32_mul_bits(a, b)

    def div(self, a: int, b: int) -> int:
        return f32_div_bits(a, b)

    def from_bit(self, bit: int) -> int:
        return BITS_F32_ONE if bit else BITS_F32_ZERO


class FixedRing:
    """Lossy fixed-point ring with truncating multiply/divide. Restoration must FAIL."""

    def __init__(self, w: int = 16, s: int = 8, m: int = 7) -> None:
        self.w = w
        self.s = s
        self.mask = (1 << w) - 1
        self.m = m
        omega = 3 << (s - 1)
        self.opow = [1 << s]
        for _ in range(m):
            self.opow.append(self.mul(self.opow[-1], omega))

    def add(self, a: int, b: int) -> int:
        return (a + b) & self.mask

    def mul(self, a: int, b: int) -> int:
        return ((a * b) >> self.s) & self.mask

    def div(self, a: int, b: int) -> int:
        if b == 0:
            return 0
        return ((a << self.s) // b) & self.mask

    def from_bit(self, bit: int) -> int:
        return (bit << self.s) & self.mask


def run_lossy_null(oracle: Oracle, ring, label: str, h: int) -> int:
    """Run the catalytic engine over a lossy ring; return mismatching-position count."""
    cfg = CatConfig(oracle, 2, 1, h, 5, ring)
    d = cfg.d
    b = cfg.b
    flat = (d + 1) * b
    regs = [[ring.from_bit(1)] * b for _ in range(d + 1)]
    for p in range(flat):
        regs[p // b][p % b] = ring.opow[p % (ring.m + 1)]
    initial_out = tuple(regs[d])
    events: list[tuple] = []

    def audit(u, depth, before, after, v):
        events.append((u, depth, before, after, v))

    cat_add(cfg, ring, 0, regs, 0, audit, 1000)
    bad = 0
    per_depth: dict[int, int] = {}
    for (u, depth, before, after, v) in events:
        for p in range(flat):
            if p >= d * b:
                exp = ring.add(before[p], ring.from_bit((v >> (p - d * b)) & 1))
            else:
                exp = before[p]
            if after[p] != exp:
                bad += 1
                per_depth[depth] = per_depth.get(depth, 0) + 1
    out = tuple(regs[d])
    v_root = cfg.direct[0]
    root_ok = all(out[j] == ring.add(initial_out[j], ring.from_bit((v_root >> j) & 1)) for j in range(b))
    oracle.note(f"{label} h={h}: events={len(events)} mismatching_positions={bad} "
                f"per_depth={dict(sorted(per_depth.items()))} root_value_correct={root_ok}")
    return bad


def dfs_stack_bits(cfg: CatConfig) -> int:
    """Exact bit cost of non-catalytic DFS evaluation with an explicit value stack."""
    d = cfg.d
    b = cfg.b
    id_bits = log2_ceil(cfg.N)
    idx_bits = max(1, log2_ceil(d))
    stack = [(0, 0, [])]
    max_bits = 0
    values: dict[int, int] = {}
    while stack:
        total = sum(id_bits + idx_bits + len(v) * b + 8 for (_, _, v) in stack)
        if total > max_bits:
            max_bits = total
        u, ci, vals = stack[-1]
        if not cfg.children[u]:
            values[u] = cfg.leaf_val[u]
            stack.pop()
            if stack:
                pu, pci, pvals = stack[-1]
                pvals.append(values[u])
                stack[-1] = (pu, pci + 1, pvals)
            continue
        if ci < len(cfg.children[u]):
            stack.append((cfg.children[u][ci], 0, []))
        else:
            fn = make_fn(cfg.kinds[u], d, b)
            values[u] = fn(tuple(vals))
            stack.pop()
            if stack:
                pu, pci, pvals = stack[-1]
                pvals.append(values[u])
                stack[-1] = (pu, pci + 1, pvals)
    return max_bits


def section_nulls(oracle: Oracle, will: dict) -> None:
    oracle.set_section("D: matched nulls + non-catalytic baselines")
    bad = 0
    for (op, ua, ub, expect) in F32_VECTORS:
        if op == "add":
            got = f32_add_bits(ua, ub)
        elif op == "mul":
            got = f32_mul_bits(ua, ub)
        else:
            got = f32_div_bits(ua, ub)
        if got != expect:
            bad += 1
    oracle.check(bad == 0, f"soft-float binary32 self-test vs {len(F32_VECTORS)} IEEE vectors ({bad} mismatches)")

    for h in (1, 2, 3):
        bad = run_lossy_null(oracle, F32Ring(7), "float32-lossy", h)
        oracle.check(bad > 0, f"float32 null h={h}: exact restoration failure detected ({bad} positions) -- null confirmed")
    for h in (1, 2, 3):
        bad = run_lossy_null(oracle, FixedRing(16, 8, 7), "fixedpoint-trunc", h)
        oracle.check(bad > 0, f"fixed-point null h={h}: exact restoration failure detected ({bad} positions) -- null confirmed")
    F = get_field(2)
    bad = run_lossy_null(oracle, F, "control-GF(4)", 2)
    oracle.check(bad == 0, f"control GF(4) h=2: zero restoration violations ({bad}) -- detector has teeth")

    # (b) scrambled causal DAG nulls on the catalytic tree (asymmetric gates)
    F3 = get_field(3)
    cfg = CatConfig(oracle, 2, 1, 3, 77, F3)
    rng = Lcg(4242)
    scrambled_children = [tuple(c) for c in cfg.children]
    rewired = 0
    for u in range(cfg.N):
        ch = cfg.children[u]
        if ch and cfg.level[u] < cfg.h:
            cand = [v for v in range(cfg.N) if cfg.level[v] == cfg.level[u] + 1 and v not in ch]
            if cand:
                ch = list(ch)
                ch[rng.below(len(ch))] = cand[rng.below(len(cand))]
                scrambled_children[u] = tuple(ch)
                rewired += 1
    oracle.check(rewired > 0, "scramble null: at least one child edge rewired")
    cfg2 = CatConfig(oracle, 2, 1, 3, 77, F3)
    cfg2.children = scrambled_children
    direct2 = [0] * cfg2.N
    for u in range(cfg2.N - 1, -1, -1):
        if not cfg2.children[u]:
            direct2[u] = cfg2.leaf_val[u]
        else:
            fn = make_fn(cfg2.kinds[u], 2, 1)
            direct2[u] = fn(tuple(direct2[c] for c in cfg2.children[u]))
    cfg2.direct = direct2
    mask_b = 1
    for u in range(cfg2.N):
        if not cfg2.children[u]:
            continue
        fn = make_fn(cfg2.kinds[u], 2, 1)
        n = cfg2.n
        size = 1 << n
        monos_per_bit = []
        for j in range(1):
            tab = [0] * size
            for a in range(size):
                xs = tuple((a >> r) & mask_b for r in range(2))
                tab[a] = (fn(xs) >> j) & 1
            c = tab[:]
            for k in range(n):
                bit = 1 << k
                for s in range(size):
                    if s & bit:
                        c[s] ^= c[s ^ bit]
            monos_per_bit.append([s for s in range(size) if c[s]])
        cfg2.fpolys[u] = monos_per_bit
    regs = make_pattern(cfg2, F3, "ones")
    initial2 = snapshot(regs)
    events: list[tuple] = []

    def audit(u, depth, before, after, v):
        events.append((u, depth, before, after, v))

    cat_add(cfg2, F3, 0, regs, 0, audit, 1000)
    final2 = snapshot(regs)
    v_root2 = direct2[0]
    ok = True
    for p in range(len(initial2)):
        if p >= 2:
            exp = F3.add(initial2[p], F3.from_bit((v_root2 >> (p - 2)) & 1))
        else:
            exp = initial2[p]
        if final2[p] != exp:
            ok = False
    oracle.check(ok, "scrambled-DAG null: engine self-consistent on rewired tree (restoration holds)")
    oracle.check((direct2[0] & 1) != (cfg.direct[0] & 1),
                 f"scrambled causal order changes root value (null detected): "
                 f"orig={cfg.direct[0] & 1} scrambled={direct2[0] & 1}")
    oracle.note(f"scrambled-DAG null: original root={cfg.direct[0]} rewired root={direct2[0]} rewired_edges={rewired}")

    cfg3 = CatConfig(oracle, 2, 1, 2, 78, F3)
    cfg3.children[0] = (0, cfg3.children[0][1])
    regs3 = make_pattern(cfg3, F3, "ones")
    initial3 = snapshot(regs3)
    raised = False
    try:
        cat_add(cfg3, F3, 0, regs3, 0, lambda *a: None, 40)
    except DepthExceeded:
        raised = True
    oracle.check(raised, "cycle null: depth limit abort raised")
    oracle.check(snapshot(regs3) != initial3, "cycle null: tape left modified after abort (restoration failure detected)")

    # (c) non-catalytic baselines
    cfgb = CatConfig(oracle, 2, 2, 4, 91, get_field(3))
    dfs_bits = dfs_stack_bits(cfgb)
    d = cfgb.d
    b = cfgb.b
    q = 3
    m = cfgb.m
    h = cfgb.h
    cat_bits = ((d + 1) * b * q
                + h * (log2_ceil(m) + log2_ceil(d) + 2)
                + h * log2_ceil(d)
                + b + q)
    oracle.note(f"baseline bits on d=2,b=2,h=4 tree: DFS-stack={dfs_bits} catalytic-logical={cat_bits}")
    oracle.check(dfs_bits > 0 and cat_bits > 0, "baseline bit counts computed")

    T = will["T"]
    p = will["p"]
    B = will["B"]
    cbits = will["max_cbits"]
    full_bits = T * p
    best_chk = None
    for k in range(1, B + 1):
        val = ceil_div(B, k) * cbits + k * (p * cbits + log2_ceil(B + 1))
        if best_chk is None or val < best_chk:
            best_chk = val
    oracle.note(f"Williams instance baselines: full-store={full_bits} checkpoint-best={best_chk} "
                f"liveness={will['live_bits_max']} catalytic-total={will['total']}")


# ---------------------------------------------------------------------------
# Section E: exact crossover t* scan (independent accounting model)
# ---------------------------------------------------------------------------


def content_bits_model(t: int, b: int, p: int, Q: int) -> int:
    B = ceil_div(t, b)
    maxblock = ceil_div(t, b)
    return (log2_ceil(p) + log2_ceil(B) + log2_ceil(Q)
            + p * log2_ceil(t + 1)
            + 2 * (log2_ceil(maxblock + 1) + b))


def s_cat(t: int, b: int, p: int, Q: int, dprime: int) -> int:
    B = ceil_div(t, b)
    bprime = content_bits_model(t, b, p, Q)
    qf = 2
    while (1 << qf) < dprime * dprime * bprime * bprime:
        qf += 2
    t_reg = ceil_div(bprime, qf // 2)
    global_bits = (dprime + 1) * t_reg * qf
    m_field = (1 << qf) - 1
    per_level = log2_ceil(m_field) + log2_ceil(dprime) + 2
    local = B * per_level + B * log2_ceil(dprime)
    scratch = bprime + qf
    encoding = 2 * p * B + p * log2_ceil(B + 1)
    return global_bits + local + scratch + encoding


def s_dfs(t: int, b: int, p: int, Q: int, dprime: int) -> int:
    B = ceil_div(t, b)
    bprime = content_bits_model(t, b, p, Q)
    return (B + 1) * (dprime * bprime + B * log2_ceil(dprime) + log2_ceil(dprime) + 8)


def s_chk(t: int, b: int, p: int, Q: int) -> int:
    B = ceil_div(t, b)
    bprime = content_bits_model(t, b, p, Q)
    best = None
    for k in range(1, B + 1):
        val = ceil_div(B, k) * bprime + k * (p * bprime + log2_ceil(B + 1))
        if best is None or val < best:
            best = val
    return best if best is not None else 0


def s_full(t: int, p: int) -> int:
    return t * p


def section_crossover(oracle: Oracle, will: dict) -> None:
    oracle.set_section("E: exact crossover t* scan (independent accounting model)")
    p = 3
    Q = 64
    dprime = 3 * p
    ts = [1 << k for k in range(4, 21)]
    rows = []
    t_star = None
    for t in ts:
        best = {}
        for name, fn in (("cat", lambda bb: s_cat(t, bb, p, Q, dprime)),
                         ("dfs", lambda bb: s_dfs(t, bb, p, Q, dprime)),
                         ("chk", lambda bb: s_chk(t, bb, p, Q))):
            bb_best = None
            val_best = None
            for bb in range(1, min(t, 1024) + 1):
                v = fn(bb)
                if val_best is None or v < val_best:
                    val_best = v
                    bb_best = bb
            best[name] = (bb_best, val_best)
        full = s_full(t, p)
        cat_v = best["cat"][1]
        others = min(best["dfs"][1], best["chk"][1], full)
        rows.append((t, best["cat"][0], cat_v, best["dfs"][1], best["chk"][1], full))
        if t_star is None and cat_v < others:
            t_star = t
    for (t, bb, cv, dv, kv, fv) in rows:
        if t in (1 << 8, 1 << 12, 1 << 16, 1 << 20) or t == t_star:
            oracle.note(f"t={t}: b*={bb} S_cat={cv} S_dfs={dv} S_chk={kv} S_full={fv}")
    oracle.note(f"crossover t* (first t with S_cat < min baselines, this accounting model) = {t_star}")
    oracle.check(t_star is not None, "crossover t* exists in scanned range")
    pred_lo = None
    pred_hi = None
    for k in range(2, 64):
        if (1 << k) >= k ** 3 and (1 << (k - 1)) < (k - 1) ** 3:
            pred_lo = 1 << (k - 1)
            pred_hi = 1 << k
            break
    oracle.note(f"unit-constant prediction (t = log2^3 t) t* in ({pred_lo}, {pred_hi}]; "
                f"constants shift it (sibling implementation reports 793 for its own block family)")
    T = will["T"]
    b = will["b"]
    model = s_cat(T, b, will["p"], will["Q"], will["max_indeg"])
    oracle.note(f"model validation: measured total={will['total']} model={model} (same order; constants differ by accounting choices)")


# ---------------------------------------------------------------------------
# Section F: black-box crosscheck of the sibling implementation (0-shared-code)
# ---------------------------------------------------------------------------

CORE_SHA_POSTED = "7ebc239507c7cb64e7deed63412352f509197c6c3b2edea81387dc17ec179809"
GRAPH_SHA_POSTED = "57dd343488f539329c05887b8f04afc836a671153ae6194090dbaa23b52885e0"


def load_module(name: str, path: str):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def ext_tree(d: int, b: int, h: int, seed: int):
    """My own tree in the sibling's node format: nodes[id] = (children, fn)."""
    rng = Lcg(seed)
    nodes: dict[int, tuple] = {}
    level: dict[int, int] = {}
    nodes[0] = ((), None)
    level[0] = 0
    frontier = [0]
    nxt_id = 1
    for lev in range(h):
        nxt = []
        for u in frontier:
            ch = []
            for _ in range(d):
                nodes[nxt_id] = ((), None)
                level[nxt_id] = lev + 1
                ch.append(nxt_id)
                nxt.append(nxt_id)
                nxt_id += 1
            kind = FN_KINDS[rng.below(len(FN_KINDS))]
            nodes[u] = (tuple(ch), make_fn(kind, d, b))
        frontier = nxt
    for u in frontier:
        v = rng.below(1 << b)
        nodes[u] = ((), (lambda xs, v=v: v))
    direct = {}

    def evald(u):
        if u not in direct:
            ch, fn = nodes[u]
            direct[u] = fn(tuple(evald(c) for c in ch)) if ch else fn(())
        return direct[u]

    evald(0)
    return nodes, 0, direct, level


def ext_tape(plan, d, pat, raw_bits=None):
    """Adversarial initial tape for the sibling evaluator (len d*words)."""
    m = plan.words
    size = plan.size
    limit = (1 << raw_bits) if raw_bits else size
    flat = d * m
    if pat == "ones":
        vals = [size - 1] * flat
    elif pat == "alt":
        w = max(1, (size - 1).bit_length())
        a = 0
        for k in range(0, w, 2):
            a |= 1 << k
        a &= size - 1
        bb = a ^ (size - 1)
        vals = [(a if i % 2 == 0 else bb) % limit for i in range(flat)]
    elif pat == "nearmax":
        vals = [(size - 1 - (i % 4)) % limit for i in range(flat)]
    elif pat == "walk":
        vals = [1 if i == flat // 2 else 0 for i in range(flat)]
    elif pat.startswith("prng"):
        rng = Lcg(int(pat[4:]))
        vals = [rng.below(limit) for _ in range(flat)]
    elif pat == "rawprng":
        rng = Lcg(999)
        vals = [rng.below(limit) for _ in range(flat)]
    else:
        raise ValueError(pat)
    return list(vals)


def check_ext_events(oracle, plan, events, direct, level, d, m, label):
    """Independent verification of every audit event of the sibling evaluator."""
    ring = plan.ring
    flat = (d + 1) * m
    bad_outside = 0
    bad_delta = 0
    bad_depth = 0
    first = ""
    for (u, depth, tgt, before, after) in events:
        if len(before) != flat or len(after) != flat:
            bad_outside += 1
            continue
        lo = tgt * m
        hi = lo + m
        for i in range(flat):
            if lo <= i < hi:
                continue
            if before[i] != after[i]:
                bad_outside += 1
                if not first:
                    first = f"node={u} depth={depth} tgt={tgt} pos={i}"
                break
        enc = plan.encode(direct[u])
        plus = tuple(ring.add(before[lo + j], enc[j]) for j in range(m))
        minus = tuple(ring.sub(before[lo + j], enc[j]) for j in range(m))
        got = tuple(after[lo:hi])
        if depth == 0:
            if got != plus:
                bad_delta += 1
        else:
            if got != plus and got != minus:
                bad_delta += 1
        if depth != level.get(u, -1):
            bad_depth += 1
    oracle.check(bad_outside == 0, lambda: f"{label}: {bad_outside} events with cross-block changes; first {first}")
    oracle.check(bad_delta == 0, f"{label}: {bad_delta} events with wrong target-slice translation")
    oracle.check(bad_depth == 0, f"{label}: {bad_depth} events with depth != tree level")


def section_crosscheck(oracle: Oracle) -> None:
    oracle.set_section("F: black-box crosscheck of sibling implementation (0-shared-code)")
    core_path = "catalytic_sqrt_space.py"
    graph_path = "catalytic_graph_inference.py"
    blocks_path = "williams_blocks.py"
    if not (os.path.exists(core_path) and os.path.exists(graph_path) and os.path.exists(blocks_path)):
        oracle.note("CROSSCHECK: sibling modules not all present; skipped")
        return
    core_sha = sha256_file(core_path)
    graph_sha = sha256_file(graph_path)
    blocks_sha = sha256_file(blocks_path)
    oracle.note(f"sibling sha256: core={core_sha}")
    oracle.note(f"sibling sha256: graph={graph_sha}")
    oracle.note(f"sibling sha256: blocks={blocks_sha}")
    oracle.check(core_sha == CORE_SHA_POSTED, "core file matches board-posted SHA-256 (seq 12)")
    oracle.check(graph_sha == GRAPH_SHA_POSTED, "graph file matches board-posted SHA-256 (seq 12)")

    core = load_module("sibling_core_probe", core_path)
    blocks = load_module("sibling_blocks_probe", blocks_path)
    graph = load_module("sibling_graph_probe", graph_path)

    # ---- F1: geometry + space formula re-derived from the public interface ----
    def my_geometry(b, d, chunk):
        m = ceil_div(b, chunk)
        tail = b - (m - 1) * chunk
        D = d * ((m - 1) * ((1 << chunk) - 1) + (1 << tail) - 1)
        return m, D + 1

    def my_bits(base, N):
        if base & (base - 1) == 0:
            w = (base - 1).bit_length()
            return w * L(N + 1)
        return (base - 1).bit_length()

    def my_space(b, d, h, chunk, base=2):
        m, N = my_geometry(b, d, chunk)
        bits = my_bits(base, N)
        return ((d + 1) * m * bits + d * b + h * L(2 * d * N)
                + L(h + 1) + L((2 * d + 1) * N + 2))

    bad = 0
    for (b, d, chunk, base) in ((1, 2, 1, 2), (2, 2, 1, 2), (2, 2, 2, 2), (3, 2, 1, 2),
                                (2, 3, 1, 2), (2, 2, 1, 4), (2, 2, 1, 8), (1, 2, 1, 7),
                                (2, 2, 1, 17), (1, 2, 1, 65521), (3, 1, 2, 2)):
        for h in (0, 1, 3, 7):
            try:
                plan = core.Plan(b, d, chunk, base)
            except Exception:
                continue
            m, N = my_geometry(b, d, chunk)
            if plan.words != m or plan.N != N:
                bad += 1
            if core.space(b, d, h, chunk, base) != my_space(b, d, h, chunk, base):
                bad += 1
    oracle.check(bad == 0, f"F1: Plan geometry + space() match independent re-derivation ({bad} mismatches)")

    # ---- F2: adversarial tape-restoration attack on evaluate / evaluate_raw ----
    ext_configs = [
        (1, 2, 1, 2, 4, 101),
        (2, 2, 1, 2, 3, 102),
        (2, 2, 2, 2, 3, 103),
        (2, 2, 1, 4, 3, 104),
        (2, 2, 1, 8, 2, 105),
        (1, 2, 1, 7, 3, 106),
        (2, 2, 1, 17, 2, 107),
        (1, 2, 1, 65521, 3, 108),
        (2, 3, 1, 2, 2, 109),
        (3, 2, 1, 2, 2, 110),
    ]
    pats = ["ones", "alt", "nearmax", "walk", "prng0", "prng1"]
    for (b, d, chunk, base, h, seed) in ext_configs:
        label = f"ext b={b} d={d} c={chunk} base={base} h={h}"
        try:
            plan = core.Plan(b, d, chunk, base)
        except Exception as e:
            oracle.note(f"{label}: Plan construction skipped ({type(e).__name__})")
            continue
        nodes, root, direct, level = ext_tree(d, b, h, seed)
        m = plan.words
        for pat in pats:
            tape = ext_tape(plan, d, pat)
            initial = tuple(tape)
            events = []

            def audit(u, depth, tgt, before, after):
                events.append((u, depth, tgt, before, after))

            try:
                result = core.evaluate(nodes, root, plan, tape, audit=audit)
            except Exception as e:
                oracle.check(False, f"{label}/{pat}: evaluate raised {type(e).__name__}: {str(e)[:100]}")
                continue
            oracle.check(result == direct[root], f"{label}/{pat}: root result {result} != independent direct {direct[root]}")
            oracle.check(tuple(tape) == initial, f"{label}/{pat}: borrowed tape NOT restored bit-for-bit")
            oracle.check(len(events) == core.calls(nodes, root, plan),
                         f"{label}/{pat}: audit events {len(events)} != calls() {core.calls(nodes, root, plan)}")
            check_ext_events(oracle, plan, events, direct, level, d, m, f"{label}/{pat}")
        if base & (base - 1) != 0:
            raw_bits = plan.ring.bits
            for pat in ("rawprng", "ones"):
                tape = ext_tape(plan, d, pat, raw_bits=raw_bits)
                initial = tuple(tape)
                events = []

                def audit2(u, depth, tgt, before, after):
                    events.append((u, depth, tgt, before, after))

                try:
                    result = core.evaluate_raw(nodes, root, plan, tape, audit=audit2)
                except Exception as e:
                    oracle.check(False, f"{label}/raw/{pat}: evaluate_raw raised {type(e).__name__}: {str(e)[:100]}")
                    continue
                oracle.check(result == direct[root], f"{label}/raw/{pat}: result != direct")
                oracle.check(tuple(tape) == initial, f"{label}/raw/{pat}: raw tape NOT restored bit-for-bit")

    # ---- F3: truncate_once negative control must break restoration ----
    plan = core.Plan(1, 2, 1, 2)
    nodes, root, direct, level = ext_tree(2, 1, 2, 555)
    tape = ext_tape(plan, 2, "prng3")
    initial = tuple(tape)
    try:
        core.evaluate(nodes, root, plan, tape, truncate_once=True)
        broken = tuple(tape) != initial
    except Exception:
        broken = True
    oracle.check(broken, "F3: truncate_once negative control detected (tape left modified)")

    # ---- F4: scalar_evaluate on small moduli ----
    for modulus in (2, 3, 5, 8):
        for (b, d, h, seed) in ((1, 2, 2, 201), (1, 2, 3, 202), (2, 2, 2, 203)):
            label = f"scalar mod={modulus} b={b} d={d} h={h}"
            nodes, root, direct, level = ext_tree(d, b, h, seed)
            rng = Lcg(seed + modulus)
            tape = [rng.below(modulus) for _ in range(d * b)]
            initial = tuple(tape)
            events = []

            def audit(u, depth, tgt, before, after):
                events.append((u, depth, tgt, before, after))

            try:
                result = core.scalar_evaluate(nodes, root, b, d, modulus, tape, audit=audit)
            except Exception as e:
                oracle.check(False, f"{label}: scalar_evaluate raised {type(e).__name__}: {str(e)[:100]}")
                continue
            oracle.check(result == direct[root], f"{label}: result {result} != direct {direct[root]}")
            oracle.check(tuple(tape) == initial, f"{label}: scalar tape NOT restored bit-for-bit")
            bad = 0
            for (u, depth, tgt, before, after) in events:
                lo = tgt * b
                hi = lo + b
                for i in range(len(before)):
                    if lo <= i < hi:
                        continue
                    if before[i] != after[i]:
                        bad += 1
                        break
            oracle.check(bad == 0, f"{label}: {bad} scalar events with cross-block changes")

    # ---- F5: Williams two-tape block machine ----
    def my_walk(x, k, B):
        """Independent simulator written from the public interface text."""
        mem = ({}, {})
        pos = [0, 0]
        direc = [1, 1]
        q = 0
        code = 0
        last_write = [0, 0]
        for step in range(k * B):
            i, j = pos
            a = mem[0].get(i, (x >> i) & 1 if i >= 0 else 0)
            bb = mem[1].get(j, 0)
            mem[0][i] = a ^ q ^ 1
            mem[1][j] = a ^ bb
            last_write[0] = i
            last_write[1] = j
            q ^= a ^ bb
            boundary = (step + 1) % k == 0
            if boundary:
                code |= q << (step // k)
            for head in range(2):
                if boundary and head == q:
                    direc[head] *= -1
                else:
                    pos[head] += direc[head]
        answer = 0
        for head in range(2):
            start = (pos[head] // k) * k
            for r in range(k):
                answer |= mem[head].get(start + r, 0) << (head * k + r)
        answer_lw = 0
        for head in range(2):
            start = (last_write[head] // k) * k
            for r in range(k):
                answer_lw |= mem[head].get(start + r, 0) << (head * k + r)
        return (code, answer), (code, answer_lw)

    mism = 0
    mism_lw = 0
    cases = 0
    for k in (1, 2, 3):
        for B in (1, 2, 3, 4, 5):
            for x in range(16):
                mine, mine_lw = my_walk(x, k, B)
                theirs = blocks.direct(x, k, B)
                cases += 1
                if mine != theirs:
                    mism += 1
                if mine_lw != theirs:
                    mism_lw += 1
    oracle.check(mism == 0, f"F5: independent walk simulator == sibling direct() on {cases} cases ({mism} mismatches; last-write variant mismatches={mism_lw})")
    if mism != 0 and mism_lw == 0:
        oracle.note("F5 FINDING: sibling direct() matches the last-written-block reading of the interface text, not the final-position reading")

    bad = 0
    trials = 0
    for k in (1, 2):
        for B in (1, 2, 3, 4):
            for x in range(8):
                code, expected = blocks.direct(x, k, B)
                for guess in range(1 << B):
                    got = blocks.trial(x, k, B, guess)
                    trials += 1
                    want = expected if guess == code else 1 << (2 * k)
                    if got != want:
                        bad += 1
    oracle.check(bad == 0, f"F5: trial() DP == direct()/FAIL on all {trials} (x,k,B,code) cases ({bad} wrong)")

    for (x, k, B) in ((0, 1, 4), (1, 2, 2), (5, 1, 3), (3, 2, 3)):
        code, expected = blocks.direct(x, k, B)
        plan = core.Plan(2 * k + 1, 2)
        for pat in ("ones", "prng7"):
            tape = ext_tape(plan, 2, pat)
            initial = tuple(tape)
            events = []

            def audit(u, depth, tgt, before, after):
                events.append((u, depth, tgt, before, after))

            got = blocks.trial(x, k, B, code, core, tape, audit=audit)
            oracle.check(got == expected, f"F5 catalytic trial x={x} k={k} B={B} {pat}: result != direct")
            oracle.check(tuple(tape) == initial, f"F5 catalytic trial x={x} k={k} B={B} {pat}: tape NOT restored")
            bad = 0
            w = plan.words
            for (u, depth, tgt, before, after) in events:
                lo = tgt * w
                hi = lo + w
                for i in range(len(before)):
                    if lo <= i < hi:
                        continue
                    if before[i] != after[i]:
                        bad += 1
                        break
            oracle.check(bad == 0, f"F5 catalytic trial x={x} k={k} B={B} {pat}: {bad} events with cross-block changes")
        tape = ext_tape(plan, 2, "ones")
        initial = tuple(tape)
        got = blocks.trial(x, k, B, code ^ 1, core, tape)
        oracle.check(got == 1 << (2 * k), f"F5 scrambled code x={x} k={k} B={B}: wrong code not rejected")
        oracle.check(tuple(tape) == initial, f"F5 scrambled code x={x} k={k} B={B}: tape NOT restored")
    for (x, k, B) in ((0, 1, 4), (1, 2, 2)):
        plan = core.Plan(2 * k + 1, 2)
        tape = ext_tape(plan, 2, "prng5")
        initial = tuple(tape)
        got = blocks.solve(x, k, B, core, tape)
        oracle.check(got == blocks.direct(x, k, B), f"F5 solve-with-core x={x} k={k} B={B}: != direct")
        oracle.check(tuple(tape) == initial, f"F5 solve-with-core x={x} k={k} B={B}: tape NOT restored")

    # ---- F6: deterministic graph inference ----
    rng = Lcg(31337)
    bad = 0
    cases = 0
    for _ in range(24):
        n = 1 + rng.below(4)
        r = 1 + rng.below(3)
        nev = rng.below(10)
        events_in = tuple((("skip", "put", "drop", "clear")[rng.below(4)], rng.below(n), rng.below(r), rng.below(n))
                          for _ in range(nev))
        path = tuple(rng.below(r) for _ in range(rng.below(5)))
        start = rng.below(n)
        case = (n, r, events_in, start, path)
        want = graph.direct(*case)
        for build in (graph.compile_graph, graph.balanced):
            nodes_g, root_g, b_g, d_g, h_g = build(*case)
            memo = {}

            def ev(u):
                if u not in memo:
                    ch, fn = nodes_g[u]
                    memo[u] = fn(tuple(ev(c) for c in ch)) if ch else fn(())
                return memo[u]
            if ev(root_g) != want:
                bad += 1
            plan = core.Plan(b_g, d_g)
            tape = ext_tape(plan, d_g, "prng11")
            initial = tuple(tape)
            evs = []

            def audit(u, depth, tgt, before, after):
                evs.append((u, depth, tgt, before, after))

            got = core.evaluate(nodes_g, root_g, plan, tape, audit=audit)
            cases += 1
            if got != want:
                bad += 1
            if tuple(tape) != initial:
                bad += 1
            w = plan.words
            for (u, depth, tgt, before, after) in evs:
                lo = tgt * w
                hi = lo + w
                for i in range(len(before)):
                    if lo <= i < hi:
                        continue
                    if before[i] != after[i]:
                        bad += 1
                        break
    oracle.check(bad == 0, f"F6: graph inference direct==compiled==catalytic on {cases} cases ({bad} mismatches)")

    n, r = 2, 1
    events_in = (("put", 0, 0, 1), ("put", 1, 0, 0))
    case = (n, r, events_in, 0, (0, 0))
    want = graph.direct(*case)
    nodes_g, root_g, b_g, d_g, h_g = graph.compile_graph(*case)
    ch, fn = nodes_g[root_g]
    if len(ch) >= 2:
        scr = dict(nodes_g)
        scr[root_g] = ((ch[1], ch[0]) + tuple(ch[2:]), fn)
        plan = core.Plan(b_g, d_g)
        tape = ext_tape(plan, d_g, "ones")
        initial = tuple(tape)
        got = core.evaluate(scr, root_g, plan, tape)
        detected = (got != want) or (tuple(tape) != initial)
        oracle.check(detected, f"F6 scrambled-DAG null detected (got={got} want={want} restored={tuple(tape) == initial})")
    else:
        oracle.note("F6 scrambled-DAG null: root arity < 2, skipped")

    bad = 0
    for h in (1, 2, 3, 6, 10):
        for w in (3, 8, 16):
            clean, dirty = graph.cliff(h, w)
            if clean != (0,) * h + (1,):
                bad += 1
            for i in range(h + 1):
                expect = ((-1) ** (h - i + 1)) * (2 ** (h - i))
                if (dirty[i] - clean[i]) % (1 << w) != expect % (1 << w):
                    bad += 1
            if clean == dirty:
                bad += 1
    oracle.check(bad == 0, f"F6: precision-cliff law clean/dirty verified ({bad} violations)")

    edges = ((), (), (), (0, 2), (1, 3), (0, 4))
    witness = {i: (c, (lambda xs: sum(xs) % 2)) for i, c in enumerate(edges)}

    def my_pebble_frontier(nodes, root):
        idx = {v: j for j, v in enumerate(nodes)}
        bit = {v: 1 << j for v, j in idx.items()}
        deps = {v: sum(bit[u] for u in set(nodes[v][0])) for v in nodes}
        frontier = set()
        stack = [(0, 0, 0)]
        seen = set()
        while stack:
            s, peak, cost = stack.pop()
            key = (s, peak, cost)
            if key in seen:
                continue
            seen.add(key)
            if s & bit[root]:
                if not any(a <= peak and c <= cost for a, c in frontier):
                    frontier.difference_update({(a, c) for a, c in frontier if a >= peak and c >= cost})
                    frontier.add((peak, cost))
                continue
            for v in nodes:
                if s & bit[v]:
                    stack.append((s ^ bit[v], peak, cost))
                elif not (deps[v] & ~s):
                    ns = s | bit[v]
                    stack.append((ns, max(peak, ns.bit_count()), cost + 1))
        return tuple(sorted(frontier))

    mine = my_pebble_frontier(witness, 5)
    theirs = graph.pebble(witness, 5)
    oracle.note(f"F6 pebbling frontier: independent={mine} sibling={theirs}")
    oracle.check(mine == theirs, "F6: independent black-pebbling frontier == sibling pebble() on witness DAG")

    # ---- F7: independent crossover / optimum scan ----
    def my_block_space(t, k, chunk):
        B = ceil_div(t, k)
        return B + my_space(2 * k + 1, 2, B - 1, chunk)

    def my_optimum(t):
        best = (my_block_space(t, 1, 1), 1, 1)
        k = 1
        while k <= t:
            if 3 * (2 * k + 1) > best[0]:
                break
            for c in range(1, 2 * k + 2):
                v = my_block_space(t, k, c)
                if v < best[0]:
                    best = (v, k, c)
            k += 1
        return best

    bad = 0
    for t in list(range(1, 61)) + [793, 1000, 10000]:
        mine_opt = my_optimum(t)
        theirs_opt = core.optimum(t)
        if mine_opt != theirs_opt:
            bad += 1
            if bad <= 3:
                oracle.note(f"F7 optimum mismatch t={t}: independent={mine_opt} sibling={theirs_opt}")
    oracle.check(bad == 0, f"F7: independent optimum() == sibling optimum() on 63 durations ({bad} mismatches)")

    t = 1
    while my_optimum(t)[0] >= t:
        t += 1
        if t > 5000:
            break
    oracle.check(t == 793, f"F7: independent first-t scan gives crossover t*={t} (sibling claims 793)")
    oracle.check(core.crossover() == 793, f"F7: sibling crossover() = {core.crossover()} (claimed 793)")
    oracle.check(core.optimum(10000) == (3129, 92, 6), f"F7: optimum(10000) = {core.optimum(10000)} (board claim (3129,92,6))")
    oracle.note(f"F7: independent optimum(793)={my_optimum(793)} optimum(10000)={my_optimum(10000)} crossover t*={t}")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def main() -> int:
    oracle = Oracle()
    try:
        src_hash = sha256_file(__file__)
    except OSError:
        src_hash = "unavailable"
    oracle.note(f"script sha256: {src_hash}")

    section_field_identity(oracle)
    section_catalytic(oracle)
    will = section_williams(oracle)
    section_nulls(oracle, will)
    section_crossover(oracle, will)
    section_crosscheck(oracle)

    out: list[str] = []
    out.extend(oracle.notes)
    out.append(f"== summary: checks={oracle.checks} failures={len(oracle.failures)}")
    for f in oracle.failures:
        out.append("[FAIL] " + f)
    out.append("RESULT: " + ("ALL CHECKS PASSED" if not oracle.failures else "FAILURES PRESENT"))
    body = "\n".join(out)
    print(body)
    print("report sha256: " + hashlib.sha256(body.encode("utf-8")).hexdigest())
    return 0 if not oracle.failures else 1


if __name__ == "__main__":
    sys.exit(main())
