"""Round 3 independent exact verification oracle over Z, Q, and Q[i].

Zero shared code or imports from Round 1 or Round 2 scripts.
Zero floating-point literals, zero complex literals, zero bare asserts.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
import sys


_COUNTS = Counter()
_WITNESSES = {}


def check(group, ok, detail=""):
    if not ok:
        raise RuntimeError(f"Round 3 check failed in {group} (#{_COUNTS[group] + 1}): {detail}")
    _COUNTS[group] += 1


def record(group, payload):
    _WITNESSES[group] = payload


class GaussRat:
    """Exact Gaussian rational a + b*i over Q."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __eq__(self, other):
        o = other if isinstance(other, GaussRat) else GaussRat(other)
        return self.a == o.a and self.b == o.b

    def __neg__(self):
        return GaussRat(-self.a, -self.b)

    def __add__(self, other):
        o = other if isinstance(other, GaussRat) else GaussRat(other)
        return GaussRat(self.a + o.a, self.b + o.b)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = other if isinstance(other, GaussRat) else GaussRat(other)
        return GaussRat(self.a - o.a, self.b - o.b)

    def __rsub__(self, other):
        o = other if isinstance(other, GaussRat) else GaussRat(other)
        return GaussRat(o.a - self.a, o.b - self.b)

    def __mul__(self, other):
        o = other if isinstance(other, GaussRat) else GaussRat(other)
        return GaussRat(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other):
        return self.__mul__(other)

    def conj(self):
        return GaussRat(self.a, -self.b)

    def abs_sq(self):
        return self.a * self.a + self.b * self.b

    def inv(self):
        ns = self.abs_sq()
        if ns == 0:
            raise ZeroDivisionError("GaussRat inverse of zero")
        return GaussRat(self.a * Fraction(1, ns), -self.b * Fraction(1, ns))


def gr(x):
    return x if isinstance(x, GaussRat) else GaussRat(x)


def frac_div(p, q):
    """Exact division in Q without using '/' on raw ints that could yield float."""
    pf, qf = Fraction(p), Fraction(q)
    return pf * Fraction(qf.denominator, qf.numerator)


def mat_zero(rows, cols):
    return [[GaussRat(0) for _ in range(cols)] for _ in range(rows)]


def mat_id(n):
    return [[GaussRat(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_dag(M):
    r, c = len(M), len(M[0])
    return [[gr(M[i][j]).conj() for i in range(r)] for j in range(c)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = mat_zero(r, c)
    for i in range(r):
        for j in range(c):
            s = GaussRat(0)
            for t in range(k):
                s = s + gr(A[i][t]) * gr(B[t][j])
            out[i][j] = s
    return out


def mat_add(A, B):
    return [[gr(A[i][j]) + gr(B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[gr(A[i][j]) - gr(B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_vec(A, v):
    return [sum((gr(A[i][j]) * gr(v[j]) for j in range(len(v))), GaussRat(0)) for i in range(len(A))]


def vec_inner(u, v):
    return sum((gr(u[i]).conj() * gr(v[i]) for i in range(len(u))), GaussRat(0))


def vec_outer(u, v):
    return [[gr(u[i]) * gr(v[j]).conj() for j in range(len(v))] for i in range(len(u))]


def hopf_bloch(psi):
    """Project nonzero spinor psi in Q[i]^2 onto S^2(Q)."""
    z0, z1 = gr(psi[0]), gr(psi[1])
    d = z0.abs_sq() + z1.abs_sq()
    check("HOPF", d > 0, "zero spinor")
    inv_d = Fraction(1, d)
    prod = z0.conj() * z1
    sx = 2 * prod.a * inv_d
    sy = 2 * prod.b * inv_d
    sz = (z0.abs_sq() - z1.abs_sq()) * inv_d
    check("HOPF", sx * sx + sy * sy + sz * sz == Fraction(1), "not unit Bloch vector")
    return (sx, sy, sz)


# ---------------------------------------------------------------------------
# R3-A: Independent Astra Gate C1 (4-state binary machines, all 15 partitions)
# ---------------------------------------------------------------------------

def canon_tuple(seq):
    seen = {}
    out = []
    for x in seq:
        if x not in seen:
            seen[x] = len(seen)
        out.append(seen[x])
    return tuple(out)


def all_set_partitions(n):
    """Generate all canonical set partitions of {0..n-1} (Bell(4) = 15)."""
    res = []

    def backtrack(idx, cur, next_id):
        if idx == n:
            res.append(tuple(cur))
            return
        for cid in range(next_id):
            cur.append(cid)
            backtrack(idx + 1, cur, next_id)
            cur.pop()
        cur.append(next_id)
        backtrack(idx + 1, cur, next_id + 1)
        cur.pop()

    backtrack(0, [], 0)
    return res


def horizon_seq(span, q):
    seq = []
    d = span
    while d > 0:
        seq.append(d)
        d = (d * q.numerator) // q.denominator
    return seq


def equivalence_chain(trans, n_states, h):
    """E_0 = identity, E_{j+1}(s,t) iff for all a, T_a(s) E_j T_a(t)."""
    chain = [tuple(range(n_states))]
    for _ in range(h):
        prev = chain[-1]
        sigs = [tuple(prev[t[s]] for t in trans) for s in range(n_states)]
        chain.append(canon_tuple(sigs))
    return chain


def run_word(trans, s, word):
    cur = s
    for a in word:
        cur = trans[a][cur]
    return cur


def test_r3a_gate_c1_four_state():
    """Independently verify Astra Gate C1 on structured + sampled 4-state machines & all 15 partitions."""
    parts4 = all_set_partitions(4)
    check("R3A", len(parts4) == 15, "Bell(4) must be 15")

    # Diverse representative 4-state binary transition tables covering:
    # resets, partial synchronizers, permutations, shift registers, absorbing branches, cycles.
    machines = [
        ((0, 0, 0, 0), (1, 1, 1, 1)),  # H=1 total reset
        ((1, 2, 3, 0), (0, 1, 2, 3)),  # permutation + identity (never merges)
        ((1, 2, 3, 3), (0, 0, 1, 2)),  # 4-state chain
        ((0, 2, 0, 2), (1, 3, 1, 3)),  # 2-bit shift register (|Q/E_1|=2, |Q/E_2|=1)
        ((1, 1, 3, 3), (2, 3, 2, 3)),  # 2-block swap/merge
        ((0, 1, 0, 1), (2, 2, 3, 3)),  # non-trivial E_1 != E_2
        ((2, 3, 2, 3), (0, 2, 1, 3)),  # partial synchronizer
        ((1, 2, 0, 3), (3, 3, 3, 3)),  # letter 1 resets, letter 0 cycles {0,1,2}
        ((0, 0, 1, 2), (1, 2, 3, 3)),  # monotone clamp
        ((0, 1, 2, 2), (1, 0, 3, 3)),  # two components, one merges
        ((1, 0, 3, 2), (0, 2, 1, 3)),  # Klein/dihedral mixing
        ((2, 2, 0, 1), (3, 3, 1, 0)),  # period-2 collapse into {0,1}
    ]

    for trans in machines:
        for span in (1, 2, 3, 7):
            for q in (Fraction(1, 2), Fraction(2, 3), Fraction(3, 4)):
                ds = horizon_seq(span, q)
                h = len(ds)
                chain = equivalence_chain(trans, 4, h)
                eh = chain[h]
                words_h = list(product(range(2), repeat=h))
                # Direct definition of E_H from all length-H words
                direct_eh = canon_tuple(
                    tuple(run_word(trans, s, w) for w in words_h) for s in range(4)
                )
                check("R3A", eh == direct_eh, "chain E_H != direct word E_H")

                # Exhaustively check all 15 partitions for valid autonomous protected quotients
                admissible_sizes = []
                for p in parts4:
                    aut_ok = True
                    eh_ok = True
                    for i, j in combinations(range(4), 2):
                        if p[i] == p[j]:
                            if any(p[t[i]] != p[t[j]] for t in trans):
                                aut_ok = False
                            if eh[i] != eh[j]:
                                eh_ok = False
                    if aut_ok and eh_ok:
                        admissible_sizes.append(len(set(p)))
                check("R3A", min(admissible_sizes) == len(set(eh)), "autonomous min != |Q/E_H|")

                # Verify explicit nested integer construction on {0..span}^m
                # Levels j=0..h-1 map child in E_j within parent in E_{j+1} at scale ds[h-1-j]
                coords = [[] for _ in range(4)]
                for j in range(h):
                    scale_j = ds[h - 1 - j]
                    child_map = {}
                    for s in range(4):
                        par = chain[j + 1][s]
                        ch = chain[j][s]
                        bucket = child_map.setdefault(par, {})
                        if ch not in bucket:
                            bucket[ch] = len(bucket)
                    width_j = (max(len(b) for b in child_map.values()) - 1).bit_length()
                    for s in range(4):
                        idx = child_map[chain[j + 1][s]][chain[j][s]]
                        for bit in range(width_j):
                            coords[s].append(scale_j if ((idx >> bit) & 1) else 0)
                # Check uniqueness of (eh[s], coords[s]) and sup-norm contraction
                joint = [(eh[s], tuple(coords[s])) for s in range(4)]
                check("R3A", len(set(joint)) == 4, "nested code not injective on Q")
                for i, j in combinations(range(4), 2):
                    if eh[i] == eh[j]:
                        d_now = max((abs(a - b) for a, b in zip(coords[i], coords[j])), default=0)
                        check("R3A", 0 < d_now <= span, "bad initial workspace separation")
                        for t in trans:
                            ni, nj = t[i], t[j]
                            check("R3A", eh[ni] == eh[nj], "autonomous transition broke E_H")
                            d_nxt = max((abs(a - b) for a, b in zip(coords[ni], coords[nj])), default=0)
                            check("R3A", d_nxt <= q * d_now, "workspace contraction violated")

    # Negative control: round-half-up of (3/4)*x fixes 0 and 1 (violates strict integer contraction)
    def round_half_up(x):
        y = x + Fraction(1, 2)
        return y.numerator // y.denominator

    check("R3A", round_half_up(Fraction(3, 4) * 0) == 0 and round_half_up(Fraction(3, 4) * 1) == 1,
          "3/4 fixed-point control failed")
    record("R3A", {"bell_4_partitions": 15, "machines_exhausted": len(machines), "c1_verified": True})


# ---------------------------------------------------------------------------
# R3-B: Non-Autonomous Repeater Theorem & Exact (H+1) Amplification Law
# ---------------------------------------------------------------------------

def test_r3b_non_autonomous_repeater():
    """Prove non-autonomous w->c repeater shatters |Q/E_H| AND hits sharp |C|^{H+1} >= |T_u(Q)| wall."""
    # Witness 1: 3-bit shift register (|Q|=8) at L=1, q=1/2 (H=1).
    # Autonomous bound: |Q/E_1| = 4 (2 bits). Non-autonomous repeater achieves |C|=2 (1 bit) with q=0!
    states3 = list(product((0, 1), repeat=3))
    # Map (x1, x2, x3) -> (c=x2, w=(x1, x3))
    enc3 = {s: (s[1], (s[0], s[2])) for s in states3}
    check("R3B", len(set(enc3.values())) == 8, "3-bit repeater bijection failed")
    # Autonomous E_1 classes: (x2, x3) -> 4 classes
    aut_e1 = {(s[1], s[2]) for s in states3}
    check("R3B", len(aut_e1) == 4, "3-bit autonomous |Q/E_1| != 4")
    # Check all 16 transitions and q=0 contraction on shared-c pairs
    for s in states3:
        c, w = enc3[s]
        check("R3B", w[0] == s[0], "3-bit output mismatch")
        for a in (0, 1):
            s_nxt = (s[1], s[2], a)
            c_nxt = w[1]
            w_nxt = (c, a)
            check("R3B", (c_nxt, w_nxt) == enc3[s_nxt], "3-bit repeater transition mismatch")
    for c_val in (0, 1):
        same_c = [enc3[s][1] for s in states3 if enc3[s][0] == c_val]
        for w1, w2 in combinations(same_c, 2):
            for a in (0, 1):
                w1_nxt, w2_nxt = (c_val, a), (c_val, a)
                dist_nxt = max(abs(w1_nxt[k] - w2_nxt[k]) for k in range(2))
                check("R3B", dist_nxt == 0, "3-bit workspace contraction not q=0")

    # Witness 2: Astra's B4 (n=12 delay + parity) on symmetric A8 (span L=254, q=1/2, H=8).
    # Autonomous bound: |Q/E_8| = 32 (5 bits). Non-autonomous repeater uses |C|=2 (1 bit!), 0 redundant states!
    n12 = 12
    h_a8 = 8
    size12 = 1 << (n12 + 1)  # 8192 states: top bit p, low 12 bits x_1..x_12 (x_1 MSB, x_12 LSB)

    def unpack_state(s, n):
        p = (s >> n) & 1
        # x_1 is oldest (bit n-1), x_n is newest (bit 0)
        xs = tuple((s >> (n - 1 - k)) & 1 for k in range(n))
        return p, xs

    def pack_state(p, xs):
        val = p << len(xs)
        for k, b in enumerate(xs):
            val |= b << (len(xs) - 1 - k)
        return val

    def encode_repeater_a8(p, xs, n, h):
        """Non-autonomous 1-bit repeater for n <= 2*h on shifted A8 grid {0..128} subset {0..254}."""
        # Stage 1 holds newest h bits (xs[n-h .. n-1]) at scales (1, 2, ..., 2^{h-1}), i.e.
        # index 0 = newest xs[n-1] at 2^{h-1}=128, index h-1 = xs[n-h] at 1.
        # Protected bit c = p ^ xs[n-h] (the bit about to leave Stage 1!).
        # Stage 2 holds oldest m2 = n - h bits as (p ^ xs[n-h-1], ..., p ^ xs[0])
        # at scales (128, 64, ..., 2^{h-m2}).
        m2 = n - h
        c = p ^ xs[n - h]
        st1 = tuple(xs[n - 1 - k] * (1 << (h - 1 - k)) for k in range(h))
        st2 = tuple((p ^ xs[n - h - 1 - k]) * (1 << (h - 1 - k)) for k in range(m2))
        return c, st1 + st2

    def step_repeater_a8(c, w, u, a, n, h):
        m2 = n - h
        st1 = w[:h]
        st2 = w[h:]
        # Protected feedback reads the two oldest bits of Stage 1: xs[n-h] (scale 1) and xs[n-h+1] (scale 2)
        x_leaving = 1 if st1[h - 1] != 0 else 0
        x_next_leaving = 1 if st1[h - 2] != 0 else 0
        c_nxt = c ^ u ^ x_leaving ^ x_next_leaving
        # Stage 1 strictly shifts right by 1, injecting newest a at 2^{h-1}=128
        st1_nxt = (a * (1 << (h - 1)),) + tuple(st1[k] // 2 for k in range(h - 1))
        # Stage 2 injects (c ^ u) at 128 (ZERO dependence on w!), shifts right by 1, XORs u via M_k - v
        first_st2 = (c ^ u) * (1 << (h - 1))
        rest_st2 = []
        for k in range(m2 - 1):
            half_val = st2[k] // 2
            scale_nxt = 1 << (h - 2 - k)
            rest_st2.append((scale_nxt - half_val) if u else half_val)
        st2_nxt = (first_st2,) + tuple(rest_st2)
        return c_nxt, st1_nxt + st2_nxt

    # Exhaustively verify ALL 8,192 states and ALL 32,768 transitions for n=12 on A8!
    seen_joint = set()
    by_c = {0: [], 1: []}
    for s in range(size12):
        p, xs = unpack_state(s, n12)
        c, w = encode_repeater_a8(p, xs, n12, h_a8)
        seen_joint.add((c, w))
        if len(by_c[c]) < 64:
            by_c[c].append(w)
        # Verify grid range inside {0..254} (shifted symmetric A8 {-127..127})
        check("R3B", all(0 <= coord <= 254 for coord in w), "coordinate outside A8 span")
        # Verify output b = p ^ x_1 from oldest Stage 2 word w[-1]
        out_bit = 1 if w[-1] != 0 else 0
        check("R3B", out_bit == (p ^ xs[0]), "n=12 repeater output mismatch")
        for u, a in product((0, 1), repeat=2):
            p_nxt = p ^ u
            xs_nxt = xs[1:] + (a,)
            s_nxt = pack_state(p_nxt, xs_nxt)
            c_nxt, w_nxt = step_repeater_a8(c, w, u, a, n12, h_a8)
            check("R3B", (c_nxt, w_nxt) == encode_repeater_a8(p_nxt, xs_nxt, n12, h_a8),
                  f"n=12 repeater transition mismatch at s={s}, u={u}, a={a}")
            # Verify all shifted coordinates were exact even integers (zero rounding loss)
            check("R3B", all(w[k] % 2 == 0 for k in range(h_a8 - 1)), "odd Stage-1 shift")
            check("R3B", all(w[h_a8 + k] % 2 == 0 for k in range(n12 - h_a8 - 1)), "odd Stage-2 shift")
    check("R3B", len(seen_joint) == size12, "n=12 repeater has redundant or colliding states")

    # Verify exact shared-c sup-norm contraction q=1/2 across sampled + extreme pairs
    for c_val in (0, 1):
        # Include extremal all-0 vs all-max workspace pair in same c_val
        w_min = tuple(0 for _ in range(n12))
        w_max = tuple(1 << (h_a8 - 1 - k) for k in range(h_a8)) + tuple(
            1 << (h_a8 - 1 - k) for k in range(n12 - h_a8)
        )
        sample_ws = [w_min, w_max] + by_c[c_val][:24]
        for w1, w2 in combinations(sample_ws, 2):
            d_now = max(abs(x - y) for x, y in zip(w1, w2))
            for u, a in product((0, 1), repeat=2):
                _, w1_n = step_repeater_a8(c_val, w1, u, a, n12, h_a8)
                _, w2_n = step_repeater_a8(c_val, w2, u, a, n12, h_a8)
                d_nxt = max(abs(x - y) for x, y in zip(w1_n, w2_n))
                check("R3B", 2 * d_nxt <= d_now, "n=12 shared-c contraction > 1/2")

    # Witness 3: Exact sharpness at n=16 (1 protected bit works, autonomous needs 9 bits = 512 states!)
    # vs impossibility wall at n=17 (|T_u(Q)| = 1024 > 2^{8+1} = 512 -> >= 2 protected bits!).
    n16 = 16
    stream = [(((i * i + 5 * i + 3) // 7) & 1, ((i * 3 + 1) // 2) & 1) for i in range(4096)]
    p_ref = 0
    xs_ref = [0] * n16
    c_rep, w_rep = encode_repeater_a8(0, tuple(xs_ref), n16, h_a8)
    for step_idx, (u, a) in enumerate(stream, 1):
        # Speculative rollback control every 256 steps
        if step_idx % 256 == 0:
            c_spec, w_spec = step_repeater_a8(c_rep, w_rep, u ^ 1, a ^ 1, n16, h_a8)
            check("R3B", (c_spec, w_spec) != step_repeater_a8(c_rep, w_rep, u, a, n16, h_a8),
                  "speculative branch collided")
        p_ref = p_ref ^ u
        xs_ref = xs_ref[1:] + [a]
        c_rep, w_rep = step_repeater_a8(c_rep, w_rep, u, a, n16, h_a8)
        check("R3B", (c_rep, w_rep) == encode_repeater_a8(p_ref, tuple(xs_ref), n16, h_a8),
              f"n=16 repeater diverged at step {step_idx}")
        check("R3B", (1 if w_rep[-1] != 0 else 0) == (p_ref ^ xs_ref[0]), "n=16 output mismatch")
    # Witness 3b: Exact sharpness at k=2 protected bits (|C|=4), n=25 delay+parity on A8 (H=8)!
    # Autonomous needs 1+17 = 18 protected bits (262,144 states!). Non-autonomous needs ONLY 2 bits (4 states)!
    # And at n=26, |T_u(Q)| = 2^19 > 4^9 = 2^18 -> strictly IMPOSSIBLE with 2 protected bits!
    n25 = 25

    def encode_rep2_a8(p, xs):
        # Stage 1 (8): xs[17..24] (newest xs[24] at 128 .. xs[17] at 1)
        # Relay c1 (1): xs[16]
        # Stage 2 (8): xs[8..15] (xs[15] at 128 .. xs[8] at 1)
        # Relay c2 (1): p ^ xs[8]
        # Stage 3 (8): (p ^ xs[7] .. p ^ xs[0]) at (128 .. 1)
        c1 = xs[16]
        c2 = p ^ xs[8]
        s1 = tuple(xs[24 - k] * (1 << (7 - k)) for k in range(8))
        s2 = tuple(xs[15 - k] * (1 << (7 - k)) for k in range(8))
        s3 = tuple((p ^ xs[7 - k]) * (1 << (7 - k)) for k in range(8))
        return (c1, c2), s1 + s2 + s3

    def step_rep2_a8(c_pair, w, u, a):
        c1, c2 = c_pair
        s1, s2, s3 = w[:8], w[8:16], w[16:24]
        x17_leaving = 1 if s1[7] != 0 else 0
        x8_leaving = 1 if s2[7] != 0 else 0
        x9_next = 1 if s2[6] != 0 else 0
        c1_nxt = x17_leaving
        c2_nxt = c2 ^ u ^ x8_leaving ^ x9_next
        s1_nxt = (a * 128,) + tuple(s1[k] // 2 for k in range(7))
        s2_nxt = (c1 * 128,) + tuple(s2[k] // 2 for k in range(7))
        s3_head = (c2 ^ u) * 128
        s3_tail = []
        for k in range(7):
            hv = s3[k] // 2
            sc = 1 << (6 - k)
            s3_tail.append((sc - hv) if u else hv)
        s3_nxt = (s3_head,) + tuple(s3_tail)
        return (c1_nxt, c2_nxt), s1_nxt + s2_nxt + s3_nxt

    p25 = 0
    xs25 = [0] * n25
    c25, w25 = encode_rep2_a8(0, tuple(xs25))
    collected25 = {(0, 0): [], (0, 1): [], (1, 0): [], (1, 1): []}
    for step_idx, (u, a) in enumerate(stream[:1024], 1):
        p25 = p25 ^ u
        xs25 = xs25[1:] + [a]
        c25, w25 = step_rep2_a8(c25, w25, u, a)
        check("R3B", (c25, w25) == encode_rep2_a8(p25, tuple(xs25)),
              f"n=25 2-bit repeater diverged at step {step_idx}")
        check("R3B", (1 if w25[-1] != 0 else 0) == (p25 ^ xs25[0]), "n=25 output mismatch")
        if len(collected25[c25]) < 12:
            collected25[c25].append(w25)
    for c_pair, ws in collected25.items():
        for w1, w2 in combinations(ws, 2):
            d_now = max(abs(x - y) for x, y in zip(w1, w2))
            for u, a in product((0, 1), repeat=2):
                _, w1_n = step_rep2_a8(c_pair, w1, u, a)
                _, w2_n = step_rep2_a8(c_pair, w2, u, a)
                d_nxt = max(abs(x - y) for x, y in zip(w1_n, w2_n))
                check("R3B", 2 * d_nxt <= d_now, "n=25 shared-c contraction > 1/2")

    # Exact non-autonomous lower bound check: |C|^{H+1} >= |T_u(Q)|
    for n_delay, min_c_nonaut, min_c_aut in [
        (12, 2, 32), (16, 2, 512), (17, 3, 1024), (25, 4, 262144), (26, 5, 524288)
    ]:
        tu_size = 1 << (1 + max(0, n_delay - h_a8))
        # Smallest integer C >= 1 with C^{H+1} >= tu_size (and C >= 2 if tu_size > 1)
        c_lb = 1
        while (c_lb ** (h_a8 + 1)) < tu_size:
            c_lb += 1
        check("R3B", c_lb == min_c_nonaut and tu_size == min_c_aut,
              f"bound mismatch at n={n_delay}: got {c_lb}, {tu_size}")

    # Witness 4: Exact bit budgets (digital null vs autonomous vs non-autonomous repeater)
    budgets = {
        "n12_A8": {"digital_null_bits": 13, "aut_prot_bits": 5, "aut_total_bits": 5 + 8 * 8,
                   "nonaut_prot_bits": 1, "nonaut_total_bits": 1 + 12 * 8},
        "n16_A8": {"digital_null_bits": 17, "aut_prot_bits": 9, "aut_total_bits": 9 + 8 * 8,
                   "nonaut_prot_bits": 1, "nonaut_total_bits": 1 + 16 * 8},
        "n17_A8_wall": {"tu_size": 1024, "max_1bit_trajectories": 512, "min_nonaut_states": 3},
        "n25_A8": {"digital_null_bits": 26, "aut_prot_bits": 18, "aut_total_bits": 18 + 8 * 8,
                   "nonaut_prot_bits": 2, "nonaut_total_bits": 2 + 24 * 8},
        "n26_A8_wall": {"tu_size": 524288, "max_2bit_trajectories": 262144, "min_nonaut_states": 5},
    }
    record("R3B", budgets)


# ---------------------------------------------------------------------------
# R3-C: Rounding-Mode Duality (Sticking-Floor Radius vs Truncation Drift)
# ---------------------------------------------------------------------------

def round_half_up_int(x):
    """Exact round-half-up for nonnegative rational x."""
    y = x + Fraction(1, 2)
    return y.numerator // y.denominator


def round_half_even_int(x):
    """Exact round-half-to-even for nonnegative rational x."""
    fl = x.numerator // x.denominator
    rem = x - fl
    if rem < Fraction(1, 2):
        return fl
    if rem > Fraction(1, 2):
        return fl + 1
    return fl if (fl % 2 == 0) else (fl + 1)


def test_r3c_sticking_floor_duality():
    """Verify exact sticking-floor radius R_stick(q) = floor(1 / (2*(1-q))) for round-half-up."""
    qs = [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(7, 8), Fraction(15, 16)]
    summary = {}
    for q in qs:
        r_formula = (Fraction(1, 2 * (1 - q))).numerator // (Fraction(1, 2 * (1 - q))).denominator
        # Find exact set of positive integer gaps g in 1..40 fixed by round_half_up(q * g) == g
        fixed_up = [g for g in range(1, 41) if round_half_up_int(q * g) == g]
        expected_up = list(range(1, r_formula + 1))
        check("R3C", fixed_up == expected_up, f"sticking floor mismatch at q={q}: {fixed_up} vs {expected_up}")
        # Under round-half-to-even, strict interior g < 1/(2(1-q)) is always fixed,
        # and exact boundary g = 1/(2(1-q)) is fixed iff g is even!
        fixed_even = [g for g in range(1, 41) if round_half_even_int(q * g) == g]
        exact_thresh = Fraction(1, 2 * (1 - q))
        expected_even = [
            g for g in range(1, r_formula + 1)
            if (Fraction(g) < exact_thresh) or (g % 2 == 0)
        ]
        check("R3C", fixed_even == expected_even, f"half-even floor mismatch at q={q}")
        # Under truncation floor(q * g), ZERO positive integers are fixed for any q < 1
        fixed_trunc = [g for g in range(1, 41) if ((q * g).numerator // (q * g).denominator) == g]
        check("R3C", fixed_trunc == [], f"truncation fixed positive integer at q={q}")
        summary[str(q)] = {"R_stick_half_up": r_formula, "fixed_half_even": fixed_even}
    record("R3C", summary)


# ---------------------------------------------------------------------------
# R3-D: SG-Hub v2 (Rank-1 Schur-Adapted Stiefel Dock + S5 Explosion + Zero-Safe WY)
# ---------------------------------------------------------------------------

def test_r3d_sghub_v2_and_zerosafe_wy():
    """Verify Rank-1 Schur-adapted dock recovers 100% of 1002001/2001 SNR, S5 m0->0 blowup, & WY."""
    # Exact nuisance covariance from SEIG-2 / Astra S1
    C = [[Fraction(1001, 10), Fraction(100)], [Fraction(100), Fraction(1001, 10)]]
    mu = [Fraction(1), Fraction(0)]
    det_C = C[0][0] * C[1][1] - C[0][1] * C[1][0]
    C_inv = [
        [frac_div(C[1][1], det_C), frac_div(-C[0][1], det_C)],
        [frac_div(-C[1][0], det_C), frac_div(C[0][0], det_C)],
    ]
    b_opt = [C_inv[0][0] * mu[0] + C_inv[0][1] * mu[1],
             C_inv[1][0] * mu[0] + C_inv[1][1] * mu[1]]

    def snr_of_dir(v):
        num = (v[0] * mu[0] + v[1] * mu[1]) ** 2
        den = (v[0] * (C[0][0] * v[0] + C[0][1] * v[1])
               + v[1] * (C[1][0] * v[0] + C[1][1] * v[1]))
        return frac_div(num, den)

    s_opt = snr_of_dir(b_opt)
    s_naive = snr_of_dir([Fraction(1), Fraction(0)])
    # Rank-1 Schur-adapted dock direction q_adapt proportional to b_opt = (1001, -1000)
    # Note: SNR is invariant to positive scaling of v, so normalized unit row q_adapt = b_opt / ||b_opt||
    # achieves the exact same rational SNR without requiring an irrational square root!
    q_adapt = [Fraction(1001), Fraction(-1000)]
    s_adapt = snr_of_dir(q_adapt)
    check("R3D", s_opt == Fraction(10010, 2001), "s_opt mismatch")
    check("R3D", s_naive == Fraction(10, 1001), "s_naive mismatch")
    check("R3D", s_adapt == s_opt, "Rank-1 Schur-adapted dock lost SNR!")
    check("R3D", frac_div(s_adapt, s_naive) == Fraction(1002001, 2001), "SNR recovery ratio mismatch")

    # Tall injective Soma dock Q in R^{3x2} with Q^T Q = I_2 preserves S^* for ALL future targets mu!
    Q_tall = [
        [Fraction(3, 5), Fraction(0)],
        [Fraction(4, 5), Fraction(0)],
        [Fraction(0), Fraction(1)],
    ]
    # Check Q^T Q = I_2
    QtQ = [[sum(Q_tall[k][i] * Q_tall[k][j] for k in range(3)) for j in range(2)] for i in range(2)]
    check("R3D", QtQ == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]], "Q_tall not isometric")
    # For any future target mu_f, pushing forward covariance C_hub = Q C Q^T and pulling back via Q^T
    # recovers exact C and exact mu_f!
    for mu_f in ([Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(3), Fraction(-7)]):
        mu_hub = [Q_tall[i][0] * mu_f[0] + Q_tall[i][1] * mu_f[1] for i in range(3)]
        mu_back = [sum(Q_tall[i][j] * mu_hub[i] for i in range(3)) for j in range(2)]
        check("R3D", mu_back == mu_f, "Tall Soma dock lost target component")

    # Astra S5 m_0 -> 0 upper-bound blowup witness:
    # One bin of total mass 1, merging two equiprobable histories with posteriors p1 = 0, p2 = 2/1000:
    # Bin mean q = 1/1000 => m_0 = 1/1000.
    # Exact B_2 = (1/2)*2*(0 - q)^2 + (1/2)*2*(2q - q)^2 = 2 q^2 = 2 / 10^6.
    # Exact KL_nats = (1/2)*0 + (1/2)*(2q * ln 2 + (1-2q) * ln((1-2q)/(1-q)))
    # Since ln((1-2q)/(1-q)) <= -q/(1-q) < 0, KL_nats <= q * ln 2 < q = 1/1000,
    # whereas S5 upper bound B_2 / m_0 = 2q = 2/1000 (here factor 2);
    # now take asymmetric rare spike: mass (1 - eps) at p1 = 0, mass eps at p2 = 1 => q = eps, m_0 = eps:
    # B_2 = 2 * eps * (1 - eps), so B_2 / m_0 = 2 * (1 - eps) -> 2 nats even as I_nats = H_2(eps) -> 0!
    eps = Fraction(1, 10000)
    b2_rare = 2 * eps * (1 - eps)
    s5_upper = frac_div(b2_rare, eps)
    # Exact upper bound on binary entropy H_2(eps) <= eps * (1 + ln(1/eps)); with ln(10000) < 10:
    # H_2(eps) < 11 / 10000, while s5_upper = 19998 / 10000 (> 1800x too loose!)
    check("R3D", s5_upper == Fraction(19998, 10000) and s5_upper > 1800 * Fraction(11, 10000),
          "S5 rare-spike looseness witness failed")

    # Zero-safe WY identity T = D C, C = (I + L_- D)^{-1}, T + T^* - T^* G T = C^* diag(l_i) C
    us = [
        [GaussRat(0), GaussRat(0)],  # zero key!
        [GaussRat(Fraction(3, 5)), GaussRat(0, Fraction(4, 5))],
        [GaussRat(Fraction(1, 2)), GaussRat(0)],  # non-unit key!
    ]
    bs = [GaussRat(1), GaussRat(1) - GaussRat(Fraction(1, 2)) * GaussRat(Fraction(5, 13), Fraction(12, 13)),
          GaussRat(0)]  # zero gate!
    n = len(us)
    U = [[us[j][i] for j in range(n)] for i in range(2)]
    G_mat = mat_mul(mat_dag(U), U)
    L_strict = [[G_mat[i][j] if i > j else GaussRat(0) for j in range(n)] for i in range(n)]
    D_mat = [[bs[i] if i == j else GaussRat(0) for j in range(n)] for i in range(n)]
    # Nilpotent inverse (I + L_- D)^{-1} = sum_{k=0}^{n-1} (-L_- D)^k
    step = [[-(mat_mul(L_strict, D_mat)[i][j]) for j in range(n)] for i in range(n)]
    C_mat = mat_id(n)
    pwr = mat_id(n)
    for _ in range(1, n):
        pwr = mat_mul(step, pwr)
        C_mat = mat_add(C_mat, pwr)
    T_mat = mat_mul(D_mat, C_mat)
    # Direct sequential product P = H_2 H_1 H_0
    P_seq = mat_id(2)
    l_diag = mat_zero(n, n)
    for i in range(n):
        uu = vec_outer(us[i], us[i])
        Hi = mat_sub(mat_id(2), [[bs[i] * uu[r][c] for c in range(2)] for r in range(2)])
        P_seq = mat_mul(Hi, P_seq)
        norm_u_sq = vec_inner(us[i], us[i]).a
        l_diag[i][i] = GaussRat(2 * bs[i].a - bs[i].abs_sq() * norm_u_sq)
    P_wy = mat_sub(mat_id(2), mat_mul(mat_mul(U, T_mat), mat_dag(U)))
    check("R3D", P_wy == P_seq, "zero-safe WY product mismatch")
    lhs_def = mat_sub(mat_add(T_mat, mat_dag(T_mat)), mat_mul(mat_mul(mat_dag(T_mat), G_mat), T_mat))
    rhs_def = mat_mul(mat_mul(mat_dag(C_mat), l_diag), C_mat)
    check("R3D", lhs_def == rhs_def, "zero-safe defect identity failed")

    # Homogenized affine carry (X, w) -> (A X + w B, w) commutes with arbitrary scalar rescale
    A1, B1 = GaussRat(Fraction(1, 2)), GaussRat(Fraction(3, 5))
    A2, B2 = GaussRat(Fraction(2, 3), Fraction(1, 3)), GaussRat(Fraction(-1, 4))
    X0, w0 = GaussRat(2), GaussRat(1)
    # Sequential unscaled
    X_ref = A2 * (A1 * X0 + B1) + B2
    for lam in (GaussRat(Fraction(1, 7)), GaussRat(3, -2)):
        X1, w1 = lam * (A1 * X0 + w0 * B1), lam * w0
        X2, w2 = A2 * X1 + w1 * B2, w1
        check("R3D", X2 * w2.inv() == X_ref, "homogenized affine carry failed scale invariance")

    record("R3D", {
        "rank1_adapted_snr": str(s_adapt),
        "naive_snr": str(s_naive),
        "snr_ratio": str(frac_div(s_adapt, s_naive)),
        "s5_rare_spike_upper_vs_h2_ratio_gt": 1800,
        "zero_safe_wy_verified": True,
    })


# ---------------------------------------------------------------------------
# R3-E: Exact Rational D4-Equivariant RK2-PCS + Demodulated Matched Strip
# ---------------------------------------------------------------------------

def pauli_dot(B):
    """Return B . sigma as 2x2 GaussRat matrix for B in Q^3."""
    bx, by, bz = B
    return [
        [GaussRat(bz), GaussRat(bx, -by)],
        [GaussRat(bx, by), GaussRat(-bz)],
    ]


def spinor_rational_pcs_step(psi, B, h, alpha_g, gamma_p):
    """Division-free, sqrt-free rational [1/1]^2 Pade SL(2,C) step:
    M(B) = (1 + z^2 ||B||^2) I + 2 z (B . sigma),  z = (h/4)*(alpha_g - i*gamma_p).
    Projects exactly onto S^2(Q) via Hopf map with ZERO square roots and ZERO B=0 singularity!
    """
    z = GaussRat(h * alpha_g * Fraction(1, 4), -h * gamma_p * Fraction(1, 4))
    b_sq = B[0] * B[0] + B[1] * B[1] + B[2] * B[2]
    c0 = GaussRat(1) + z * z * GaussRat(b_sq)
    c1 = GaussRat(2) * z
    bsig = pauli_dot(B)
    M = [
        [c0 + c1 * bsig[0][0], c1 * bsig[0][1]],
        [c1 * bsig[1][0], c0 + c1 * bsig[1][1]],
    ]
    return mat_vec(M, psi)


def test_r3e_rk2_pcs_and_demodulated_strip():
    """Verify exact D4-equivariant 1x-cost RK2-PCS on 4x4 lattice + carrier-demodulated strip."""
    # 1. Verify unconditional |a| < 1 for spinor_rational_pcs_step at arbitrary h*alpha*|B| (incl. 4, 10!)
    for x, g in product((Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4), Fraction(10)),
                        (Fraction(0), Fraction(1, 2), Fraction(2), Fraction(5))):
        # Eigenvalues on +/- n_hat are (1 +/- z|B|)^2, ratio a = ((1 - z|B|)/(1 + z|B|))^2
        # where z|B| = (x/4) - i*(x*g/4).
        zb = GaussRat(x * Fraction(1, 4), -x * g * Fraction(1, 4))
        denom_sq = (GaussRat(1) + zb).abs_sq()
        num_sq = (GaussRat(1) - zb).abs_sq()
        check("R3E", denom_sq > Fraction(1), "denominator vanished!")
        check("R3E", num_sq < denom_sq, f"unconditional contraction failed at x={x}, g={g}")

    # 2. Verify B = 0 gives exact identity (zero singularity!)
    psi0 = [GaussRat(3, 1), GaussRat(-2, 5)]
    check("R3E", spinor_rational_pcs_step(psi0, (Fraction(0), Fraction(0), Fraction(0)),
                                          Fraction(1, 2), Fraction(1), Fraction(2)) == psi0,
          "B=0 failed exact identity")

    # 3. Verify exact 2nd-order Taylor match to continuous LLG ODE for fixed B = (0, 0, 1):
    # At B=(0,0,1), a(h) = ((1 - z)/(1 + z))^2 with z = h(alpha - i*gamma)/4
    # = (1 - 2z + 2z^2 - ...)^2 = 1 - 4z + 8z^2 + O(h^3) = 1 - h(alpha-ig) + (1/2)h^2(alpha-ig)^2 + O(h^3)!
    # Check polynomial coefficients in exact Q[i] by expanding (1 - z)^2 vs (1 + z)^2 * (1 - 4z + 8z^2):
    # (1 + 2z + z^2)(1 - 4z + 8z^2) = 1 - 2z + z^2 + 12z^3 + 8z^4 => differs only at O(z^3) = O(h^3)!
    z_sym = GaussRat(Fraction(1, 7), Fraction(-2, 11))
    lhs_p = (GaussRat(1) - z_sym) * (GaussRat(1) - z_sym)
    rhs_p = ((GaussRat(1) + z_sym) * (GaussRat(1) + z_sym)
             * (GaussRat(1) - GaussRat(4) * z_sym + GaussRat(8) * z_sym * z_sym))
    diff_p = rhs_p - lhs_p
    z3 = z_sym * z_sym * z_sym
    check("R3E", diff_p == z3 * (GaussRat(12) + GaussRat(8) * z_sym), "O(h^3) Pade match failed")

    # 4. Exact D4-equivariance of simultaneous 2-stage RK2-PCS on a 4x4 board (16 spins on S^2(Q)!)
    L = 4
    stencil9 = [
        (0, 0, Fraction(-20, 6)),
        (1, 0, Fraction(4, 6)), (-1, 0, Fraction(4, 6)),
        (0, 1, Fraction(4, 6)), (0, -1, Fraction(4, 6)),
        (1, 1, Fraction(1, 6)), (1, -1, Fraction(1, 6)),
        (-1, 1, Fraction(1, 6)), (-1, -1, Fraction(1, 6)),
    ]

    def lap9_field(spins, g0):
        fields = []
        for i in range(L):
            for j in range(L):
                fx, fy, fz = Fraction(0), Fraction(0), Fraction(0)
                for dx, dy, w in stencil9:
                    ni, nj = i + dx, j + dy
                    if 0 <= ni < L and 0 <= nj < L:
                        sx, sy, sz = spins[L * ni + nj]
                        fx += g0 * w * sx
                        fy += g0 * w * sy
                        fz += g0 * w * sz
                fields.append((fx, fy, fz))
        return fields

    def rk2_pcs_step(psis, h, g0, alpha_g, gamma_p):
        spins0 = [hopf_bloch(p) for p in psis]
        B0 = lap9_field(spins0, g0)
        psis_mid = [spinor_rational_pcs_step(p, b, h * Fraction(1, 2), alpha_g, gamma_p)
                    for p, b in zip(psis, B0)]
        spins_mid = [hopf_bloch(p) for p in psis_mid]
        B_mid = lap9_field(spins_mid, g0)
        psis_out = [spinor_rational_pcs_step(p, b, h, alpha_g, gamma_p)
                    for p, b in zip(psis, B_mid)]
        spins_out = [hopf_bloch(p) for p in psis_out]
        return psis_out, spins_out

    # Create 16 asymmetric rational spinors on 4x4 board
    psis_init = [
        [GaussRat(i + 1, j - 1), GaussRat(2 * j + 1, -(i + 2))]
        for i in range(L) for j in range(L)
    ]
    h_step, g0, alpha_g, gamma_p = Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(3, 5)
    _, spins_step = rk2_pcs_step(psis_init, h_step, g0, alpha_g, gamma_p)

    # Check exact D4 equivariance across all 8 group elements!
    for rot in range(4):
        for flip in (0, 1):
            perm = []
            for i in range(L):
                for j in range(L):
                    x, y = i, j
                    for _ in range(rot):
                        x, y = y, L - 1 - x
                    if flip:
                        y = L - 1 - y
                    perm.append(L * x + y)
            psis_perm = [psis_init[perm[k]] for k in range(L * L)]
            _, spins_perm_step = rk2_pcs_step(psis_perm, h_step, g0, alpha_g, gamma_p)
            spins_step_perm = [spins_step[perm[k]] for k in range(L * L)]
            check("R3E", spins_perm_step == spins_step_perm, f"RK2-PCS broke D4 at ({rot},{flip})")

    # 5. Carrier-demodulated matched-modal-gain strip (repaired Astra G1-G2!):
    # c = (3 + 4i)/20 = (1/4) * e_c where e_c = (3 + 4i)/5 (unit rational carrier!)
    c = GaussRat(Fraction(3, 20), Fraction(4, 20))
    e_c_inv = GaussRat(Fraction(3, 5), Fraction(-4, 5))
    c_abs = Fraction(1, 4)
    t_sq = Fraction(1, 16)
    alpha_s = Fraction(3, 20)
    demod_ratios = {}
    for n in (6, 8, 10, 12, 16, 24):
        d = n - 1
        k_half = n // 2
        # Exact G_A = c^d * (n - 2*d*c), G_B = t^{k_half} * (n*alpha/t - 2*d)
        c_pow = GaussRat(1)
        demod_pow = GaussRat(1)
        for _ in range(d):
            c_pow = c_pow * c
            demod_pow = demod_pow * e_c_inv
        G_A = c_pow * (GaussRat(n) - GaussRat(2 * d) * c)
        G_B = (t_sq ** k_half) * (n * frac_div(alpha_s, t_sq) - 2 * d)
        G_A_demod = demod_pow * G_A
        # Exact analytical closed form: Re(G_A_demod) / |c|^d == (7n + 3)/10, G_B / |c|^d == (n + 5)/10
        scale_d = c_abs ** d
        check("R3E", frac_div(G_A_demod.a, scale_d) == Fraction(7 * n + 3, 10), "demod Re(G_A) mismatch")
        check("R3E", frac_div(G_B, scale_d) == Fraction(n + 5, 10), "G_B mismatch")
        ratio = frac_div(G_A_demod.a, G_B)
        check("R3E", ratio == Fraction(7 * n + 3, n + 5) and ratio > 1, "demod strip failed to beat G_B")
        demod_ratios[str(n)] = str(ratio)

    record("R3E", {
        "rk2_pcs_d4_exact_8_of_8": True,
        "rk2_pcs_order_h3_exact": True,
        "demodulated_strip_ratios": demod_ratios,
    })


def main():
    test_r3a_gate_c1_four_state()
    test_r3b_non_autonomous_repeater()
    test_r3c_sticking_floor_duality()
    test_r3d_sghub_v2_and_zerosafe_wy()
    test_r3e_rk2_pcs_and_demodulated_strip()
    report = {
        "arithmetic": "Z,Q,Q[i]",
        "checks_total": sum(_COUNTS.values()),
        "groups": len(_COUNTS),
        "predicates": dict(sorted(_COUNTS.items())),
        "status": "PASS",
        "witnesses": _WITNESSES,
    }
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
