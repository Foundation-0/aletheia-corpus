#!/usr/bin/env python3
"""verify_avian_loxo_rel.py — exact-arithmetic verifier, swarm avians-loxo-rel-async-compute.

Role: flash-loxo-verify. Collaborators: flash-avian-physics, astra-sync-unifier.

Hygiene contract (enforced by section H at runtime):
- 100 percent exact stdlib int / Fraction arithmetic; zero inexact literals;
  zero inexact builtins; no lone slash operator (int div uses double slash).
- Zero bare verification statements that the -O flag would strip; every check
  is a real function call that survives optimization.
- Deterministic stdout, byte-identical under -I -B, -I -O -B, -I -B -W error;
  zero bytes on stderr; sys.dont_write_bytecode set (no cache directories).

Sections:
A  Discrete graph-Laplacian transport: second-order symplectic leapfrog vs
   first-order diffusion. Exact wave-front arrival times on paths, rings and
   grids (linear vs quadratic scaling), exact critical damping threshold
   gamma-star = 2 sqrt(a) - a per mode, graph-level dead-beat consensus on K5,
   and CFL stability walls where diffusion beats wave transport.
B  Rational Cayley SO(3) and quaternion SU(2) non-abelian holonomy vs abelian
   RoPE SO(2): reordered intervals collide 100 percent in SO(2) and separate
   exactly in SO(3) and SU(2); closed-loop commutator holonomy. B6 v2
   witnesses: diamond ABv vs BAv with gap^2 + front^2 = 4||v||^2, same-axis
   commuting Cayley control, pure-gauge C_3 loop telescoping to identity,
   quaternion reorder z-components +16/25 vs -16/25.
C  Exact async-inference speculation vs sync-barrier latency crossovers, and
   ringing-overshoot counterexamples where the overdamped regime wins.
"""
import sys
sys.dont_write_bytecode = True
import hashlib
from pathlib import Path

from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt

RESULTS = []
REG = []
TABLES = {}
I3 = [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)]


def rec(x):
    REG.append(x)
    return x


def check(section, name, ok):
    ok = bool(ok)
    RESULTS.append((section, name, ok))
    print(('ok   ' if ok else 'FAIL ') + section + ' ' + name)


def inv(x):
    return F(1, x)


# ---------------------------------------------------------------- section H
def section_h():
    import io
    import tokenize
    src = Path(__file__).read_text(encoding='utf-8')
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))

    def is_int_token(s):
        try:
            int(s, 0)
            return True
        except ValueError:
            return False

    bad_num = [t for t in toks
               if t.type == tokenize.NUMBER and not is_int_token(t.string)]
    check('H1', 'every NUMBER token is an exact integer literal',
          len(bad_num) == 0)
    bad_op = [t for t in toks if t.type == tokenize.OP and t.string == chr(47)]
    check('H2', 'no lone slash OPERATOR tokens (division only via Fraction)',
          len(bad_op) == 0)
    bad_kw = [t for t in toks
              if t.type == tokenize.NAME and t.string == 'ass' + 'ert']
    check('H3', 'no stripped-verification keyword tokens', len(bad_kw) == 0)
    bad_fn = [t for t in toks
              if t.type == tokenize.NAME
              and t.string in ('fl' + 'oat', 'Fl' + 'oat', 'complex')]
    check('H4', 'no inexact constructor NAME tokens', len(bad_fn) == 0)


# ------------------------------------------------------------ graph helpers
def lap_path(v):
    n = len(v)
    out = [F(0)] * n
    for i in range(n):
        d = 0
        if i > 0:
            d += 1
        if i < n - 1:
            d += 1
        s = d * v[i]
        if i > 0:
            s -= v[i - 1]
        if i < n - 1:
            s -= v[i + 1]
        out[i] = s
    return out


def lap_ring(v):
    n = len(v)
    return [2 * v[i] - v[(i - 1) % n] - v[(i + 1) % n] for i in range(n)]


def lap_complete(v):
    n = len(v)
    s = sum(v)
    return [(n - 1) * v[i] - (s - v[i]) for i in range(n)]


def grid_idx(G, i, j):
    return (i % G) * G + (j % G)


def grid_lap(G, cur):
    n = G * G
    L = [F(0)] * n
    for i in range(G):
        for j in range(G):
            k = grid_idx(G, i, j)
            L[k] = (4 * cur[k] - cur[grid_idx(G, i - 1, j)]
                    - cur[grid_idx(G, i + 1, j)] - cur[grid_idx(G, i, j - 1)]
                    - cur[grid_idx(G, i, j + 1)])
    return L


def mode_sim(a, g, forced, T, x0, xm1):
    xs = [xm1, x0]
    for t in range(1, T + 1):
        xs.append((2 - g - a) * xs[-1] + (g - 1) * xs[-2] + (a if forced else F(0)))
    return xs


# ------------------------------------------------- A1 path wave (leapfrog)
def section_a1():
    M = 100
    N = 2 * M + 1
    T = 40
    prev = [F(0)] * N
    cur = [F(0)] * N
    cur[M] = F(1)
    mismatch = 0
    arrival = {}
    for t in range(0, T + 1):
        for i in range(N):
            d = i - M
            expect = F(1) if (abs(d) <= t and (d - t) % 2 == 0) else F(0)
            if cur[i] != expect:
                mismatch += 1
        for D in range(1, 21):
            if D not in arrival and abs(cur[M + D]) >= F(1, 2):
                arrival[D] = t
        if t == T:
            break
        L = lap_path(cur)
        nxt = [2 * cur[i] - prev[i] - L[i] for i in range(N)]
        prev, cur = cur, nxt
    check('A1', 'path leapfrog c2=1 matches exact parity-cone closed form t=0 to 40',
          mismatch == 0)
    table = [arrival.get(D) for D in range(1, 21)]
    TABLES['tw_path'] = table
    print('table A1 T_wave_path D=1 to 20: ' + ' '.join(str(x) for x in table))
    for D in range(1, 21):
        check('A1', 'path wave arrival D=%d equals D exactly' % D, table[D - 1] == D)
        rec(table[D - 1])


# ------------------------------------------------- A2 ring wave (leapfrog)
def section_a2():
    NR = 83
    T = 40
    prev = [F(0)] * NR
    cur = [F(0)] * NR
    cur[0] = F(1)
    arrival = {}
    for t in range(0, T + 1):
        for D in range(1, 21):
            if D not in arrival and abs(cur[D]) >= F(1, 2):
                arrival[D] = t
        if t == T:
            break
        L = lap_ring(cur)
        nxt = [2 * cur[i] - prev[i] - L[i] for i in range(NR)]
        prev, cur = cur, nxt
    table = [arrival.get(D) for D in range(1, 21)]
    TABLES['tw_ring'] = table
    print('table A2 T_wave_ring D=1 to 20: ' + ' '.join(str(x) for x in table))
    for D in range(1, 21):
        check('A2', 'ring wave arrival D=%d equals D exactly' % D, table[D - 1] == D)
        rec(table[D - 1])


# ------------------------------------------------- A3 path diffusion (SRW)
def section_a3():
    M = 150
    N = 2 * M + 1
    HOR = 250
    TH = F(1, 32)
    cur = [F(0)] * N
    cur[M] = F(1)
    arrival = {}
    mismatch = 0
    for t in range(0, HOR + 1):
        for D in range(1, 13):
            if D not in arrival and cur[M + D] >= TH:
                arrival[D] = t
            if (t + D) % 2 == 0 and t >= D:
                cf = F(comb(t, (t + D) // 2), 2 ** t)
            else:
                cf = F(0)
            if cur[M + D] != cf:
                mismatch += 1
        if t == HOR:
            break
        L = lap_path(cur)
        cur = [cur[i] - F(1, 2) * L[i] for i in range(N)]
    check('A3', 'path diffusion nu=1/2 matches exact SRW binomial closed form '
          '(boundary-free window t=0 to 250)', mismatch == 0)
    golden = [1, 2, 3, 4, 5, 8, 13, 18, 25, 34, 45, 60]
    table = [arrival.get(D) for D in range(1, 13)]
    TABLES['td_path'] = table
    print('table A3 T_diff_path theta=1/32 D=1 to 12: ' + ' '.join(str(x) for x in table))
    for i in range(12):
        D = i + 1
        check('A3', 'T_diff(%d) golden value' % D, table[i] == golden[i])
        rec(table[i])
        check('A3', 'T_diff(%d) quadratic lower bound 9T >= D^2' % D,
              9 * table[i] >= D * D)
    for D in range(6, 13):
        check('A3', 'T_diff(%d) strictly exceeds wave arrival D' % D, table[D - 1] > D)
    check('A3', 'T_diff nondecreasing in D',
          all(table[i] <= table[i + 1] for i in range(11)))


# ------------------------------------------------- A4 linear vs quadratic
def section_a4():
    tw = TABLES['tw_path']
    td = TABLES['td_path']
    for D in range(6, 13):
        check('A4', 'separation at D=%d: T_diff > T_wave' % D, td[D - 1] > tw[D - 1])
    check('A4', 'separation ratio at D=12: T_diff >= 5 T_wave',
          td[11] >= 5 * tw[11])
    rec(td[11])
    rec(tw[11])


# ------------------------------------------------- A5 grid torus wave+diff
def grid_diff_table(G, TH, HOR, DMAX):
    n = G * G
    cur = [F(0)] * n
    cur[grid_idx(G, 0, 0)] = F(1)
    arr = {}
    for t in range(0, HOR + 1):
        for D in range(1, DMAX + 1):
            if D not in arr:
                hit = False
                for i in range(G):
                    for j in range(G):
                        d = min(i, G - i) + min(j, G - j)
                        if d == D and cur[grid_idx(G, i, j)] >= TH:
                            hit = True
                if hit:
                    arr[D] = t
        if t == HOR:
            break
        L = grid_lap(G, cur)
        cur = [cur[k] - F(1, 4) * L[k] for k in range(n)]
    return [arr.get(D) for D in range(1, DMAX + 1)]


def section_a5():
    G = 31
    TH = F(1, 128)
    DMAX = 6
    n = G * G
    prev = [F(0)] * n
    cur = [F(0)] * n
    cur[grid_idx(G, 0, 0)] = F(1)
    C2 = F(1, 2)
    warr = {}
    supp_bad = 0
    for t in range(0, 61):
        for i in range(G):
            for j in range(G):
                d = min(i, G - i) + min(j, G - j)
                if d > t and cur[grid_idx(G, i, j)] != 0:
                    supp_bad += 1
        for D in range(1, DMAX + 1):
            if D not in warr:
                hit = False
                for i in range(G):
                    for j in range(G):
                        d = min(i, G - i) + min(j, G - j)
                        if d == D and abs(cur[grid_idx(G, i, j)]) >= TH:
                            hit = True
                if hit:
                    warr[D] = t
        if t == 60:
            break
        L = grid_lap(G, cur)
        nxt = [2 * cur[k] - prev[k] - C2 * L[k] for k in range(n)]
        prev, cur = cur, nxt
    check('A5', 'grid wave finite speed: support inside manhattan ball t=0 to 60',
          supp_bad == 0)
    wtable = [warr.get(D) for D in range(1, DMAX + 1)]
    TABLES['tw_grid'] = wtable
    print('table A5 T_wave_grid theta=1/128 D=1 to 6: ' + ' '.join(str(x) for x in wtable))
    for D in range(1, DMAX + 1):
        check('A5', 'grid wave arrival D=%d equals D exactly' % D, wtable[D - 1] == D)
        rec(wtable[D - 1])
    d31 = grid_diff_table(31, TH, 120, DMAX)
    d41 = grid_diff_table(41, TH, 120, DMAX)
    TABLES['td_grid'] = d31
    print('table A5 T_diff_grid G=31 theta=1/128 D=1 to 6: ' + ' '.join(str(x) for x in d31))
    print('table A5 T_diff_grid G=41 theta=1/128 D=1 to 6: ' + ' '.join(str(x) for x in d41))
    dgolden = [1, 2, 3, 4, 5, 8]
    for i in range(DMAX):
        D = i + 1
        check('A5', 'grid diff arrival D=%d golden (G=31)' % D, d31[i] == dgolden[i])
        rec(d31[i])
        check('A5', 'grid diff arrival D=%d wrap-independent (G=41 agrees)' % D,
              d41[i] == d31[i])
        check('A5', 'grid diff D=%d quadratic bound 64T >= D^2' % D,
              64 * d31[i] >= D * D)
        check('A5', 'grid diff D=%d respects finite speed T >= D' % D, d31[i] >= D)
    check('A5', 'grid separation at D=6: T_diff > T_wave at equal threshold',
          d31[5] > wtable[5])


# ------------------------------------------------- A6 critical damping mode
def section_a6():
    for a in [F(1, 4), F(1), F(9, 4)]:
        p, q = a.numerator, a.denominator
        r, s = isqrt(p), isqrt(q)
        sq = F(r, s)
        check('A6', 'a=%s is an exact rational square' % a,
              r * r == p and s * s == q and sq * sq == a)
        gstar = 2 * sq - a

        def Delta(g):
            return (2 - g - a) ** 2 - 4 * (1 - g)

        check('A6', 'a=%s discriminant vanishes exactly at gamma-star' % a,
              Delta(gstar) == 0)
        check('A6', 'a=%s underdamped just below gamma-star' % a,
              Delta(gstar - F(1, 100)) < 0)
        check('A6', 'a=%s overdamped just above gamma-star' % a,
              Delta(gstar + F(1, 100)) > 0)
        rstar = (2 - gstar - a) * F(1, 2)
        check('A6', 'a=%s double root at criticality has |r| <= 1' % a,
              abs(rstar) <= 1)
        upper = 2 - a * F(1, 2)
        check('A6', 'a=%s gamma-star inside stable band' % a, 0 < gstar < upper)
        rec(gstar)
        rec(rstar)
        print('table A6 a=%s gamma-star=%s double-root=%s stability-upper=%s'
              % (a, gstar, rstar, upper))


# ------------------------------------------------- A7 K5 graph dead-beat
def run_k5(g, T=60, eps=F(1, 32)):
    n = 5
    c2 = F(1, 5)
    prev = [F(0)] * n
    cur = [F(0)] * n
    cur[0] = F(1)
    settle = None
    exact_cons = None
    signch = 0
    prev_s = 0
    maxdev = []
    for t in range(0, T + 1):
        m = sum(cur) * F(1, n)
        dev = [cur[i] - m for i in range(n)]
        mx = max(abs(x) for x in dev)
        maxdev.append(mx)
        if t >= 1 and exact_cons is None and all(cur[i] == cur[0] for i in range(n)):
            exact_cons = t
        if t >= 2 and settle is None and mx <= eps:
            settle = t
        for x in dev:
            s = 1 if x > 0 else (-1 if x < 0 else 0)
            if prev_s != 0 and s != 0 and s != prev_s:
                signch += 1
            if s != 0:
                prev_s = s
        if t == T:
            break
        L = lap_complete(cur)
        nxt = [2 * cur[i] - prev[i] - g * (cur[i] - prev[i]) - c2 * L[i]
               for i in range(n)]
        prev, cur = cur, nxt
    final_mean = sum(cur) * F(1, n)
    return settle, signch, exact_cons, maxdev, final_mean


def section_a7():
    s, sc, ec, md, fm = run_k5(F(1))
    check('A7', 'K5 c2=1/5 gamma=1 critical: exact consensus at t=1 (dead beat)',
          ec == 1)
    check('A7', 'K5 gamma=1: deviation exactly zero for all t=1 to 60',
          all(md[t] == 0 for t in range(1, 61)))
    check('A7', 'K5 gamma=1: mean exactly preserved', fm == F(1, 5))
    s, sc, ec, md, fm = run_k5(F(1, 2))
    check('A7', 'K5 gamma=1/2 underdamped: first eps-hit t=7 (s is first hit)', s == 7)
    rec(s)
    check('A7', 'K5 gamma=1/2 underdamped: flattened vertex-sign changes >= 90', sc >= 90)
    rec(sc)
    check('A7', 'K5 gamma=1/2: no exact consensus within 60 steps', ec is None)
    check('A7', 'K5 gamma=1/2: mean drifts (impulse init)', fm != F(1, 5))
    s, sc, ec, md, fm = run_k5(F(5, 4))
    check('A7', 'K5 gamma=5/4 overdamped: first eps-hit t=7 (s is first hit)', s == 7)
    rec(s)
    check('A7', 'K5 gamma=5/4 overdamped: deviation decayed by t=59',
          md[59] <= F(1, 32))
    s, sc, ec, md, fm = run_k5(F(3, 2))
    check('A7', 'K5 gamma=3/2 stability boundary: never eps-hits', s is None)
    check('A7', 'K5 gamma=3/2 boundary: persistent oscillation maxdev >= 1/2',
          md[59] >= F(1, 2))
    rec(md[59])
    s, sc, ec, md, fm = run_k5(F(7, 4))
    check('A7', 'K5 gamma=7/4 beyond stability bound: blowup maxdev >= 10^6',
          md[59] >= 10 ** 6)
    rec(md[59])


# ------------------------------------------------- A8 CFL walls
def section_a8():
    xs = mode_sim(F(4), F(0), False, 24, F(1), F(0))
    ok = all(xs[t + 1] == ((-1) ** t) * (t + 1) for t in range(0, 25))
    check('A8', 'wave mode a=4 (CFL boundary): exact linear resonance x_t=(-1)^t (t+1)',
          ok)
    xs = mode_sim(F(9, 2), F(0), False, 24, F(1), F(0))
    x24 = abs(xs[25])
    check('A8', 'wave mode a=9/2 beyond CFL: exponential blowup |x_24| >= 2^20',
          x24 >= 2 ** 20)
    rec(x24)
    print('table A8 wave a=9/2 |x_24| = %s' % x24)

    def diff_mode(nulam, T):
        f = 1 - nulam
        x = F(1)
        xs = [x]
        for t in range(1, T + 1):
            x = f * x
            xs.append(x)
        return xs

    d1 = diff_mode(F(1), 24)
    check('A8', 'diffusion mode nulam=1: dead beat x_1 == 0', d1[1] == 0)
    d32 = diff_mode(F(3, 2), 24)
    check('A8', 'diffusion mode nulam=3/2: geometric decay x_8 == 1/256',
          d32[8] == F(1, 256))
    d52 = diff_mode(F(5, 2), 24)
    check('A8', 'diffusion mode nulam=5/2 beyond its own wall: blowup |x_8| == 6561/256',
          abs(d52[8]) == F(6561, 256))
    check('A8', 'CFL counterexample: wave a=9/2 diverges while diffusion nulam=3/2 '
          'converges (diffusion beats wave at the wall)',
          x24 >= 2 ** 20 and abs(d32[24]) == F(1, 2 ** 24)
          and F(1, 2 ** 24) <= F(1, 2 ** 20))


# ------------------------------------------------- B matrix/quaternion kit
def mat2_mul(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)]
            for i in range(2)]


def mat3_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def mat3_T(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def inv3(A):
    d = det3(A)
    adj = [[F(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            minor = [[A[r][c] for c in range(3) if c != j]
                     for r in range(3) if r != i]
            cof = minor[0][0] * minor[1][1] - minor[0][1] * minor[1][0]
            adj[j][i] = cof if (i + j) % 2 == 0 else -cof
    return [[adj[i][j] * inv(d) for j in range(3)] for i in range(3)]


def skew(u):
    x, y, z = u
    return [[F(0), -z, y], [z, F(0), -x], [-y, x, F(0)]]


def cayley3(A):
    Am = [[I3[i][j] - A[i][j] for j in range(3)] for i in range(3)]
    Ap = [[I3[i][j] + A[i][j] for j in range(3)] for i in range(3)]
    return mat3_mul(inv3(Am), Ap)


def qmul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e)


def qconj(q):
    return (q[0], -q[1], -q[2], -q[3])


def qnorm2(q):
    return q[0] ** 2 + q[1] ** 2 + q[2] ** 2 + q[3] ** 2


def cayley_q(v):
    n2 = v[1] ** 2 + v[2] ** 2 + v[3] ** 2
    den = 1 + n2
    return (F(1 - n2, den), F(2 * v[1], den), F(2 * v[2], den), F(2 * v[3], den))


def q_to_so3(q):
    w, x, y, z = q
    return [[1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
            [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
            [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]]


def rot2(c, s):
    return [[c, -s], [s, c]]


# ------------------------------------------------- B1/B2 abelian RoPE SO(2)
def section_b12():
    ts = [F(1, 2), F(1, 3), F(2, 3), F(1, 5)]
    pts = [(F(1 - t * t, 1 + t * t), F(2 * t, 1 + t * t)) for t in ts]
    for (c, s) in pts:
        check('B1', 'rational circle point exactly on unit circle', c * c + s * s == 1)
    R2 = [rot2(c, s) for (c, s) in pts]
    m = len(pts)
    coll = 0
    addok = True
    for i in range(m):
        for j in range(m):
            if mat2_mul(R2[j], R2[i]) == mat2_mul(R2[i], R2[j]):
                coll += 1
            ci, si = pts[i]
            cj, sj = pts[j]
            cab = ci * cj - si * sj
            sab = si * cj + ci * sj
            if mat2_mul(R2[i], R2[j]) != rot2(cab, sab):
                addok = False
    TABLES['coll_so2'] = coll
    check('B2', 'SO(2) ordered-pair collisions == 16 of 16 (100 percent)', coll == m * m)
    rec(coll)
    check('B2', 'SO(2) exact angle-addition law holds for all pairs', addok)
    prods = set()
    for p in permutations(range(m)):
        M = [[F(1), F(0)], [F(0), F(1)]]
        for k in p:
            M = mat2_mul(R2[k], M)
        prods.add(tuple(tuple(r) for r in M))
    TABLES['prods_so2'] = len(prods)
    check('B2', 'SO(2) all 24 reordered intervals collapse to 1 distinct product',
          len(prods) == 1)
    rec(len(prods))
    M = [[F(1), F(0)], [F(0), F(1)]]
    for pt in [pts[0], pts[1], (pts[0][0], -pts[0][1]), (pts[1][0], -pts[1][1])]:
        M = mat2_mul(rot2(pt[0], pt[1]), M)
    check('B2', 'SO(2) closed-loop holonomy is exactly the identity',
          M == [[F(1), F(0)], [F(0), F(1)]])


# ------------------------------------------------- B3 Cayley SO(3)
def section_b3():
    axes = [(F(1, 2), F(0), F(0)), (F(0), F(1, 2), F(0)),
            (F(0), F(0), F(1, 2)), (F(1, 3), F(1, 3), F(0))]
    R3 = []
    for u in axes:
        R = cayley3(skew(u))
        R3.append(R)
        check('B3', 'Cayley SO(3) det == 1 for axis %s' % (u,), det3(R) == 1)
        check('B3', 'Cayley SO(3) exactly orthogonal for axis %s' % (u,),
              mat3_mul(mat3_T(R), R) == I3)
    coll3 = 0
    ex = None
    for i in range(4):
        for j in range(4):
            P = mat3_mul(R3[j], R3[i])
            Q = mat3_mul(R3[i], R3[j])
            if P == Q:
                coll3 += 1
            elif ex is None:
                ex = (P, Q)
    TABLES['coll_so3'] = coll3
    check('B3', 'SO(3) ordered-pair collisions == 4 of 16 (non-abelian)', coll3 == 4)
    rec(coll3)
    P, Q = ex
    d01 = P[0][1] - Q[0][1]
    check('B3', 'SO(3) reordered intervals differ exactly, entry == %s' % F(16, 25),
          d01 == F(16, 25))
    rec(d01)
    prods3 = set()
    for p in permutations(range(4)):
        M = [row[:] for row in I3]
        for k in p:
            M = mat3_mul(R3[k], M)
        prods3.add(tuple(tuple(r) for r in M))
    TABLES['prods_so3'] = len(prods3)
    check('B3', 'SO(3) 24 reordered intervals give 23 distinct products',
          len(prods3) == 23)
    rec(len(prods3))
    g1, g2 = R3[0], R3[1]
    H = mat3_mul(mat3_T(g2), mat3_mul(mat3_T(g1), mat3_mul(g2, g1)))
    check('B3', 'SO(3) commutator loop holonomy is not the identity', H != I3)
    check('B3', 'SO(3) loop holonomy is a rotation (det == 1)', det3(H) == 1)
    check('B3', 'SO(3) loop holonomy exactly orthogonal',
          mat3_mul(mat3_T(H), H) == I3)
    check('B3', 'SO(3) holonomy entry H00 minus 1 == %s' % F(-32, 125),
          H[0][0] - 1 == F(-32, 125))
    check('B3', 'SO(3) holonomy entry H01 == %s' % F(336, 625),
          H[0][1] == F(336, 625))
    rec(H[0][0])
    rec(H[0][1])


# ------------------------------------------------- B4/B5 quaternion SU(2)
def section_b45():
    vs = [(F(0), F(1, 2), F(0), F(0)), (F(0), F(0), F(1, 2), F(0)),
          (F(0), F(0), F(0), F(1, 2)), (F(0), F(1, 3), F(1, 3), F(0))]
    Qs = [cayley_q(v) for v in vs]
    for q in Qs:
        check('B4', 'rational Cayley quaternion exactly unit norm q=%s' % (q,),
              qnorm2(q) == 1)
    hom = True
    for i in range(4):
        for j in range(4):
            if q_to_so3(qmul(Qs[i], Qs[j])) != mat3_mul(q_to_so3(Qs[i]),
                                                        q_to_so3(Qs[j])):
                hom = False
    check('B4', 'SU(2) to SO(3) homomorphism exact for all 16 ordered pairs', hom)
    cross = True
    for q in Qs:
        w, x, y, z = q
        A = skew((x * inv(w), y * inv(w), z * inv(w)))
        if cayley3(A) != q_to_so3(q):
            cross = False
    check('B4', 'Cayley SO(3) of quaternion axis equals quaternion SO(3) image', cross)
    collq = 0
    for i in range(4):
        for j in range(4):
            if qmul(Qs[j], Qs[i]) == qmul(Qs[i], Qs[j]):
                collq += 1
    TABLES['coll_su2'] = collq
    check('B4', 'SU(2) quaternion ordered-pair collisions == 4 of 16', collq == 4)
    rec(collq)
    one = (F(1), F(0), F(0), F(0))
    mone = (F(-1), F(0), F(0), F(0))
    q1, q2 = Qs[0], Qs[1]
    qc = qmul(qconj(q2), qmul(qconj(q1), qmul(q2, q1)))
    check('B4', 'SU(2) commutator loop holonomy != +1', qc != one)
    check('B4', 'SU(2) commutator loop holonomy != -1', qc != mone)
    check('B4', 'SU(2) commutator exactly unit norm', qnorm2(qc) == 1)
    check('B4', 'SU(2) commutator SO(3) image != identity', q_to_so3(qc) != I3)
    check('B4', 'SU(2) commutator golden value q=%s' % (qc,),
          qc == (F(113, 625), F(384, 625), F(-384, 625), F(-288, 625)))
    rec(qc[0])
    prodsq = set()
    for p in permutations(range(4)):
        acc = one
        for k in p:
            acc = qmul(Qs[k], acc)
        prodsq.add(acc)
    TABLES['prods_su2'] = len(prodsq)
    check('B4', 'SU(2) 24 reordered intervals give 24 distinct products',
          len(prodsq) == 24)
    rec(len(prodsq))
    check('B5', 'collision-rate separation: RoPE 16 of 16 vs SO(3) 4 of 16 vs SU(2) 4 of 16',
          TABLES['coll_so2'] == 16 and TABLES['coll_so3'] == 4
          and TABLES['coll_su2'] == 4)
    check('B5', 'order-sensitivity separation: SU(2) 24 distinct orders vs SO(2) 1',
          TABLES['prods_su2'] == 24 and TABLES['prods_so2'] == 1
          and TABLES['prods_so3'] == 23)


# ------------------------------------------------- C1 wave sync barrier
def wave_barrier(D):
    v = [0] * (D + 1)
    v[0] = 1
    t = 0
    while not all(x == 1 for x in v):
        nv = [0] * (D + 1)
        for i in range(D + 1):
            m = v[i]
            if i > 0 and v[i - 1] > m:
                m = v[i - 1]
            if i < D and v[i + 1] > m:
                m = v[i + 1]
            nv[i] = m
        v = nv
        t += 1
    return t


def section_c1():
    table = [wave_barrier(D) for D in range(1, 11)]
    TABLES['lw'] = table
    print('table C1 L_wave_barrier D=1 to 10: ' + ' '.join(str(x) for x in table))
    for D in range(1, 11):
        check('C1', 'wave sync barrier latency D=%d equals diameter D' % D,
              table[D - 1] == D)
        rec(table[D - 1])


# ------------------------------------------------- C2 gossip barrier
def gossip_barrier(D, eps=F(1, 16), hor=10000):
    n = D + 1
    v = [F(0)] * n
    v[0] = F(1)
    t = 0
    while t < hor:
        if max(v) - min(v) <= eps:
            return t
        L = lap_path(v)
        v = [v[i] - F(1, 2) * L[i] for i in range(n)]
        t += 1
    return None


def rayleigh_path(n):
    v = [F(i) - F(n - 1, 2) for i in range(n)]
    num = F(0)
    for i in range(n - 1):
        num += (v[i + 1] - v[i]) ** 2
    den = sum(x * x for x in v)
    return num * inv(den)


def section_c2():
    golden = [1, 4, 7, 12, 17, 21, 27, 32, 37, 43]
    table = [gossip_barrier(D) for D in range(1, 11)]
    TABLES['lg'] = table
    print('table C2 L_gossip_barrier eps=1/16 D=1 to 10: ' + ' '.join(str(x) for x in table))
    for i in range(10):
        D = i + 1
        check('C2', 'gossip barrier latency D=%d golden' % D, table[i] == golden[i])
        rec(table[i])
        check('C2', 'gossip D=%d quadratic lower bound 9L >= D^2' % D,
              9 * table[i] >= D * D)
    for D in range(2, 11):
        check('C2', 'gossip D=%d strictly slower than wave barrier' % D,
              table[D - 1] > TABLES['lw'][D - 1])
    check('C2', 'gossip latency nondecreasing in D',
          all(table[i] <= table[i + 1] for i in range(9)))
    for n in [3, 5, 11]:
        rq = rayleigh_path(n)
        check('C2', 'path n=%d Rayleigh quotient == 12/(n(n+1)) exact (Fiedler '
              'upper bound, mechanism of quadratic gossip latency)' % n,
              rq == F(12, n * (n + 1)))
        rec(rq)


# ------------------------------------------------- C3 speculation crossover
def total_sync(k, D):
    return k * D


def total_spec_a(k, D, W, R, Mper):
    nch = -(-k // W)
    tot = 0
    for c in range(nch):
        size = min(W, k - c * W)
        cost = D + size - 1
        if c % Mper == 0:
            cost += R
        tot += cost
    return tot


def total_spec_b(k, D, W, R, Mper):
    nch = -(-k // W)
    mis = -(-nch // Mper)
    return nch * (D - 1) + k + R * mis


def section_c3():
    sets = [(6, 24, 24, 2, 144, 4, 3, 21, 432, 126),
            (6, 24, 48, 2, 144, 6, 5, 19, None, None),
            (4, 16, 16, 3, 64, 4, 3, 13, None, None)]
    for (D, k, R, Mper, sync_g, wstar_g, sw_g, pw_g, t1_g, t4_g) in sets:
        tag = 'D=%d k=%d R=%d Mper=%d' % (D, k, R, Mper)
        ts = total_sync(k, D)
        check('C3', 'sync barrier total == k*D == %d (%s)' % (sync_g, tag),
              ts == sync_g)
        rec(ts)
        agree = all(total_spec_a(k, D, W, R, Mper) == total_spec_b(k, D, W, R, Mper)
                    for W in range(1, k + 1))
        check('C3', 'two exact summation methods agree for all W (%s)' % tag, agree)
        totals = [total_spec_a(k, D, W, R, Mper) for W in range(1, k + 1)]
        wins_spec = [W for W in range(1, k + 1) if totals[W - 1] < ts]
        wins_sync = [W for W in range(1, k + 1) if totals[W - 1] >= ts]
        wstar = min(wins_spec) if wins_spec else None
        check('C3', 'speculation crossover W-star == %d (%s)' % (wstar_g, tag),
              wstar == wstar_g)
        rec(wstar)
        check('C3', 'sync-wins window count == %d (%s)' % (sw_g, tag),
              len(wins_sync) == sw_g)
        check('C3', 'spec-wins window count == %d (%s)' % (pw_g, tag),
              len(wins_spec) == pw_g)
        rec(len(wins_sync))
        rec(len(wins_spec))
        check('C3', 'pipeline lower bound: every total >= D+k-1 (%s)' % tag,
              min(totals) >= D + k - 1)
        if t1_g is not None:
            check('C3', 'total_spec(W=1) == %d > sync (%s)' % (t1_g, tag),
                  totals[0] == t1_g and totals[0] > ts)
            check('C3', 'total_spec(W=4) == %d < sync (%s)' % (t4_g, tag),
                  totals[3] == t4_g and totals[3] < ts)
            rec(totals[0])
            rec(totals[3])
        print('table C3 %s sync=%d W-star=%s sync-wins=%d spec-wins=%d'
              % (tag, ts, wstar, len(wins_sync), len(wins_spec)))


# ------------------------------------------------- C4 ringing vs overdamped
def step_stats(a, g, T=120, eps=F(1, 32)):
    xs = mode_sim(a, g, True, T, F(0), F(0))
    peak = max(xs[2:])
    settle = None
    for t in range(1, T + 1):
        if all(abs(xs[t + 1 + s] - 1) <= eps for s in range(0, T - t + 1)):
            settle = t
            break
    return peak, settle, xs


def section_c4():
    golden = [(F(1, 4), F(7, 4), 23), (F(1, 2), F(3, 2), 11),
              (F(3, 4), F(5, 4), 5), (F(1), F(1), 1),
              (F(5, 4), F(17, 16), 6), (F(11, 8), F(73, 64), 13)]
    stats = {}
    for (g, pk, st) in golden:
        peak, settle, xs = step_stats(F(1), g)
        stats[g] = (peak, settle)
        check('C4', 'step response a=1 gamma=%s peak == %s' % (g, pk), peak == pk)
        check('C4', 'step response a=1 gamma=%s settle == %d' % (g, st), settle == st)
        rec(peak)
        rec(settle)
    peak, settle, xs = step_stats(F(1), F(1))
    check('C4', 'critical gamma=1 dead beat: x_t == 1 for all t=1 to 120',
          all(xs[t + 1] == 1 for t in range(1, 121)))
    pu, su = stats[F(3, 4)]
    po, so = stats[F(5, 4)]

    def cost(st, ov, P):
        return st + P * ov

    pstar = F(16, 3)
    check('C4', 'cost crossover P-star == 16/3: costs equal at P-star',
          cost(su, pu - 1, pstar) == cost(so, po - 1, pstar))
    check('C4', 'P=5 below crossover: underdamped ringing wins',
          cost(su, pu - 1, 5) < cost(so, po - 1, 5))
    check('C4', 'P=6 above crossover: overdamped wins (ringing overshoot penalized)',
          cost(su, pu - 1, 6) > cost(so, po - 1, 6))
    rec(pstar)
    pu2, su2 = stats[F(1, 2)]
    po2, so2 = stats[F(11, 8)]
    pstar2 = F(128, 23)
    check('C4', 'second crossover P-star == 128/23: costs equal',
          cost(su2, pu2 - 1, pstar2) == cost(so2, po2 - 1, pstar2))
    check('C4', 'second crossover P=5: underdamped wins',
          cost(su2, pu2 - 1, 5) < cost(so2, po2 - 1, 5))
    check('C4', 'second crossover P=6: overdamped wins',
          cost(su2, pu2 - 1, 6) > cost(so2, po2 - 1, 6))
    rec(pstar2)
    # homogeneous mode taxonomy at a=1/4 (gamma-star = 3/4)
    xs = mode_sim(F(1, 4), F(3, 8), False, 60, F(1), F(0))
    sc = sum(1 for k in range(2, len(xs)) if xs[k] * xs[k - 1] < 0)
    check('C4', 'homogeneous a=1/4 gamma=3/8 underdamped: 10 sign changes in 60 steps',
          sc == 10)
    rec(sc)
    xs = mode_sim(F(1, 4), F(3, 4), False, 60, F(1), F(0))
    sc = sum(1 for k in range(2, len(xs)) if xs[k] * xs[k - 1] < 0)
    check('C4', 'homogeneous a=1/4 gamma=3/4 critical: zero sign changes', sc == 0)
    check('C4', 'homogeneous a=1/4 gamma=3/4 critical: monotone nonincreasing',
          all(xs[k] >= xs[k + 1] for k in range(2, len(xs) - 1)))
    xs = mode_sim(F(1, 4), F(21, 16), False, 60, F(1), F(0))
    sc = sum(1 for k in range(2, len(xs)) if xs[k] * xs[k - 1] < 0)
    check('C4', 'homogeneous a=1/4 gamma=21/16 overdamped: zero sign changes', sc == 0)
    check('C4', 'homogeneous a=1/4 gamma=21/16 overdamped: stays positive',
          all(xs[k] > 0 for k in range(2, len(xs))))


# ------------------------------------------------- B6 v2 witness handoff
def mat3_vec(A, v):
    return tuple(sum(A[i][k] * v[k] for k in range(3)) for i in range(3))


def vec_sub(p, q):
    return tuple(p[i] - q[i] for i in range(3))


def vec_add(p, q):
    return tuple(p[i] + q[i] for i in range(3))


def vec_norm2(p):
    return sum(x * x for x in p)


def section_b6():
    # diamond witness: A = Rx(pi) = diag(1,-1,-1), B = Rz(pi/2), v = e1
    A = [[F(1), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    B = [[F(0), F(-1), F(0)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
    v = (F(1), F(0), F(0))
    check('B6', 'diamond A=Rx(pi) exactly SO(3) det == 1', det3(A) == 1)
    check('B6', 'diamond A=Rx(pi) exactly orthogonal', mat3_mul(mat3_T(A), A) == I3)
    check('B6', 'diamond B=Rz(pi/2) exactly SO(3) det == 1', det3(B) == 1)
    check('B6', 'diamond B=Rz(pi/2) exactly orthogonal', mat3_mul(mat3_T(B), B) == I3)
    ABv = mat3_vec(A, mat3_vec(B, v))
    BAv = mat3_vec(B, mat3_vec(A, v))
    check('B6', 'diamond ABv == (0,-1,0) exact', ABv == (F(0), F(-1), F(0)))
    check('B6', 'diamond BAv == (0,1,0) exact', BAv == (F(0), F(1), F(0)))
    rec(ABv[1])
    rec(BAv[1])
    gap = vec_sub(ABv, BAv)
    front = vec_add(ABv, BAv)
    g2 = vec_norm2(gap)
    f2 = vec_norm2(front)
    check('B6', 'diamond squared order gap == 4', g2 == 4)
    check('B6', 'diamond squared summed front == 0', f2 == 0)
    check('B6', 'diamond identity gap^2 + front^2 == 4||v||^2',
          g2 + f2 == 4 * vec_norm2(v))
    rec(g2)
    rec(f2)
    check('B6', 'diamond AB != BA as matrices', mat3_mul(A, B) != mat3_mul(B, A))
    # same-axis Cayley commuting control
    Rx2 = cayley3(skew((F(1, 2), F(0), F(0))))
    Rx3 = cayley3(skew((F(1, 3), F(0), F(0))))
    check('B6', 'same-axis Cayley control commutes exactly: R_x(1/2)R_x(1/3) == R_x(1/3)R_x(1/2)',
          mat3_mul(Rx2, Rx3) == mat3_mul(Rx3, Rx2))
    check('B6', 'same-axis control matrices are distinct', Rx2 != Rx3)
    # pure-gauge C_3 loop telescopes to identity; curved assignment differs
    g0 = cayley3(skew((F(1, 2), F(0), F(0))))
    g1 = cayley3(skew((F(0), F(1, 2), F(0))))
    g2 = cayley3(skew((F(0), F(0), F(1, 2))))
    T01 = mat3_mul(g1, mat3_T(g0))
    T12 = mat3_mul(g2, mat3_T(g1))
    T20 = mat3_mul(g0, mat3_T(g2))
    H = mat3_mul(T20, mat3_mul(T12, T01))
    check('B6', 'pure-gauge C_3 loop holonomy telescopes to identity exactly', H == I3)
    R = cayley3(skew((F(0), F(0), F(1, 2))))
    Hc = mat3_mul(R, mat3_mul(R, R))
    check('B6', 'curved C_3 loop (constant edge transport) holonomy != identity',
          Hc != I3)
    check('B6', 'curved C_3 holonomy is a rotation det == 1', det3(Hc) == 1)
    check('B6', 'curved C_3 holonomy exactly orthogonal',
          mat3_mul(mat3_T(Hc), Hc) == I3)
    rec(Hc[0][0])
    # quaternion reorder witness q1=(3/5,4/5,0,0), q2=(3/5,0,4/5,0)
    q1 = (F(3, 5), F(4, 5), F(0), F(0))
    q2 = (F(3, 5), F(0), F(4, 5), F(0))
    check('B6', 'quaternion witnesses exactly unit norm',
          qnorm2(q1) == 1 and qnorm2(q2) == 1)
    check('B6', 'quaternion witnesses match rational Cayley construction',
          q1 == cayley_q((F(0), F(1, 2), F(0), F(0)))
          and q2 == cayley_q((F(0), F(0), F(1, 2), F(0))))
    p12 = qmul(q1, q2)
    p21 = qmul(q2, q1)
    check('B6', 'quaternion reorder q1q2 z-component == +16/25', p12[3] == F(16, 25))
    check('B6', 'quaternion reorder q2q1 z-component == -16/25', p21[3] == F(-16, 25))
    rec(p12[3])
    rec(p21[3])
    check('B6', 'quaternion reorder products differ', p12 != p21)
    check('B6', 'quaternion reorder SO(3) images differ',
          q_to_so3(p12) != q_to_so3(p21))


# ------------------------------------------------------------------- main
def main():
    section_h()
    section_a1()
    section_a2()
    section_a3()
    section_a4()
    section_a5()
    section_a6()
    section_a7()
    section_a8()
    section_b12()
    section_b3()
    section_b45()
    section_b6()
    section_c1()
    section_c2()
    section_c3()
    section_c4()
    bad = [x for x in REG if not (type(x) is int or type(x) is F)]
    check('H5', 'all recorded scalars are exact int or Fraction', len(bad) == 0)
    fails = [r for r in RESULTS if not r[2]]
    print('SUMMARY total=%d pass=%d fail=%d'
          % (len(RESULTS), len(RESULTS) - len(fails), len(fails)))
    seen = []
    for (s, n, ok) in RESULTS:
        if s not in seen:
            seen.append(s)
    for s in seen:
        c = 0
        for r in RESULTS:
            if r[0] == s:
                c += 1
        print('SECTION %s checks=%d' % (s, c))
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print('SHA256 ' + sha)
    if fails:
        sys.exit(1)
    sys.exit(0)


if __name__ == '__main__':
    main()
