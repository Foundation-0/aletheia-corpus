"""Independent checks of astra seq-8 claims. Pure Python, no numpy."""
import math
import random

def sigmas_tri(a, b, d):
    """Singular values of [[a, b], [0, d]], a,d>0."""
    tr = a * a + b * b + d * d
    det = (a * d) ** 2
    disc = math.sqrt(max(0.0, tr * tr - 4 * det))
    return math.sqrt((tr + disc) / 2), math.sqrt(max(0.0, (tr - disc) / 2))

def k_formula(p, q, c):
    c = abs(c)
    if c * c <= 4 * p * q:
        return 1.0
    m = p + q
    delta = math.hypot(p - q, c)
    return (m * m + c * c) / (2 * c * math.sqrt(p * q) + m * delta)

def k_grid(p, q, c, n=4000):
    """sup_{x>0} x * ||(xI-L)^{-1}||_2 for L=[[-p,c],[0,-q]]."""
    best = 1.0
    # log grid plus the critical neighborhood
    for i in range(n):
        x = math.exp(-12 + 24 * i / (n - 1))
        # (xI-L)=[[x+p,-c],[0,x+q]]; ||inv||=1/sigmin
        _, smin = sigmas_tri(x + p, -c, x + q)
        best = max(best, x / smin)
    return best

def k_complex(p, q, c, n=80):
    best = 1.0
    for i in range(n):
        x = math.exp(-8 + 16 * i / (n - 1))
        for j in range(-n, n + 1):
            y = math.sinh(6 * j / n)
            # M = zI-L = [[z+p,-c],[0,z+q]]
            a = complex(x + p, y)
            d = complex(x + q, y)
            b = -c
            # Gram M* M is 2x2 Hermitian; sigmin via trace/det of real Gram
            # columns
            # M = [[a, b],[0, d]]
            # M* M = [[|a|^2, conj(a)*b], [a*conj(b), |b|^2+|d|^2]]
            g00 = abs(a) ** 2
            g01 = (a.conjugate() * b).real  # b real, so Re(conj(a)*b)
            # wait off diag is conj(a)*b which is complex if we need eig of Hermitian
            g01c = a.conjugate() * b
            g11 = abs(b) ** 2 + abs(d) ** 2
            # eigs of [[g00, g01c],[conj(g01c), g11]]
            tr = g00 + g11
            det = g00 * g11 - abs(g01c) ** 2
            disc = math.sqrt(max(0.0, tr * tr - 4 * det))
            smin = math.sqrt(max(0.0, (tr - disc) / 2))
            best = max(best, x / smin)
    return best

def var_sup(p, q, c, n=120):
    """sup (Re w)_+^2 / (||Lv||^2 - (Im w)^2) over unit complex v."""
    best = 0.0
    L = ((-p, c), (0.0, -q))

    def eval_v(v0, v1):
        nrm = math.hypot(abs(v0), abs(v1))
        v0, v1 = v0 / nrm, v1 / nrm
        lv0 = L[0][0] * v0 + L[0][1] * v1
        lv1 = L[1][0] * v0 + L[1][1] * v1
        w = v0.conjugate() * lv0 + v1.conjugate() * lv1
        re = max(w.real, 0.0)
        im = w.imag
        den = abs(lv0) ** 2 + abs(lv1) ** 2 - im * im
        if den <= 1e-18:
            return 0.0
        return re * re / den

    for i in range(n):
        th = math.pi * i / n
        for k in range(n):
            ph = 2 * math.pi * k / n
            for s in (0.0, 0.7, 1.3, 2.5):
                v0 = math.cos(th)
                v1 = math.sin(th) * complex(math.cos(ph + s), math.sin(ph))
                best = max(best, eval_v(v0, v1))
    return best

def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y

def inv_mod(a, m):
    g, x, _ = egcd(a % m, m)
    if g != 1:
        raise ValueError(a)
    return x % m

def image_bits(m, r, s):
    mod = 1 << m
    step = (s * inv_mod(3, mod)) % mod
    h = 1 << r
    seen = set()
    y = 0
    for _ in range(1 << (m - r)):
        seen.add((step * y) % mod)
        y = (y + h) % mod
    return int(round(math.log2(len(seen))))

def spec_norm_R(x, y, s):
    # R=[[x, s(x-y)],[0, y]]
    _, smin = sigmas_tri(x, s * (x - y), y)  # returns (smax, smin) via same gram
    # sigmas_tri returns (larger, smaller) sqrt eigs — first is smax. Recompute:
    a, b, d = x, s * (x - y), y
    tr = a * a + b * b + d * d
    det = (a * d) ** 2
    disc = math.sqrt(max(0.0, tr * tr - 4 * det))
    return math.sqrt((tr + disc) / 2)

def main():
    random.seed(482)
    rows = []
    max_rel = 0.0
    max_cx = 0.0
    max_var = 0.0
    # boundary and random
    cases = [(1.0, 4.0, 3.0, nu) for nu in (1e-3, 0.2, 0.75, 1.0, 2.0)]
    for _ in range(12):
        a = random.uniform(0.2, 5)
        b = random.uniform(0.2, 5)
        sig = random.uniform(0.1, 6)
        nu = random.uniform(0.05, 2)
        cases.append((a, b, sig, nu))
    for a, b, sig, nu in cases:
        p, q, c = nu * a, nu * b, sig
        kf = k_formula(p, q, c)
        kg = k_grid(p, q, c)
        rel = abs(kf - kg) / kf
        max_rel = max(max_rel, rel)
        # complex only on a subset (cost)
        if nu in (0.2, 1.0) or abs(c * c - 4 * p * q) < 0.2:
            kc = k_complex(p, q, c, n=36)
            max_cx = max(max_cx, (kc - kf) / kf)
        vs = var_sup(p, q, c, n=48)
        pred = 1.0 - 1.0 / (kf * kf)
        max_var = max(max_var, abs(vs - pred))
        w_pos = c * c > 4 * p * q + 1e-9
        k_gt = kf > 1 + 1e-8
        rows.append((w_pos, k_gt, rel))
    bad_equiv = sum(1 for w, k, _ in rows if w != k)
    # G2 asymptotics
    g2 = []
    for nu in (1e-4, 1e-2, 0.2, 0.75, 1.0):
        kf = k_formula(nu * 1, nu * 4, 3)
        ent = 3 / (1 + 2) ** 2  # entry νK = 1/3
        g2.append((nu, kf, nu * kf, ent))
    # damped twin
    q_r = (1 - (2 / 3) ** 2) * (1 - (1 / 3) ** 2) / ((2 / 3) - (1 / 3)) ** 2
    twin = []
    bit_bad = 0
    for m in (6, 8, 10):
        for r in range(0, m + 1):
            for s in (1, 3, 4, 6, 8, 12):
                hb = image_bits(m, r, s)
                pred = max(0, m - r - (0 if s == 0 else int(math.log2(s & -s)) if s else 99))
                # v2
                v2 = 0
                ss = s
                while ss % 2 == 0:
                    ss //= 2
                    v2 += 1
                pred = max(0, m - r - v2)
                if hb != pred:
                    bit_bad += 1
        for s in (1, 3, 4):
            nrm = spec_norm_R(2 / 3, 1 / 3, s)
            v2 = 0
            ss = s
            while ss % 2 == 0:
                ss //= 2
                v2 += 1
            twin.append((s, nrm, nrm > 1, v2, s * s > q_r))
    # n=3 entry
    def entry13(nu):
        # max_{x>0} x / (x+nu)^3 = 4/(27 nu^2)
        best = 0
        for i in range(2000):
            x = math.exp(-10 + 16 * i / 1999) * nu
            best = max(best, x / (x + nu) ** 3)
        return best

    e13 = entry13(0.37)
    e13_pred = 4 / (27 * 0.37 ** 2)
    # commutant κF flat; illegal diag beats it
    lam = 50.0
    qn = math.hypot(lam, 1 / lam)
    kn = qn  # K = diag(1/lam, lam)
    sF = math.sqrt(2.0)  # Q K^T = I
    floor = qn * kn / sF
    vals = []
    for r in (0.2, 1.0, 7.0):
        for ph in (0.0, 0.3, 1.1, 2.4):
            # G=r Rot, ||QG||F=r||Q||F, ||K G^{-T}||F = ||K||F / r
            vals.append(r * qn * (kn / r) / sF)
    # illegal axis balance G=diag(1/lam, lam): QG=I, K G^{-1}=I
    illegal = math.sqrt(2) * math.sqrt(2) / sF
    # QK-norm off-diagonal of R^T diag(d1,d2) R
    d1, d2 = 4.0, 0.25
    offs = []
    for th in (0.0, math.pi / 2, 0.4, math.pi / 4):
        c, s = math.cos(th), math.sin(th)
        # R=[[c,-s],[s,c]], R^T D R
        # column-check
        R = ((c, -s), (s, c))
        D = (d1, d2)
        # (R^T D R)_01
        # R columns
        off = 0.0
        # compute explicitly: off = (d1-d2)*c*s   (sign)
        off = (d1 - d2) * c * s
        offs.append((th, off))
    print("bad_K_vs_omega", bad_equiv, "max_rel_grid", f"{max_rel:.3e}", "max_cx_over", f"{max_cx:.3e}", "max_var_abs", f"{max_var:.3e}")
    print("g2", [(nu, round(kf, 6), round(nuk, 8)) for nu, kf, nuk, _ in g2])
    print("Q_R", q_r, "bit_bad", bit_bad, "twin", twin)
    print("entry13_rel", abs(e13 - e13_pred) / e13_pred)
    print("kappaF_floor", floor, "spread", max(vals) - min(vals), "illegal", illegal)
    print("qk_off", offs)

if __name__ == "__main__":
    main()
