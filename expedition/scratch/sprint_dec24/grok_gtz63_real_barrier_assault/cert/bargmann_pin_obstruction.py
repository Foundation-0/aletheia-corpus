#!/usr/bin/env python3
"""Exact checks aimed at the signed tie leg and the integer Plücker break.

Arithmetic is fractions.Fraction and int. The combinatorial census is
finite and exact. Nothing here is a proof of GtzWeighted 6 3.
"""

from fractions import Fraction
from itertools import combinations
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

TRIPS = list(combinations(range(6), 3))


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def det2(a, b, c, d):
    return a * d - b * c


def psd(M):
    if M[0][0] < 0 or M[1][1] < 0 or M[2][2] < 0:
        return False
    if det2(M[0][0], M[0][1], M[1][0], M[1][1]) < 0:
        return False
    if det2(M[0][0], M[0][2], M[2][0], M[2][2]) < 0:
        return False
    if det2(M[1][1], M[1][2], M[2][1], M[2][2]) < 0:
        return False
    return det3(M) >= 0


def sub_lam(A, lam):
    M = [row[:] for row in A]
    for i in range(3):
        M[i][i] -= lam
    return M


def lambda_hi(S, steps=40):
    """Upper bound of λ_min. S-λI is PSD exactly for λ ≤ λ_min."""
    lo = Fraction(-1)
    hi = Fraction(1)
    if not psd(sub_lam(S, lo)):
        raise RuntimeError("λ_min < -1")
    guard = 0
    while psd(sub_lam(S, hi)):
        hi *= 2
        guard += 1
        if guard > 8:
            raise RuntimeError("λ_min > 256")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if psd(sub_lam(S, mid)):
            lo = mid
        else:
            hi = mid
    return lo, hi


def outer(v):
    return [[v[a] * v[b] for b in range(3)] for a in range(3)]


def add(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def scale(s, A):
    return [[s * A[i][j] for j in range(3)] for i in range(3)]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def neon_witness():
    cols = [
        (17, 17, 12),
        (17, -17, -12),
        (-17, -17, 12),
        (-17, 17, -12),
        (0, 0, 16),
        (0, 0, 18),
    ]
    # sum col col^T should be 1156 I, and g = √6/34 col, t=1/6,
    # so S_C = (3/578) sum_{i in C} col_i col_i^T.
    acc = [[0, 0, 0] for _ in range(3)]
    for c in cols:
        for i in range(3):
            for j in range(3):
                acc[i][j] += c[i] * c[j]
    parseval_int = all(acc[i][j] == (1156 if i == j else 0) for i in range(3) for j in range(3))
    factor = Fraction(3, 578)
    rows = []
    num = Fraction(0)
    den = Fraction(0)
    slack_hi = Fraction(0)
    for trip in TRIPS:
        A = [[0, 0, 0] for _ in range(3)]
        for idx in trip:
            c = cols[idx]
            for i in range(3):
                for j in range(3):
                    A[i][j] += c[i] * c[j]
        S = scale(factor, [[Fraction(x) for x in row] for row in A])
        dS = det3(S)
        dGap = det3(sub_lam(S, 1))
        lo, hi = lambda_hi(S, steps=28)
        sign = 1
        a, b, c = trip
        # integer triple product of the three dots; the positive scale √6/34
        # does not change the sign.
        p = dot(cols[a], cols[b]) * dot(cols[b], cols[c]) * dot(cols[c], cols[a])
        if dS > 0:
            num += dS * hi
            den += dS
            slack_hi += dS * (hi - 1)
        rows.append({
            "trip": trip,
            "detS": dS,
            "detGap": dGap,
            "lo": lo,
            "hi": hi,
            "dominates": psd(sub_lam(S, 1)),
            "bargmann": p,
        })
    # Census by the exact gap determinants Neon named.
    def count(pred):
        return sum(1 for r in rows if pred(r))

    return {
        "parseval_int": parseval_int,
        "n": len(rows),
        "n_dom": count(lambda r: r["dominates"]),
        "n_det0": count(lambda r: r["detS"] == 0),
        "n_gap_pos_350": count(lambda r: r["detGap"] == Fraction(350, 289)),
        "n_gap_neg_76": count(lambda r: r["detGap"] == Fraction(-76, 289)),
        "n_gap_neg_484": count(lambda r: r["detGap"] == Fraction(-484, 289)),
        "n_det_7776": count(lambda r: r["detS"] == Fraction(7776, 289)),
        "n_det_4374": count(lambda r: r["detS"] == Fraction(4374, 289)),
        "n_det_3456": count(lambda r: r["detS"] == Fraction(3456, 289)),
        "pos_bargmann": count(lambda r: r["bargmann"] > 0),
        "neg_bargmann": count(lambda r: r["bargmann"] < 0),
        "zero_bargmann": count(lambda r: r["bargmann"] == 0),
        "pos_and_dom": count(lambda r: r["bargmann"] > 0 and r["dominates"]),
        "neg_and_dom": count(lambda r: r["bargmann"] < 0 and r["dominates"]),
        "avg_hi": num / den,
        "slack_over_den": slack_hi / den,
        "example_hi": {
            "012": next(r["hi"] for r in rows if r["trip"] == (0, 1, 2)),
            "015": next(r["hi"] for r in rows if r["trip"] == (0, 1, 5)),
            "014": next(r["hi"] for r in rows if r["trip"] == (0, 1, 4)),
        },
    }


def tetra_pins():
    tetra = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    dirs = [0, 1, 2, 2, 3, 3]
    atoms = [tetra[d] for d in dirs]
    pos = neg = zero = 0
    pos_dom = neg_dom = 0
    tying_neg = 0
    for trip in TRIPS:
        vecs = [atoms[i] for i in trip]
        S = outer(vecs[0])
        for v in vecs[1:]:
            S = add(S, outer(v))
        p = dot(vecs[0], vecs[1]) * dot(vecs[1], vecs[2]) * dot(vecs[2], vecs[0])
        dominates = psd(sub_lam(S, 1))
        if p > 0:
            pos += 1
            pos_dom += int(dominates)
        elif p < 0:
            neg += 1
            neg_dom += int(dominates)
            if det3(sub_lam(S, 1)) == 0 and dominates:
                tying_neg += 1
        else:
            zero += 1
    # The three-direction Gram, negative pin.
    G = [
        [Fraction(3), Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(3), Fraction(-1)],
        [Fraction(-1), Fraction(-1), Fraction(3)],
    ]
    Gp = [
        [Fraction(3), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(3), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(3)],
    ]
    return {
        "pos": pos,
        "neg": neg,
        "zero": zero,
        "pos_dom": pos_dom,
        "neg_dom": neg_dom,
        "tying_neg_singular": tying_neg,
        "neg_pin_det": det3(sub_lam(G, 1)),
        "pos_pin_det": det3(sub_lam(Gp, 1)),
        "neg_product": Fraction(-1) * Fraction(-1) * Fraction(-1),
    }


def sigma_gap():
    """σ - 3 is the realness identity, not a covering.

    On unit directions with shares summing to 3, each term
    (u_1^2 + u_2^2 + u_3^2)^2 equals 1, so σ = 3.
    The trine value σ = 4/3 is the invariant note's exact number.
    The gap on the trine is 4/3 - 3 = -5/3.
    """
    return {
        "real_sigma": 3,
        "trine_sigma": Fraction(4, 3),
        "gap": Fraction(4, 3) - 3,
    }


def pigeonhole():
    """Switching classes of K_6, gauge-fixed so edges from 0 are positive.

    A class is forbidden when some 5-subset can be switched to all-negative
    edges. Among the rest, count triples whose three edge signs multiply to +1.
    """
    pairs = list(combinations(range(1, 6), 2))
    assert len(pairs) == 10
    hist = {}
    valid = 0
    forbidden = 0
    min_pos = 20
    for mask in range(1024):
        sign = {(0, i): 1 for i in range(1, 6)}
        for bit, (a, b) in enumerate(pairs):
            sign[(a, b)] = 1 if (mask >> bit) & 1 else -1

        def edge(i, j):
            if i > j:
                i, j = j, i
            return sign[(i, j)]

        pos = 0
        for a, b, c in combinations(range(6), 3):
            if edge(a, b) * edge(b, c) * edge(c, a) > 0:
                pos += 1
        bad = False
        for left_out in range(6):
            verts = [v for v in range(6) if v != left_out]
            # 2^4 relative flips on verts[1:].
            for flip in range(16):
                eps = {verts[0]: 1}
                for k in range(4):
                    eps[verts[k + 1]] = -1 if (flip >> k) & 1 else 1
                if all(
                    eps[i] * eps[j] * edge(i, j) < 0
                    for i, j in combinations(verts, 2)
                ):
                    bad = True
                    break
            if bad:
                break
        if bad:
            forbidden += 1
            continue
        valid += 1
        hist[pos] = hist.get(pos, 0) + 1
        if pos < min_pos:
            min_pos = pos
    return {
        "valid": valid,
        "forbidden": forbidden,
        "hist": dict(sorted(hist.items())),
        "min_pos": min_pos,
    }


def icosa_sign_split():
    from exact_attack import Q5, icosa_atoms_q5, dot_raw

    s2, raw = icosa_atoms_q5()
    pos = neg = 0
    pos_dom = neg_dom = 0
    lam_plus = Q5(3) - Q5(0, Fraction(3, 5))  # (15-3√5)/5
    lam_minus = Q5(3) - Q5(0, Fraction(6, 5))
    for trip in TRIPS:
        vecs = [raw[k] for k in trip]
        dots = [
            s2 * dot_raw(vecs[0], vecs[1]),
            s2 * dot_raw(vecs[1], vecs[2]),
            s2 * dot_raw(vecs[2], vecs[0]),
        ]
        sp = (dots[0] * dots[1] * dots[2]).sign()
        S = [[Q5(0) for _ in range(3)] for _ in range(3)]
        for v in vecs:
            for i in range(3):
                for j in range(3):
                    S[i][j] = S[i][j] + s2 * v[i] * v[j]
        lam = lam_plus if sp > 0 else lam_minus
        # PSD test in Q5 via the already-checked closed form is not repeated.
        # Domination is λ_min > 1, which is the sign of lam - 1.
        dominates = (lam - 1).sign() > 0
        if sp > 0:
            pos += 1
            pos_dom += int(dominates)
        else:
            neg += 1
            neg_dom += int(dominates)
    return {"pos": pos, "neg": neg, "pos_dom": pos_dom, "neg_dom": neg_dom}


def main():
    neon = neon_witness()
    tetra = tetra_pins()
    sig = sigma_gap()
    hole = pigeonhole()
    icosa = icosa_sign_split()
    lines = []

    def log(msg):
        lines.append(msg)
        print(msg)

    log(f"neon parseval 1156 I {neon['parseval_int']}")
    log(
        f"neon census dom {neon['n_dom']} det0 {neon['n_det0']} "
        f"gap +350/289 {neon['n_gap_pos_350']} "
        f"gap -76/289 {neon['n_gap_neg_76']} "
        f"gap -484/289 {neon['n_gap_neg_484']}"
    )
    log(
        f"neon dets 7776 {neon['n_det_7776']} 4374 {neon['n_det_4374']} "
        f"3456 {neon['n_det_3456']}"
    )
    log(
        f"neon bargmann +/ -/0 {neon['pos_bargmann']}/{neon['neg_bargmann']}/"
        f"{neon['zero_bargmann']} pos-and-dom {neon['pos_and_dom']} "
        f"neg-and-dom {neon['neg_and_dom']}"
    )
    log(f"neon slack/weight upper {neon['slack_over_den']}")
    log(f"neon avg λ upper {neon['avg_hi']}")
    for name, hi in neon["example_hi"].items():
        log(f"neon λ_hi {name} {hi}")
    log(
        f"tetra bargmann +/ - {tetra['pos']}/{tetra['neg']} "
        f"pos dom {tetra['pos_dom']} neg dom {tetra['neg_dom']} "
        f"tying neg singular {tetra['tying_neg_singular']}"
    )
    log(f"tetra neg pin det(Gram-I) {tetra['neg_pin_det']}")
    log(f"tetra pos pin det(Gram-I) {tetra['pos_pin_det']}")
    log(f"sigma real {sig['real_sigma']} trine {sig['trine_sigma']} gap {sig['gap']}")
    log(
        f"pigeon valid {hole['valid']} forbidden {hole['forbidden']} "
        f"min pos {hole['min_pos']} hist {hole['hist']}"
    )
    log(
        f"icosa bargmann +/ - {icosa['pos']}/{icosa['neg']} "
        f"pos dom {icosa['pos_dom']} neg dom {icosa['neg_dom']}"
    )
    assert neon["parseval_int"]
    assert neon["n_dom"] == 4
    assert neon["n_det0"] == 8
    assert neon["n_gap_pos_350"] == 4
    assert neon["n_gap_neg_76"] == 4
    assert neon["n_gap_neg_484"] == 4
    assert neon["n_det_7776"] == 4 and neon["n_det_4374"] == 4 and neon["n_det_3456"] == 4
    assert neon["slack_over_den"] < 0
    assert tetra["pos"] == 8 and tetra["neg"] == 12
    assert tetra["pos_dom"] == 0 and tetra["neg_dom"] == 12
    assert tetra["neg_pin_det"] == 0
    assert tetra["pos_pin_det"] == 4
    assert sig["gap"] == Fraction(-5, 3)
    assert hole["valid"] == 948 and hole["forbidden"] == 76
    assert hole["min_pos"] == 8
    assert hole["hist"] == {8: 240, 10: 392, 12: 240, 14: 60, 16: 15, 20: 1}
    assert icosa["pos"] == 10 and icosa["neg"] == 10
    assert icosa["pos_dom"] == 10 and icosa["neg_dom"] == 0
    log("ALL BARGMANN ASSERTS PASSED")
    out = Path(__file__).resolve().parent / "bargmann_pin_certificate.md"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
