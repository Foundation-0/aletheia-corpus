"""Pure-stdlib exact CPU replica of strike.py's synthetic XOR recall (read-only audit).

Isolates RoPE phase-beating, multi-scale decay, and effective rank on the
quadratic lift without modifying any experiment file or launching GPU jobs.
"""
import math
import random
import sys

GAMMA = (0.25, 0.70, 0.96)


def norm(v):
    return math.sqrt(sum(x * x for x in v))


def unit(v):
    s = norm(v)
    return [x / s for x in v]


def frame(rng, d, k):
    cols = []
    for _ in range(k):
        v = [rng.gauss(0, 1) for _ in range(d)]
        for c in cols:
            dot = sum(a * b for a, b in zip(v, c))
            v = [a - dot * b for a, b in zip(v, c)]
        cols.append(unit(v))
    return cols


def phase(pos, d):
    half = d // 2
    f = [10000.0 ** (-i / half) for i in range(half)]
    return [(math.cos(pos * x), math.sin(pos * x)) for x in f]


def rotate(z, rot):
    half = len(z) // 2
    out = [0.0] * len(z)
    for i in range(half):
        c, s = rot[i]
        a, b = z[i], z[i + half]
        out[i] = c * a - s * b
        out[i + half] = s * a + c * b
    return out


def lift(z, alpha):
    d = len(z)
    prod = [z[i] * z[(i - 1) % d] for i in range(d)]
    return unit(z + [alpha * p for p in prod])


def addressed(x, pos, quadratic, rope=True, d=64):
    z = unit(x)
    if rope:
        z = rotate(z, phase(pos, d))
    return lift(z, math.sqrt(d)) if quadratic else z


def solve(a, b):
    """Solve A X = B by Gaussian elimination with partial pivoting (A square n x n, B r x w)."""
    n = len(a)
    r = len(b)
    w = len(b[0])
    aug = [a[i][:] + [0.0] * w for i in range(n)]
    for i in range(r):
        for j in range(w):
            aug[i][n + j] = b[i][j]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(aug[r][c]))
        aug[c], aug[p] = aug[p], aug[c]
        piv = aug[c][c]
        if abs(piv) < 1e-14:
            piv = 1e-14 if piv >= 0 else -1e-14
        for r in range(c + 1, n):
            f = aug[r][c] / piv
            if f:
                for j in range(c, n + w):
                    aug[r][j] -= f * aug[c][j]
    x = [[0.0] * w for _ in range(n)]
    for r in range(n - 1, -1, -1):
        piv = aug[r][r]
        for j in range(w):
            x[r][j] = (aug[r][n + j] - sum(aug[r][c] * x[c][j] for c in range(r + 1, n))) / piv
    return x


def jacobi_eigvals(a):
    n = len(a)
    m = [row[:] for row in a]
    for _ in range(80):
        p, q = max(((i, j) for i in range(n) for j in range(i + 1, n)), key=lambda ij: abs(m[ij[0]][ij[1]]))
        if abs(m[p][q]) < 1e-9:
            break
        theta = 0.5 * math.atan2(2 * m[p][q], m[q][q] - m[p][p])
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            akp, akq = m[k][p], m[k][q]
            m[k][p], m[k][q] = c * akp - s * akq, s * akp + c * akq
        for k in range(n):
            apk, aqk = m[p][k], m[q][k]
            m[p][k], m[q][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted((m[i][i] for i in range(n)), reverse=True)


def coeff(q, k, pos, gammas=GAMMA, lam0=0.0001, d=64, C=64):
    m = len(k)
    qk = [[sum(a * b for a, b in zip(qi, kj)) for kj in k] for qi in q]
    kk = [[sum(a * b for a, b in zip(ki, kj)) for kj in k] for ki in k]
    out = [[0.0] * m for _ in range(m)]
    steps = [p // C for p in pos]
    for g in gammas:
        for step in set(steps):
            disc = 1.0 if g == 1.0 else g ** step
            lam_eff = lam0 * (1 - g * disc) / (1 - g) / disc if g != 1.0 else lam0
            reg = [[kk[i][j] + (lam_eff if i == j else 0.0) for j in range(m)] for i in range(m)]
            rows = [qi for qi, s in enumerate(steps) if s == step]
            sub = [[qk[qi][j] for qi in rows] for j in range(m)]
            sol = solve(reg, sub)
            for r, qi in enumerate(rows):
                for j in range(m):
                    out[qi][j] += sol[j][r] / len(gammas)
    return out


def run(seed, n, d=64, episodes=16, configs=None):
    rng = random.Random(seed)
    m = n * n
    wp = list(range(m))
    rp = [round(2049 + (4095 - 2049) * i / (m - 1)) for i in range(m)]
    idx = list(range(n))
    xor = [idx[i] ^ idx[j] for i in range(n) for j in range(n)]
    acc = {key: 0 for key in configs}
    tot = 0
    diag = {}
    for ep in range(episodes):
        F = frame(rng, d, 2 * n)
        keys = [[F[i][c] + F[n + j][c] for c in range(d)] for i in range(n) for j in range(n)]
        codes = rng.sample(range(256), n)
        table = [codes[xor[i]] for i in range(m)]
        wperm = list(range(m))
        rng.shuffle(wperm)
        rperm = list(range(m))
        rng.shuffle(rperm)
        x = [keys[i] for i in wperm]
        z = [keys[i] for i in rperm]
        labels = [table[i] for i in wperm]
        y = [table[i] for i in rperm]
        # decoys (strike.py:638-646): position shuffle, XOR-index cyclic derangement, cross-episode roll
        dp = list(range(m))
        rng.shuffle(dp)
        shuf = [labels[i] for i in dp]
        shift = rng.randint(1, n - 1)
        changed = [codes[(xor[wperm[wi]] + shift) % n] for wi in range(m)]
        codes2 = rng.sample(range(256), n)
        cross = [codes2[xor[i]] for i in wperm]
        decoy_map = {"shuffle": shuf, "deranged": changed, "cross_episode": cross}
        for key, (quad, rope, gammas, fixed_pos, decoy) in configs.items():
            at = [0] * m if fixed_pos else wp
            pos = [0] * m if fixed_pos else rp
            K = [addressed(xx, t, quad, rope, d) for xx, t in zip(x, at)]
            Q = [addressed(zz, t, quad, rope, d) for zz, t in zip(z, pos)]
            Cm = coeff(Q, K, pos, gammas, d=d)
            dec_labels = decoy_map.get(decoy, labels)
            for qi in range(m):
                scores = {}
                for wi in range(m):
                    scores[dec_labels[wi]] = scores.get(dec_labels[wi], 0.0) + Cm[qi][wi]
                best_score, best_code = 0.0, 256
                for c in range(256):
                    s = scores.get(c, 0.0)
                    if s > best_score or (s == best_score and c < best_code):
                        best_score, best_code = s, c
                if best_code == y[qi]:
                    acc[key] += 1
            if ep == 0 and key == "quad_live" and n == 8:
                kk = [[sum(a * b for a, b in zip(ki, kj)) for kj in K] for ki in K]
                ev = jacobi_eigvals(kk)
                diag["eigs_top10"] = [round(v, 4) for v in ev[:10]]
                diag["eigs_bottom10"] = [round(v, 5) for v in ev[-10:]]
                diag["rank_gt_1e6"] = sum(v > 1e-6 for v in ev)
                diag["lam_eff_g096_first_last"] = [
                    round(0.0001 * (1 - 0.96 * 0.96 ** (p // 64)) / (1 - 0.96) / (0.96 ** (p // 64)), 5)
                    for p in (rp[0], rp[-1])
                ]
                diag["lam_eff_g070_first_last"] = [
                    round(0.0001 * (1 - 0.70 * 0.70 ** (p // 64)) / (1 - 0.70) / (0.70 ** (p // 64)), 3)
                    for p in (rp[0], rp[-1])
                ]
                # matched-key cosine under RoPE vs NoPE for quadratic lift
                wi_of = {v: i for i, v in enumerate(wperm)}
                qi_of = {v: i for i, v in enumerate(rperm)}
                pairs = [(qi_of[i], wi_of[i]) for i in range(m)]
                matched = [sum(a * b for a, b in zip(Q[qi], K[wi])) for qi, wi in pairs]
                diag["matched_cos_quad_rope"] = [round(min(matched), 4), round(sum(matched) / m, 4)]
                Kn = [addressed(xx, 0, True, False, d) for xx in x]
                Qn = [addressed(zz, 0, True, False, d) for zz in z]
                mn = [sum(a * b for a, b in zip(Qn[qi], Kn[wi])) for qi, wi in pairs]
                diag["matched_cos_quad_nope"] = [round(min(mn), 4), round(sum(mn) / m, 4)]
        tot += m
    return {k: round(100 * v / tot, 2) for k, v in acc.items()}, diag


if __name__ == "__main__":
    ep = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    configs = {
        "quad_fixed": (True, False, (1.0,), True, None),
        "quad_live": (True, True, GAMMA, False, None),
        "quad_rope_slow0995": (True, True, (0.995,), False, None),
        "quad_rope_nodecay": (True, True, (1.0,), False, None),
        "quad_nope_decay": (True, False, GAMMA, False, None),
        "quad_nope_slow0995": (True, False, (0.995,), False, None),
        "lin_fixed": (False, False, (1.0,), True, None),
        "lin_live": (False, True, GAMMA, False, None),
        "lin_rope_nodecay": (False, True, (1.0,), False, None),
        "lin_nope_decay": (False, False, GAMMA, False, None),
        "quad_live_shuf": (True, True, GAMMA, False, "shuffle"),
        "quad_live_deranged": (True, True, GAMMA, False, "deranged"),
        "quad_live_cross": (True, True, GAMMA, False, "cross_episode"),
        "quad_fixed_shuf": (True, False, (1.0,), True, "shuffle"),
        "quad_fixed_deranged": (True, False, (1.0,), True, "deranged"),
        "quad_fixed_cross": (True, False, (1.0,), True, "cross_episode"),
        "quad_nope_slow_shuf": (True, False, (0.995,), False, "shuffle"),
    }
    for n in (2, 8):
        res, diag = run(17, n, episodes=ep, configs=configs)
        print("n=%d episodes=%d d=64" % (n, ep))
        for k, v in res.items():
            print("  %-22s %6.2f" % (k, v))
        if diag:
            print("  diag:", diag)
