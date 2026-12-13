#!/usr/bin/env python3
"""Synthetic simulations behind the known-answer floors of PREREG.md section 7.2.

Standard library only. No record data. Run: python3 -I -B ka_floor_sims.py [name ...]
With no name it runs all. Each simulation seeds random.Random from the SHA-256 of
`pulse-check|v1|KA-SIM|<name>|NA|SIM|1` (first 8 bytes) and prints the seed.
Floor rule: p_low = the smaller of (rate minus 2 standard errors) and (1 minus 3 over the replicate count). The floor is the largest t with
P(Bin(200, p_low) < t) at most 0.005.
Reduced draws (999 instead of 9,999) are used inside each replicate for speed.
"""
import hashlib, math, random, sys
from math import comb


def seeded(name):
    key = "pulse-check|v1|KA-SIM|%s|NA|SIM|1" % name
    seed = int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big")
    print("[%s] seed key %s seed %d" % (name, key, seed))
    return random.Random(seed)


def floor_for(rate, reps, n=200):
    se = math.sqrt(rate * (1 - rate) / reps)
    p_low = max(min(rate - 2 * se, 1 - 3.0 / reps), 1e-9)
    cdf = 0.0
    for k in range(n + 1):
        pk = comb(n, k) * p_low ** k * (1 - p_low) ** (n - k)
        if cdf + pk > 0.005:
            return k, p_low
        cdf += pk
    return n, p_low


def ceiling_for(p, n=200):
    # smallest c with P(X > c) <= 0.005
    tail = 1.0
    for c in range(n + 1):
        tail -= comb(n, c) * p ** c * (1 - p) ** (n - c)
        if tail <= 0.005:
            return c
    return n


def pop_sd(xs):
    m = sum(xs) / len(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / len(xs))


def report(name, rate, reps):
    t, pl = floor_for(rate, reps)
    print("[%s] rate %.3f over %d reps, p_low %.3f, floor %d of 200" % (name, rate, reps, pl, t))


def ka1(reps=20000):
    rnd = seeded("KA-1")
    ok = 0
    for _ in range(reps):
        c = 186
        y = [1 if rnd.random() < (0.62 if i < c else 0.92) else 0 for i in range(280)]
        d = sum(y[c:]) / (280 - c) - sum(y[:c]) / c
        ph = sum(y) / 280
        sd = math.sqrt(ph * (1 - ph) * (1 / c + 1 / (280 - c)))
        ctl = max(abs(sum(y[p:c]) / (c - p) - sum(y[:p]) / p) for p in range(30, c - 29, 10))
        if d - ctl >= sd and d / sd >= 1.383:
            ok += 1
    report("KA-1", ok / reps, reps)


def foil(reps=1500, perm=199):
    rnd = seeded("KA-0-foil")
    wo = 0
    for _ in range(reps):
        y = [1 if rnd.random() < 0.7 else 0 for _ in range(280)]
        c = 186
        d = sum(y[c:]) / 94 - sum(y[:c]) / c
        cnt = 0
        for _ in range(perm):
            z = y[:]
            rnd.shuffle(z)
            if sum(z[c:]) / 94 - sum(z[:c]) / c >= d:
                cnt += 1
        if (1 + cnt) / (perm + 1) <= 0.25:
            wo += 1
    report("KA-0-foil", wo / reps, reps)


def ka2_trap(reps=600, perm=199):
    rnd = seeded("KA-2")
    trap = 0
    hold = 0
    for _ in range(reps):
        y = [1 if rnd.random() < 0.7 else 0]
        for _ in range(279):
            stay = 0.95 if y[-1] == 1 else 0.8833
            y.append(y[-1] if rnd.random() < stay else 1 - y[-1])
        c = 186
        d = sum(y[c:]) / 94 - sum(y[:c]) / c
        cs = sum(1 for _ in range(perm) if (lambda z: (rnd.shuffle(z), sum(z[c:]) / 94 - sum(z[:c]) / c)[1])(y[:]) >= d)
        ps = (1 + cs) / (perm + 1)
        ct = 0
        for s in range(1, 280):
            z = y[s:] + y[:s]
            if sum(z[c:]) / 94 - sum(z[:c]) / c >= d:
                ct += 1
        pt = (1 + ct) / 280
        if ps <= 1 / 12:
            trap += 1
            if pt <= 1 / 12:
                hold += 1
    report("KA-2-trap(shuffled null alone, p<=1/12)", trap / reps, reps)
    print("[KA-2] both nulls p<=1/12 rate %.3f (control not applied, so an upper bound)" % (hold / reps))
    print("[KA-2] false-HOLDS ceiling at nominal 1/12 by the stated principle: %d" % ceiling_for(1 / 12))


def ka3(factor=0.2, reps=300, perm=299):
    rnd = seeded("KA-3-%s" % factor)
    s = math.sqrt(0.7)
    mu = math.log(412)
    ok = 0
    for _ in range(reps):
        b = [math.exp(rnd.gauss(mu, s)) for _ in range(199)]
        a = [factor * math.exp(rnd.gauss(mu, s)) for _ in range(27)]
        d = sum(a) / 27 - sum(b) / 199
        pool = b + a
        ds = []
        cnt = 0
        for _ in range(perm):
            rnd.shuffle(pool)
            dd = sum(pool[199:]) / 27 - sum(pool[:199]) / 199
            ds.append(dd)
            if dd <= d:
                cnt += 1
        p = (1 + cnt) / (perm + 1)
        sd = pop_sd(ds)
        ctl = 0
        for st in range(0, 199 - 27 + 1, 20):
            w = b[st:st + 27]
            r = b[:st] + b[st + 27:]
            ctl = max(ctl, abs(sum(w) / 27 - sum(r) / len(r)))
        if p <= 1 / 12 and (-d - ctl) >= sd:
            ok += 1
    report("KA-3 factor %s" % factor, ok / reps, reps)


def _blocks(seq, L):
    nb = len(seq) // L
    return [seq[i * L:(i + 1) * L] for i in range(nb)], seq[nb * L:]


def _perm_blocks(rnd, seq, L):
    bl, tail = _blocks(seq, L)
    rnd.shuffle(bl)
    out = []
    for b in bl:
        out.extend(b)
    return out + tail


def _net_a20(rnd, grp, comp, L, perm):
    n = len(comp)
    n1 = sum(grp)
    if n1 == 0 or n1 == n:
        return False

    def D(g, c):
        a = [x for x, gg in zip(c, g) if gg]
        b = [x for x, gg in zip(c, g) if not gg]
        return sum(a) / len(a) - sum(b) / len(b)
    d = D(grp, comp)
    cs = ct = 0
    ds = []
    for _ in range(perm):
        z = comp[:]
        rnd.shuffle(z)
        dd = D(grp, z)
        ds.append(dd)
        if dd >= d:
            cs += 1
        w = _perm_blocks(rnd, comp[:], L)
        if D(grp, w) >= d:
            ct += 1
    p = max((1 + cs) / (perm + 1), (1 + ct) / (perm + 1))
    par = [i % 2 for i in range(n)]
    if sum(par) in (0, n):
        return False
    ctl = abs(D([bool(x) for x in par], comp))
    return p <= 1 / 12 and d - ctl >= pop_sd(ds)


def ka4(reps=300, perm=199, swap=False):
    rnd = seeded("KA-4%s" % ("F" if swap else ""))
    ok = 0
    for _ in range(reps):
        grp = [True] * 35 + [False] * 16
        rnd.shuffle(grp)
        pe, po = (0.44, 0.97) if swap else (0.97, 0.44)
        comp = [1 if rnd.random() < (pe if g else po) else 0 for g in grp]
        comp2 = [c if rnd.random() > 0.03 else 1 - c for c in comp]
        n0 = _net_a20(rnd, grp, comp, 6, perm)
        n1 = _net_a20(rnd, grp[-25:], comp[-25:], 3, perm)
        n2 = _net_a20(rnd, grp, comp2, 6, perm)
        if n0 and n1 and n2:
            ok += 1
    report("KA-4%s" % (" swapped labels" if swap else ""), ok / reps, reps)


def ka5p(reps=300, perm=499, contiguous=False):
    rnd = seeded("KA-5p%s" % ("-contig" if contiguous else ""))
    ok = 0
    for _ in range(reps):
        inc = [(sig, sig) for sig in range(8) for _ in range(3)]  # (signature, family)
        if not contiguous:
            rnd.shuffle(inc)
        sigs = [s for s, _ in inc]
        fam = [f for _, f in inc]
        day = [rnd.randrange(3) for _ in inc]

        def E(fl):
            return sum(1 for s in range(8) if len({f for si, f in zip(sigs, fl) if si == s}) == 1)
        e = E(fam)
        es = []
        cs = ct = 0
        for _ in range(perm):
            z = fam[:]
            for dd in range(3):
                idx = [i for i in range(24) if day[i] == dd]
                v = [z[i] for i in idx]
                rnd.shuffle(v)
                for i, x in zip(idx, v):
                    z[i] = x
            ee = E(z)
            es.append(ee)
            if ee >= e:
                cs += 1
            if E(_perm_blocks(rnd, fam[:], 3)) >= e:
                ct += 1
        p = max((1 + cs) / (perm + 1), (1 + ct) / (perm + 1))
        if p <= 1 / 12 and e - sum(es) / perm >= pop_sd(es):
            ok += 1
    report("KA-5p%s" % (" contiguous order" if contiguous else " random order"), ok / reps, reps)


def ka6p(reps=300, nodecoy=False, planted=True, decoys=20, cand=200, use_sd=True):
    """F1 planted step: units are audit-like rows. Discovery 210, sealed 59.
    Rate 0.5 before unit 120 then 0.8 (planted) or flat 0.65 (no plant).
    Pattern: best cut in discovery. Null decoys: labels permuted over all units pooled."""
    rnd = seeded("KA-6p-%s-%d-%s" % ("plant" if planted else "null", decoys, "sd" if use_sd else "nosd"))
    ok = 0
    nd, ns = 210, 59

    def best_cut(y, rng, ncand):
        pre = [0]
        for v in y[:nd]:
            pre.append(pre[-1] + v)
        best = None
        for c in rng(ncand):
            a = pre[c] / c
            b = (pre[nd] - pre[c]) / (nd - c)
            if best is None or abs(b - a) > abs(best[1]):
                best = (c, b - a, a)
        return best

    for _ in range(reps):
        y = [1 if rnd.random() < ((0.5 if i < 120 else 0.8) if planted else 0.65) else 0 for i in range(nd + ns)]
        allc = list(range(15, nd - 14))
        c, dd, a = best_cut(y, lambda k: allc, 0)
        sign = 1 if dd >= 0 else -1
        seal = sum(y[nd:]) / ns
        eff = sign * (seal - a)
        # pooled shuffled-null p by normal approximation: A vs sealed, z for one-sided 1/80
        na = c
        ph = (sum(y[:c]) + sum(y[nd:])) / (na + ns)
        sd = math.sqrt(max(ph * (1 - ph), 1e-9) * (1 / na + 1 / ns))
        z_ok = eff / sd >= 2.24
        decs = []
        for _d in range(decoys):
            z = y[:]
            rnd.shuffle(z)
            cc, d2, a2 = best_cut(z, lambda k: [rnd.choice(allc) for _ in range(k)], cand)
            s2 = 1 if d2 >= 0 else -1
            decs.append(s2 * (sum(z[nd:]) / ns - a2))
        decs.sort()
        thr = decs[math.ceil(0.95 * decoys) - 1] + (pop_sd(decs) if use_sd else 0.0)
        if z_ok and eff >= thr:
            ok += 1
    report("KA-6p F1 %s world" % ("planted" if planted else "no-plant"), ok / reps, reps)


ALL = {
    "ka1": ka1, "foil": foil, "ka2": ka2_trap, "ka3": ka3,
    "ka4": ka4, "ka4f": lambda: ka4(swap=True),
    "ka5p": ka5p, "ka5pc": lambda: ka5p(contiguous=True),
    "ka6p": lambda: ka6p(decoys=100, use_sd=False),
    "ka6pn": lambda: ka6p(planted=False, decoys=100, use_sd=False),
    "ka6p20": lambda: ka6p(decoys=20, use_sd=False),
    "ka6p20sd": lambda: ka6p(decoys=20, use_sd=True),
    "ka6p100sd": lambda: ka6p(decoys=100, use_sd=True),
}

# ---------------------------------------------------------------------------
# Full Part 3 program model: both nets, both nulls, 100 null decoys.
# Units: 210 discovery rows and 59 sealed rows. Net 2 is an independent noisy
# copy of the outcomes (each flipped with probability 0.05). Block length 4.
# ---------------------------------------------------------------------------
ND, NS = 210, 59


def _mean(xs):
    return sum(xs) / len(xs)


def lag1(x):
    """Lag-1 autocorrelation of a series: sum of products of consecutive centred values over the sum of squares."""
    m = sum(x) / len(x)
    num = sum((x[i] - m) * (x[i + 1] - m) for i in range(len(x) - 1))
    den = sum((v - m) ** 2 for v in x)
    return num / den if den > 0 else 0.0


def _gen(rnd, mode):
    if mode == "plant":
        return [1 if rnd.random() < (0.5 if i < 120 else 0.8) else 0 for i in range(ND + NS)]
    if mode == "chain":
        y = [1 if rnd.random() < 0.7 else 0]
        for _ in range(ND + NS - 1):
            stay = 0.95 if y[-1] == 1 else 0.8833
            y.append(y[-1] if rnd.random() < stay else 1 - y[-1])
        return y
    return [1 if rnd.random() < 0.65 else 0 for _ in range(ND + NS)]


def _best_cut(y, cuts):
    pre = [0]
    for v in y[:ND]:
        pre.append(pre[-1] + v)
    best = None
    for c in cuts:
        a = pre[c] / c
        b = (pre[ND] - pre[c]) / (ND - c)
        if best is None or abs(b - a) > abs(best[1]):
            best = (c, b - a, a)
    return best


def _pooled_D(seq, c):
    # group A is the first c pooled units, group B the rest
    return _mean(seq[c:]) - _mean(seq[:c])


def _p_pair(rnd, y, c, sign, draws):
    seq = y[:c] + y[ND:]
    d = sign * _pooled_D(seq, c)
    cs = ct = 0
    for _ in range(draws):
        z = seq[:]
        rnd.shuffle(z)
        if sign * _pooled_D(z, c) >= d:
            cs += 1
        w = _perm_blocks(rnd, seq[:], 4)
        if sign * _pooled_D(w, c) >= d:
            ct += 1
    return (1 + cs) / (draws + 1), (1 + ct) / (draws + 1)


def full_program(mode, reps=1000, draws=399, decoys=100, cand=200, broken=False, decoy_block=0):
    rnd = seeded("KA-6-full-%s%s%s" % (mode, "-broken" if broken else "", "-dblock%d" % decoy_block if decoy_block else ""))
    allc = list(range(15, ND - 14))
    ok = 0
    for _ in range(reps):
        y = _gen(rnd, mode)
        y2 = [v if rnd.random() > 0.05 else 1 - v for v in y]
        c, dd, a = _best_cut(y, allc)
        sign = 1 if dd >= 0 else -1
        ps1 = _p_pair(rnd, y, c, sign, draws)
        ps2 = _p_pair(rnd, y2, c, sign, draws)
        if broken:
            # no block null, no decoys, no capacity rule: shuffled nulls only
            if ps1[0] <= 1 / 80 and ps2[0] <= 1 / 80:
                ok += 1
            continue
        if max(ps1 + ps2) > 1 / 80:
            continue
        eff = sign * (_mean(y[ND:]) - a)
        decs = []
        for _d in range(decoys):
            z = y[:]
            if decoy_block:
                z = _perm_blocks(rnd, z, decoy_block)
            else:
                rnd.shuffle(z)
            cc, d2, a2 = _best_cut(z, [rnd.choice(allc) for _ in range(cand)])
            s2 = 1 if d2 >= 0 else -1
            decs.append(s2 * (_mean(z[ND:]) - a2))
        decs.sort()
        if eff >= decs[math.ceil(0.95 * decoys) - 1]:
            ok += 1
    return ok / reps, reps


def ka6p_full():
    r, n = full_program("plant")
    report("KA-6p F1 full program, planted", r, n)
    r, n = full_program("null")
    report("KA-6p F1 full program, no plant (iid)", r, n)


def ka6c():
    r, n = full_program("chain")
    report("KA-6c full program on chain packs (false survivor rate, floor not used)", r, n)
    print("[KA-6c] false-survivor ceiling is 27 of 200, rate must be at most %.3f" % (27 / 200))
    r, n = full_program("chain", broken=True)
    report("KA-6c must-fail: broken runner (shuffled nulls only, no decoys) on chain packs", r, n)


def ka6_variant():
    """Candidate fix, not adopted: decoy labels permuted in blocks instead of one by one."""
    for L in (4, 12):
        r, n = full_program("chain", reps=400, decoy_block=L)
        report("KA-6c variant, decoys block-shuffled L=%d, chain packs (false rate)" % L, r, n)
        r, n = full_program("plant", reps=400, decoy_block=L)
        report("KA-6p variant, decoys block-shuffled L=%d, planted" % L, r, n)


ALL["ka6variant"] = ka6_variant
ALL["ka6pfull"] = ka6p_full
ALL["ka6c"] = ka6c

# ---------------------------------------------------------------------------
# Decoy constructions for the full Part 3 program, over a range of serial
# correlation. Autocorrelated worlds are two-state chains with lag-1
# autocorrelation lam and stationary share pi(t) (0.7 with no plant, 0.5 then 0.8
# with the plant, step at unit 120). Transition probabilities for share pi:
#   P(0 to 1) = pi (1 - lam), P(1 to 0) = (1 - pi) (1 - lam).
# Net 2 noise model: y2[i] = y[i] flipped with probability 0.05, drawn after y.
# Draw scheme per world, in this order: generate y, flip for y2, find the best cut
# on y, then for each of net 1 and net 2 and for 399 draws: one rnd.shuffle of the
# pooled sequence (shuffled null) then one block permutation with block length 4
# (time-structure null). p = (1 + count at least as extreme) / 400. All four p
# must be at most 1/80. Then 100 decoys, each built by the decoy variant, 200
# candidate cuts drawn uniformly, best by absolute discovery D, sealed effect in
# its own direction, pass at the 95th smallest of 100.
# ---------------------------------------------------------------------------

def _gen_lam(rnd, mode, lam):
    def pi_at(i):
        if mode == "plant":
            return 0.5 if i < 120 else 0.8
        return 0.7
    y = [1 if rnd.random() < pi_at(0) else 0]
    for i in range(1, ND + NS):
        pi = pi_at(i)
        q = pi * (1 - lam)
        r = (1 - pi) * (1 - lam)
        if y[-1] == 1:
            y.append(0 if rnd.random() < r else 1)
        else:
            y.append(1 if rnd.random() < q else 0)
    return y


def _resid_rho(y, c):
    num = den = 0.0
    segs = [y[:c], y[c:ND]]
    for sg in segs:
        m = _mean(sg)
        r = [v - m for v in sg]
        num += sum(r[i] * r[i + 1] for i in range(len(r) - 1))
        den += sum(v * v for v in r)
    rho = num / den if den > 0 else 0.0
    return min(max(rho, 0.0), 0.95)


def _decoy_series(rnd, y, variant, c):
    n = len(y)
    if variant == "iid":
        z = y[:]
        rnd.shuffle(z)
        return z
    if variant == "b4":
        return _perm_blocks(rnd, y[:], 4)
    if variant == "b12":
        return _perm_blocks(rnd, y[:], 12)
    if variant == "shift":
        s = rnd.randint(1, n - 1)
        return y[s:] + y[:s]
    if variant == "auto":
        rho = _resid_rho(y, c)
        L = min(max(math.ceil((1 + rho) / (1 - rho)), 1), n // 8)
        return _perm_blocks(rnd, y[:], L)
    raise ValueError(variant)


def full_grid(variant, lam, mode, reps=1000, draws=399, decoys=100, cand=200):
    rnd = seeded("KA-6-grid-%s-%s-%s" % (variant, lam, mode))
    allc = list(range(15, ND - 14))
    ok = 0
    for _ in range(reps):
        y = _gen_lam(rnd, mode, lam)
        y2 = [v if rnd.random() > 0.05 else 1 - v for v in y]
        c, dd, a = _best_cut(y, allc)
        sign = 1 if dd >= 0 else -1
        ps1 = _p_pair(rnd, y, c, sign, draws)
        ps2 = _p_pair(rnd, y2, c, sign, draws)
        if max(ps1 + ps2) > 1 / 80:
            continue
        eff = sign * (_mean(y[ND:]) - a)
        decs = []
        for _d in range(decoys):
            z = _decoy_series(rnd, y, variant, c)
            cc, d2, a2 = _best_cut(z, [rnd.choice(allc) for _ in range(cand)])
            s2 = 1 if d2 >= 0 else -1
            decs.append(s2 * (_mean(z[ND:]) - a2))
        decs.sort()
        if eff >= decs[math.ceil(0.95 * decoys) - 1]:
            ok += 1
    print("[grid] variant=%s lam=%s mode=%s rate=%.3f reps=%d" % (variant, lam, mode, ok / reps, reps))
    return ok / reps


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "grid":
    full_grid(sys.argv[2], float(sys.argv[3]), sys.argv[4], reps=int(sys.argv[5]) if len(sys.argv) > 5 else 1000)
    sys.exit(0)


# Chosen construction: decoys by one circular shift of the pooled time-ordered
# outcome sequence (variant "shift"). Autocorrelation range: lam in LAMS.
LAMS = [0.0, 0.3, 0.5, 0.7, 0.833, 0.9]


def ka6c_final():
    worst = 0.0
    for lam in LAMS:
        r = full_grid("shift", lam, "chain")
        worst = max(worst, r)
    print("[KA-6c] worst false-survivor rate over lam range: %.3f, ceiling %.3f (27 of 200)" % (worst, 27 / 200))
    r, n = full_program("chain", broken=True)
    report("KA-6c must-fail, shuffled nulls only and no decoys, lam 0.833", r, n)


def ka6p_final():
    r = full_grid("shift", 0.0, "plant")
    report("KA-6p F1 full program, shift decoys, planted, lam 0", r, 1000)
    for lam in LAMS[1:]:
        full_grid("shift", lam, "plant")


ALL["ka6c"] = ka6c_final
ALL["ka6pfull"] = ka6p_final


# ---------------------------------------------------------------------------
# Round 7: two decoy constructions side by side, and the stricter level.
#   "shift": one circular shift of the pooled sequence (no scale).
#   "auto" : block permutation of the pooled sequence with the block length
#            L = min(max(ceil((1 + rho) / (1 - rho)), 1), floor(n / 8)),
#            n the number of pooled units, rho the lag-1 autocorrelation of the
#            discovery outcomes after removing the mean of each side of the
#            pattern's cut (pairs that straddle the cut are not used), clamped
#            to 0 to 0.95. If the estimate is undefined (no variance on either
#            side) rho is 0.95, the most conservative value.
# Levels: the 95th smallest of 100 decoy effects (standard) and the 99th
# smallest (stricter).
# Worlds: "chain" and "plant" as above; "trend": share rises linearly from 0.5
# to 0.8 over all units; "step240": share 0.5 up to unit 240 (inside the sealed
# part), 0.8 after.
# Net 2: noise "flip" (y with 5 percent of outcomes flipped) or "redraw" (an
# independent new world of the same kind and autocorrelation).
# ---------------------------------------------------------------------------

def _resid_rho2(y, c):
    num = den = 0.0
    for sg in (y[:c], y[c:ND]):
        m = _mean(sg)
        r = [v - m for v in sg]
        num += sum(r[i] * r[i + 1] for i in range(len(r) - 1))
        den += sum(v * v for v in r)
    if den <= 0:
        return 0.95
    return min(max(num / den, 0.0), 0.95)


def auto_block_length(y, c):
    n = len(y)
    rho = _resid_rho2(y, c)
    return min(max(math.ceil((1 + rho) / (1 - rho)), 1), n // 8)


def _gen_world(rnd, mode, lam):
    n = ND + NS

    def pi_at(i):
        if mode == "plant":
            return 0.5 if i < 120 else 0.8
        if mode == "trend":
            return 0.5 + 0.3 * i / (n - 1)
        if mode == "step240":
            return 0.5 if i < 240 else 0.8
        return 0.7
    y = [1 if rnd.random() < pi_at(0) else 0]
    for i in range(1, n):
        pi = pi_at(i)
        q = pi * (1 - lam)
        r = (1 - pi) * (1 - lam)
        if y[-1] == 1:
            y.append(0 if rnd.random() < r else 1)
        else:
            y.append(1 if rnd.random() < q else 0)
    return y


def _decoy_effect(rnd, y, variant, c, L, allc, cand):
    n = len(y)
    if variant == "shift":
        sh = rnd.randint(1, n - 1)
        z = y[sh:] + y[:sh]
    else:
        z = _perm_blocks(rnd, y[:], L)
    cc, d2, a2 = _best_cut(z, [rnd.choice(allc) for _ in range(cand)])
    s2 = 1 if d2 >= 0 else -1
    return s2 * (_mean(z[ND:]) - a2)


def grid2(lam, mode, noise="flip", reps=1000, draws=399, decoys=100, cand=200):
    rnd = seeded("KA-6-grid2-%s-%s-%s" % (lam, mode, noise))
    allc = list(range(15, ND - 14))
    cnt = {"shift95": 0, "shift99": 0, "auto95": 0, "auto99": 0, "auto95_not_shift95": 0,
           "shift95_not_auto95": 0, "p_ok": 0}
    Lsum = 0
    for _ in range(reps):
        y = _gen_world(rnd, mode, lam)
        if noise == "flip":
            y2 = [v if rnd.random() > 0.05 else 1 - v for v in y]
        else:
            y2 = _gen_world(rnd, mode, lam)
        c, dd, a = _best_cut(y, allc)
        sign = 1 if dd >= 0 else -1
        ps1 = _p_pair(rnd, y, c, sign, draws)
        ps2 = _p_pair(rnd, y2, c, sign, draws)
        if max(ps1 + ps2) > 1 / 80:
            continue
        cnt["p_ok"] += 1
        eff = sign * (_mean(y[ND:]) - a)
        L = auto_block_length(y, c)
        Lsum += L
        res = {}
        for variant in ("shift", "auto"):
            decs = sorted(_decoy_effect(rnd, y, variant, c, L, allc, cand) for _ in range(decoys))
            res[variant + "95"] = eff >= decs[math.ceil(0.95 * decoys) - 1]
            res[variant + "99"] = eff >= decs[math.ceil(0.99 * decoys) - 1]
        # rule as written: the 99th smallest applies only if the measured lag-1 of the
        # discovery outcomes exceeds 0.9
        use99 = lag1(y[:ND]) > 0.9
        res["shift_rule"] = res["shift99"] if use99 else res["shift95"]
        cnt["shift_rule"] = cnt.get("shift_rule", 0) + (1 if res["shift_rule"] else 0)
        for k in ("shift95", "shift99", "auto95", "auto99"):
            cnt[k] += 1 if res[k] else 0
        cnt["auto95_not_shift95"] += 1 if (res["auto95"] and not res["shift95"]) else 0
        cnt["shift95_not_auto95"] += 1 if (res["shift95"] and not res["auto95"]) else 0
    out = {k: round(v / reps, 3) for k, v in cnt.items()}
    out["mean_L_when_p_ok"] = round(Lsum / max(cnt["p_ok"], 1), 1)
    print("[grid2] lam=%s mode=%s noise=%s reps=%d %s" % (lam, mode, noise, reps, out))
    return out


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "grid2":
    grid2(float(sys.argv[2]), sys.argv[3], sys.argv[4], reps=int(sys.argv[5]) if len(sys.argv) > 5 else 1000)
    sys.exit(0)


def broken_runner(lam=0.833, noise="flip", reps=1000, draws=399):
    """Must-fail runner: shuffled nulls only, no decoys, no capacity rule, chain packs."""
    rnd = seeded("KA-6c-broken-%s-%s" % (lam, noise))
    allc = list(range(15, ND - 14))
    ok = 0
    for _ in range(reps):
        y = _gen_world(rnd, "chain", lam)
        y2 = [v if rnd.random() > 0.05 else 1 - v for v in y] if noise == "flip" else _gen_world(rnd, "chain", lam)
        c, dd, a = _best_cut(y, allc)
        sign = 1 if dd >= 0 else -1
        p1 = _p_pair(rnd, y, c, sign, draws)[0]
        p2 = _p_pair(rnd, y2, c, sign, draws)[0]
        if p1 <= 1 / 80 and p2 <= 1 / 80:
            ok += 1
    report("KA-6c must-fail broken runner, lam %s, net 2 %s" % (lam, noise), ok / reps, reps)


def ka6_round7():
    """Primary decoys: circular shift. Sensitivity: block length from discovery.
    Stricter level (99th smallest of 100) applies if lag1 of the discovery outcomes exceeds 0.9."""
    print("[round7] block length formula: L = min(max(ceil((1+rho)/(1-rho)),1), floor(n/8)), rho from discovery residuals, clamp 0..0.95, undefined -> 0.95")
    for lam in (0.0, 0.3, 0.5, 0.7, 0.833, 0.9, 0.95):
        grid2(lam, "chain", "flip")
    for lam in (0.0, 0.3, 0.5, 0.7, 0.833, 0.9, 0.95):
        grid2(lam, "plant", "flip")
    for lam in (0.0, 0.9):
        grid2(lam, "trend", "flip")
        grid2(lam, "step240", "flip")
    for lam in (0.833, 0.9, 0.95):
        grid2(lam, "chain", "redraw")
    for lam in (0.0, 0.9):
        grid2(lam, "plant", "redraw")
    broken_runner(0.833, "flip")
    broken_runner(0.833, "redraw")


ALL["ka6round7"] = ka6_round7
ALL["ka6broken"] = lambda: (broken_runner(0.833, "flip"), broken_runner(0.833, "redraw"))

if __name__ == "__main__":
    names = sys.argv[1:] or list(ALL)
    for n in names:
        ALL[n]()
