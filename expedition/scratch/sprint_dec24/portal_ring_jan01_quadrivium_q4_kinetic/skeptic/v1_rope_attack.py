#!/usr/bin/env python3
"""Adversarial RoPE / NTK / YaRN vs equant and Möbius phase clocks.

No training. Metrics are kernel geometry plus a stratified content-match
retrieval proxy. Every lambda / eccentricity below is reported, not picked
after the fact.

Endpoint-matched warps satisfy psi(0)=0 and psi(L-1)=L-1, so the lowest
frequency still accumulates the same total phase as unscaled RoPE. YaRN and
NTK are allowed to change that total phase: that is the extrapolation
mechanism. A warp that also multiplies frequencies is ablated as NTK+warp.
"""

from __future__ import annotations

import math
import random

DIM = 64
BASE = 10000.0
L_TRAIN = 256
L_TESTS = (256, 1024, 2048)
BETA_FAST = 32.0
BETA_SLOW = 1.0
N_TRIALS = 3
NEEDLES_PER_QUARTILE = 2
SEED = 20270101


def rope_omegas(dim, base):
    n = dim // 2
    return [base ** (-(2 * i) / dim) for i in range(n)]


def ntk_omegas(dim, base, scale):
    nb = base * (scale ** (dim / (dim - 2.0)))
    n = dim // 2
    return [nb ** (-(2 * i) / dim) for i in range(n)]


def _corr_dim(num_rotations, dim, base, max_pos):
    return (dim * math.log(max_pos / (num_rotations * 2.0 * math.pi))) / (2.0 * math.log(base))


def yarn_omegas(dim, base, scale, l_train, beta_fast=BETA_FAST, beta_slow=BETA_SLOW):
    n = dim // 2
    extrap = rope_omegas(dim, base)
    interp = [w / scale for w in extrap]
    low = math.floor(_corr_dim(beta_fast, dim, base, l_train))
    high = math.ceil(_corr_dim(beta_slow, dim, base, l_train))
    low = max(low, 0)
    high = min(high, n - 1)
    if low == high:
        high = low + 0.001
    out = []
    ramps = []
    for i in range(n):
        ramp = (i - low) / (high - low)
        ramp = 0.0 if ramp < 0.0 else (1.0 if ramp > 1.0 else ramp)
        out.append(extrap[i] * (1.0 - ramp) + interp[i] * ramp)
        ramps.append(ramp)
    if scale <= 1.0:
        mscale = 1.0
    else:
        mscale = 0.1 * math.log(scale) + 1.0
    return out, mscale, low, high, ramps


def mobius_phi(u, lam):
    """Endpoint-fixing PSL(2) map of [0,1]: faster at u=1 when lam>0."""
    return u / (1.0 + lam - lam * u)


def equant_theta(M, e, alpha=1.25, beta=0.75):
    q = beta * e
    c = alpha * e
    psi = M
    for _ in range(30):
        mc = math.atan2(math.sin(psi), math.cos(psi) + q)
        dm = (1.0 + q * math.cos(psi)) / (1.0 + q * q + 2.0 * q * math.cos(psi))
        err = mc - M
        psi -= err / dm
        if abs(err) < 1e-14:
            break
    return math.atan2(math.sin(psi), math.cos(psi) - c)


def make_psi(kind, L, param):
    """psi(t) for t=0..L-1, endpoint matched unless kind is 'raw'."""
    denom = float(L - 1)
    if kind == "linear":
        return list(range(L))
    if kind == "mobius":
        lam = param
        return [denom * mobius_phi(t / denom, lam) for t in range(L)]
    if kind == "loxo":
        lg = math.log(L)
        return [denom * math.log(1.0 + t) / lg for t in range(L)]
    if kind == "equant":
        e, mmax = param
        end = equant_theta(mmax, e)
        # guard tiny end
        return [denom * equant_theta(mmax * t / denom, e) / end for t in range(L)]
    raise ValueError(kind)


def kernel_from_query(psi, omegas, q, n):
    dphi = psi[q] - psi[n]
    return sum(math.cos(w * dphi) for w in omegas)


def adjacent_gaps(psi, omegas, q):
    """k(q, n) - k(q, n-1) for n=1..q, the local positional contrast."""
    ks = [kernel_from_query(psi, omegas, q, n) for n in range(q + 1)]
    gaps = [ks[n] - ks[n - 1] for n in range(1, q + 1)]
    return ks, gaps


def kernel_distortion(omegas_new, omegas_old, psi_new, l_train, q):
    """Max |k_new(q, q-delta) - k_old(delta)| / nfreq for delta=1..l_train-1.
    Old kernel is translation-invariant linear RoPE on the training grid.
    """
    nfreq = float(len(omegas_old))
    worst = 0.0
    # only deltas that fit in the test sequence
    max_d = min(l_train - 1, q)
    for delta in range(0, max_d + 1):
        knew = kernel_from_query(psi_new, omegas_new, q, q - delta)
        kold = sum(math.cos(w * delta) for w in omegas_old)
        worst = max(worst, abs(knew - kold) / nfreq)
    return worst


def stratified_retrieval(psi, omegas, mscale, l, trials, needles_per, seed):
    """Real-amplitude rotary proxy.

    score(n) = mscale * sum_i c_q[i] * c_n[i] * cos(omega_i * (psi[q]-psi[n]))
    Query content equals the needle content. Distractors are independent N(0,1).
    mscale multiplies the logit once (YaRN paper temperature), which does not
    change argmax when it is global — accuracy is therefore temperature-invariant.
    Margin is reported BOTH raw and temperature-scaled.
    """
    rng = random.Random(seed)
    nfreq = len(omegas)
    q = l - 1
    quartiles = []
    edges = [0, l // 4, l // 2, (3 * l) // 4, l - 1]
    acc = []
    raw_margin = []
    scaled_margin = []
    by_q = [[] for _ in range(4)]
    for qi in range(4):
        lo, hi = edges[qi], edges[qi + 1]
        hits = 0
        margins = []
        smargins = []
        n_queries = 0
        for _trial in range(trials):
            for j in range(needles_per):
                if hi - lo <= 1:
                    needle = lo
                else:
                    needle = lo + (j * (hi - lo - 1)) // needles_per
                    # jitter inside the quartile, reproducible
                    needle = lo + rng.randrange(0, max(1, hi - lo))
                if needle >= q:
                    needle = q - 1
                cq = [rng.gauss(0.0, 1.0) for _ in range(nfreq)]
                # one pass over positions would redo content; draw distractors on the fly
                # Store all contents: memory L*nfreq. L=2048, nfreq=32 -> 64k floats, fine.
                contents = [[rng.gauss(0.0, 1.0) for _ in range(nfreq)] for _ in range(l)]
                contents[needle] = cq
                best = -1e300
                best_i = -1
                needle_score = None
                for n in range(l):
                    dphi = psi[q] - psi[n]
                    s = 0.0
                    cn = contents[n]
                    for i in range(nfreq):
                        s += cq[i] * cn[i] * math.cos(omegas[i] * dphi)
                    if n == needle:
                        needle_score = s
                    if n != q and s > best:
                        # query position excluded (causal self-match is trivial)
                        best = s
                        best_i = n
                # self at q is excluded; needle should beat other keys
                hit = 1 if best_i == needle else 0
                hits += hit
                marg = needle_score - best
                margins.append(marg)
                smargins.append(mscale * marg)
                n_queries += 1
                by_q[qi].append(marg)
        acc.append(hits / n_queries)
        raw_margin.append(sum(margins) / len(margins))
        scaled_margin.append(sum(smargins) / len(smargins))
    # favorable regime: needles only in the last 10% (already partly Q4). Separate pass.
    lo = int(0.9 * (l - 1))
    fav_hits = 0
    fav_m = []
    fav_n = 0
    for _trial in range(trials):
        for _j in range(needles_per):
            needle = lo + rng.randrange(0, max(1, q - lo))
            cq = [rng.gauss(0.0, 1.0) for _ in range(nfreq)]
            contents = [[rng.gauss(0.0, 1.0) for _ in range(nfreq)] for _ in range(l)]
            contents[needle] = cq
            best = -1e300
            best_i = -1
            needle_score = None
            for n in range(q):  # strictly before query
                dphi = psi[q] - psi[n]
                s = 0.0
                cn = contents[n]
                for i in range(nfreq):
                    s += cq[i] * cn[i] * math.cos(omegas[i] * dphi)
                if n == needle:
                    needle_score = s
                if s > best:
                    best = s
                    best_i = n
            fav_hits += 1 if best_i == needle else 0
            fav_m.append(needle_score - best)
            fav_n += 1
    favorable = (fav_hits / fav_n, sum(fav_m) / len(fav_m))
    return acc, raw_margin, scaled_margin, favorable


def quartile_kernel(psi, omegas, l):
    """Mean of k(q, n)/nfreq inside each position quartile. Deterministic.

    A method that only sharpens the causal boundary scores high in Q4 and
    collapses in Q1. Uniform RoPE is flat in expectation across quartiles
    up to oscillation. This is the anti-toy metric.
    """
    q = l - 1
    nfreq = float(len(omegas))
    edges = [0, l // 4, l // 2, (3 * l) // 4, q]
    means = []
    mins = []
    for qi in range(4):
        lo, hi = edges[qi], edges[qi + 1]
        if hi <= lo:
            means.append(float("nan"))
            mins.append(float("nan"))
            continue
        acc = 0.0
        worst = 1e300
        count = 0
        for n in range(lo, hi):
            k = kernel_from_query(psi, omegas, q, n) / nfreq
            acc += k
            worst = min(worst, k)
            count += 1
        means.append(acc / count)
        mins.append(worst)
    return means, mins


def summarize_method(name, omegas, mscale, psi, l, omegas_train):
    q = l - 1
    _ks, gaps = adjacent_gaps(psi, omegas, q)
    # gaps[n-1] corresponds to contrast between n and n-1, n=1..q
    boundary = gaps[-1]
    tail_index = max(0, (l // 8) - 1)
    tail = gaps[tail_index]
    worst = min(gaps)
    qmeans, qmins = quartile_kernel(psi, omegas, l)
    # lowest-frequency total phase
    total_phase = omegas[-1] * (psi[-1] - psi[0])
    train_phase = omegas_train[-1] * (L_TRAIN - 1)
    distort = kernel_distortion(omegas, omegas_train, psi, L_TRAIN, q)
    acc, raw_m, sc_m, fav = stratified_retrieval(
        psi, omegas, mscale, l, N_TRIALS, NEEDLES_PER_QUARTILE, SEED + l
    )
    print(
        f"  {name}"
    )
    print(
        f"    toy_boundary_gap={boundary:.4f} tail_gap={tail:.4f} "
        f"worst_adj_gap={worst:.4f}"
    )
    print(
        "    kernel_mean_quartiles="
        + " ".join(f"{m:.4f}" for m in qmeans)
        + "  min_in_quartile="
        + " ".join(f"{m:.4f}" for m in qmins)
    )
    print(
        f"    lowfreq_total_phase={total_phase:.6e} train_lowfreq_phase={train_phase:.6e} "
        f"ratio={total_phase / train_phase:.4f} kernel_Linf_distort={distort:.4f}"
    )
    print(
        "    acc_quartiles="
        + " ".join(f"{a:.3f}" for a in acc)
        + f"  mean_acc={sum(acc)/4:.3f}  worst_q={min(acc):.3f}"
    )
    print(
        "    raw_margin_q="
        + " ".join(f"{m:.3f}" for m in raw_m)
        + f"  worst_margin={min(raw_m):.3f}"
    )
    print(
        f"    favorable_last10_acc={fav[0]:.3f} favorable_margin={fav[1]:.3f} "
        f"mscale={mscale:.4f} (argmax ignores global mscale)"
    )
    return {
        "worst_q": min(acc),
        "mean_acc": sum(acc) / 4,
        "fav": fav[0],
        "distort": distort,
        "boundary": boundary,
        "worst_gap": worst,
        "phase_ratio": total_phase / train_phase,
        "k_worst_q": min(qmeans),
        "k_q4": qmeans[3],
        "k_q1": qmeans[0],
    }


def main():
    omegas_train = rope_omegas(DIM, BASE)
    print(f"DIM={DIM} nfreq={DIM//2} base={BASE} L_train={L_TRAIN}")
    print(f"omega0={omegas_train[0]:.6e} omega_min={omegas_train[-1]:.6e}")
    print(
        f"rotations of highest freq inside train window: "
        f"{L_TRAIN * omegas_train[0] / (2*math.pi):.3f}"
    )
    _w, _m, low, high, ramps = yarn_omegas(DIM, BASE, 4.0, L_TRAIN)
    print(f"YaRN scale=4 ramp low={low} high={high} ramp[0]={ramps[0]:.3f} ramp[-1]={ramps[-1]:.3f}")
    # sanity: scale 1 YaRN == RoPE
    w1, _, _, _, _ = yarn_omegas(DIM, BASE, 1.0, L_TRAIN)
    err = max(abs(a - b) for a, b in zip(w1, omegas_train))
    print(f"YaRN scale=1 vs RoPE max |dw|={err:.3e}")

    methods_warp = [
        ("linear", None),
        ("mobius", 0.5),
        ("mobius", 1.0),
        ("mobius", 2.0),
        ("mobius", 10.0),  # cheat / toy
        ("loxo", None),
        ("equant", (0.2, 1.2)),
        ("equant", (0.5, 1.2)),
        ("equant", (1.25 / 1.0, 1.0)),  # e=1.25 nonsense? keep physical e<1
    ]
    # fix the last: e must be <1 for a physical offset inside the deferent, but the
    # phase clock only needs the angular map, which is defined for e*max(alpha,beta)<1.
    # alpha=5/4, beta=3/4, so e*5/4<1 => e<0.8. Use e=0.6 as a strong warp.
    methods_warp[-1] = ("equant", (0.6, 1.2))

    for L in L_TESTS:
        scale = L / float(L_TRAIN)
        print("\n" + "=" * 72)
        print(f"L_test={L} scale={scale:.3f}")
        yarn_w, mscale, _, _, _ = yarn_omegas(DIM, BASE, scale, L_TRAIN)
        ntk_w = ntk_omegas(DIM, BASE, scale)
        # linear psi is the position index itself (unscaled RoPE and also the
        # position argument of NTK/YaRN, which put the scale into omega).
        psi_linear = list(range(L))
        rows = []
        rows.append(("RoPE-unscaled", omegas_train, 1.0, psi_linear))
        rows.append((f"NTK s={scale:.3f}", ntk_w, 1.0, psi_linear))
        rows.append((f"YaRN s={scale:.3f}", yarn_w, mscale, psi_linear))
        for kind, param in methods_warp:
            psi = make_psi(kind, L, param)
            label = f"{kind}:{param}"
            rows.append((label, omegas_train, 1.0, psi))
        # ablation: NTK frequencies + a moderate equant warp
        psi_eq = make_psi("equant", L, (0.5, 1.2))
        rows.append((f"NTK+equant(e=0.5) s={scale:.3f}", ntk_w, 1.0, psi_eq))
        psi_m = make_psi("mobius", L, 1.0)
        rows.append((f"NTK+mobius(lam=1) s={scale:.3f}", ntk_w, 1.0, psi_m))

        scored = []
        for name, omegas, ms, psi in rows:
            # endpoint check
            if abs(psi[0]) > 1e-9 or abs(psi[-1] - (L - 1)) > 1e-6:
                print(f"  ENDPOINT FAIL {name}: psi0={psi[0]} psiN={psi[-1]}")
            scored.append((name, summarize_method(name, omegas, ms, psi, L, omegas_train)))
        # winner on worst-quartile accuracy, then on distortion (lower better) as tie break
        print("  RANK by worst-quartile acc, then lower kernel distortion")
        ranked = sorted(scored, key=lambda kv: (-kv[1]["worst_q"], kv[1]["distort"]))
        for i, (name, s) in enumerate(ranked[:6]):
            print(
                f"    #{i+1} {name}: worst_q={s['worst_q']:.3f} mean={s['mean_acc']:.3f} "
                f"fav10={s['fav']:.3f} distort={s['distort']:.3f} "
                f"toy_boundary={s['boundary']:.3f} phase_ratio={s['phase_ratio']:.3f}"
            )


if __name__ == "__main__":
    main()
