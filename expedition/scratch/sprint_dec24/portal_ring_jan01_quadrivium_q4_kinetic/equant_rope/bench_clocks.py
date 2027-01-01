"""Head-to-head positional clocks. Hyperparameters are predeclared, not fit.

Clocks (lag ell measured from the query, ell=0 at the causal boundary):
  rope     theta = omega * ell
  ntk      static NTK-aware base' = base * s**(dim/(dim-2)), s = L/L0
  yarn     HF YaRN ramp, beta_fast=32, beta_slow=1, factor=s.
           Attention mscale is recorded and NOT applied: a global scale
           does not change argmax of a single-query scoreboard.
  loxo     hyperbolic-spiral / log clock, endpoint-matched at L0:
           g(ell) = L0 * log1p(ell/s0) / log1p(L0/s0), s0 = L0/4
  mobius   projective dilation, the exact v(E) chart applied to lag:
           g = L0 * atan(lambda*ell/L0) / atan(lambda),
           lambda = sqrt((1+e)/(1-e))
  equant   geometric vicarious equant on anomaly 2 atan(ell/L0),
           alpha=5/4, beta=3/4, normalized so g(L0)=L0
  eq_bisect same chart, alpha=beta=1 (Ptolemy)
  eq_adapt per-frequency: channels with >= 1 turn over L0 use the
           mobius g; slower channels stay linear. e fixed, not tuned.

All compressive g are calibrated at L0 (they do not see the test length).
NTK and YaRN do see s = L/L0, which is the standard inference setting.
A second column retargets mobius/equant/loxo at the test length so the
privilege matches YaRN; both columns are reported.

Metrics
  content_visibility  one matched needle, random distractors.
                      Score = sum_j a_j cos(delta_j). Rewards any clock
                      that refuses to wrap. Not a position-identity metric.
  collision           fraction of lag pairs with |ell1-ell2|>=16 whose
                      |mean_j cos omega_j (g1-g2)| exceeds 0.75.
  local_sep          1 - mean_j cos(omega_j g(1)), adjacent-token separation
                      at the causal boundary.
  extrap_drift       max over ell in {1,2,4,8,16,32} of |kappa_L - kappa_L0|.
  burst_margin       noisy nearest-neighbor margin on a caustic timestamp
                      stream: tight recent burst, sparse tail.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

L0 = 512
BASE = 10000.0
DIM = 128
N_FREQ = DIM // 2
LENGTHS = (512, 2048, 8192)
DEPTHS = (0.02, 0.10, 0.25, 0.50, 0.90)
E_EQ = 0.55  # predeclared; Earth offset alpha*e = 0.6875 < 1
S0_LOXO = L0 / 4.0
COLLISION_GAP = 16
COLLISION_SIM = 0.75
N_REP = 48
SEED = 9155
BURST_NOISE = 0.05


def rope_omega(base: float = BASE) -> np.ndarray:
    j = np.arange(N_FREQ, dtype=np.float64)
    return base ** (-(2.0 * j) / DIM)


def ntk_omega(scale: float) -> np.ndarray:
    base = BASE * scale ** (DIM / (DIM - 2.0))
    return rope_omega(base)


def yarn_omega(scale: float, orig: int = L0) -> tuple[np.ndarray, float]:
    if scale <= 1.0:
        return rope_omega(), 1.0
    pos = BASE ** (np.arange(0, DIM, 2, dtype=np.float64) / DIM)
    inv_ex = 1.0 / pos
    inv_in = 1.0 / (scale * pos)

    def find_dim(nrot: float) -> float:
        return (DIM * math.log(orig / (nrot * 2.0 * math.pi))) / (2.0 * math.log(BASE))

    low = max(math.floor(find_dim(32.0)), 0)
    high = min(math.ceil(find_dim(1.0)), DIM - 1)
    if low == high:
        high += 0.001
    ramp = np.clip((np.arange(N_FREQ, dtype=np.float64) - low) / (high - low), 0.0, 1.0)
    ext = 1.0 - ramp
    inv = inv_in * (1.0 - ext) + inv_ex * ext
    mscale = 0.1 * math.log(scale) + 1.0
    return inv, mscale


def equant_theta(M: np.ndarray, ecc: float, alpha: float, beta: float) -> np.ndarray:
    p = alpha * ecc
    q = beta * ecc
    c = np.cos(M)
    s = np.sin(M)
    t = q * c + np.sqrt(np.maximum(1.0 - (q * s) ** 2, 0.0))
    th = np.atan2(t * s, -q + t * c - p)
    return np.mod(th, 2.0 * np.pi)


def g_loxo(ell: np.ndarray, calib: float) -> np.ndarray:
    s0 = calib / 4.0
    return calib * np.log1p(ell / s0) / math.log1p(calib / s0)


def g_mobius(ell: np.ndarray, calib: float, ecc: float) -> np.ndarray:
    lam = math.sqrt((1.0 + ecc) / (1.0 - ecc))
    return calib * np.atan(lam * ell / calib) / math.atan(lam)


def g_equant(ell: np.ndarray, calib: float, ecc: float, alpha: float, beta: float) -> np.ndarray:
    # Anomaly runs from 0 at the query to pi/2 at ell=calib, toward pi at infinity.
    M = 2.0 * np.atan(ell / calib)
    th = equant_theta(M, ecc, alpha, beta)
    th_ref = float(equant_theta(np.array([0.5 * math.pi]), ecc, alpha, beta)[0])
    return calib * th / th_ref


def fast_mask(omega: np.ndarray) -> np.ndarray:
    turns = L0 * omega / (2.0 * math.pi)
    return turns >= 1.0


def phase_matrix(kind: str, lags: np.ndarray, omega: np.ndarray, calib: float) -> np.ndarray:
    """Return phase[lag, freq]."""
    if kind == "rope":
        g = lags
    elif kind == "loxo":
        g = g_loxo(lags, calib)
    elif kind == "mobius":
        g = g_mobius(lags, calib, E_EQ)
    elif kind == "equant":
        g = g_equant(lags, calib, E_EQ, 1.25, 0.75)
    elif kind == "eq_bisect":
        g = g_equant(lags, calib, E_EQ, 1.0, 1.0)
    elif kind == "eq_adapt":
        g_fast = g_mobius(lags, calib, E_EQ)
        mask = fast_mask(omega)
        # phase = omega * g_fast on fast channels, omega * lag on slow ones
        return np.where(mask[None, :], g_fast[:, None] * omega[None, :], lags[:, None] * omega[None, :])
    else:
        raise KeyError(kind)
    return g[:, None] * omega[None, :]


CLOCKS_FIXED = ("rope", "loxo", "mobius", "equant", "eq_bisect", "eq_adapt")
CLOCKS_RETARGET = ("loxo", "mobius", "equant", "eq_bisect")


def kernel(phase_of_lag1: np.ndarray) -> np.ndarray:
    """mean_j cos(phase(ell)) for phase shaped (n_lag, freq) relative to ell=0."""
    return np.mean(np.cos(phase_of_lag1), axis=1)


def content_visibility(omega: np.ndarray, kind: str, L: int, calib: float, a: np.ndarray, thresh: np.ndarray) -> dict:
    """Paired across clocks: same channel energies `a` and same distractor maxima."""
    lags = []
    cos_rows = []
    for depth in DEPTHS:
        lag = max(1, min(L, int(round(depth * L))))
        lags.append(lag)
        ph = phase_matrix(kind, np.array([float(lag)]), omega, calib)[0]
        cos_rows.append(np.cos(ph))
    cos = np.stack(cos_rows, axis=1)  # (freq, depth)
    scores = a @ cos  # (rep, depth)
    hits = scores > thresh[:, None]
    return {
        "depths": list(DEPTHS),
        "lags": lags,
        "hit_rate": hits.mean(axis=0).tolist(),
        "mean_cos": cos.mean(axis=0).tolist(),
        "mean_score": scores.mean(axis=0).tolist(),
    }


def collision_and_local(omega: np.ndarray, kind: str, L: int, calib: float) -> dict:
    grid = np.unique(np.concatenate([
        np.arange(0, 33, dtype=np.float64),
        np.round(np.geomspace(1, L, 96)).astype(np.float64),
    ]))
    grid = grid[(grid >= 0) & (grid <= L)]
    ph = phase_matrix(kind, grid, omega, calib)  # (n, freq)
    # similarity of content-matched keys at these lags, as seen from the query:
    # mean cos( phase(l1) - phase(l2) )
    dph = ph[:, None, :] - ph[None, :, :]
    sim = np.mean(np.cos(dph), axis=-1)
    sep = np.abs(grid[:, None] - grid[None, :])
    mask = sep >= COLLISION_GAP
    vals = np.abs(sim[mask])
    local = float(1.0 - np.mean(np.cos(phase_matrix(kind, np.array([1.0]), omega, calib)[0])))
    return {
        "collision_rate": float(np.mean(vals > COLLISION_SIM)) if vals.size else 0.0,
        "max_far_sim": float(vals.max()) if vals.size else 0.0,
        "median_far_sim": float(np.median(vals)) if vals.size else 0.0,
        "local_sep": local,
        "n_pairs": int(vals.size),
    }


def extrap_drift(omega_L: np.ndarray, omega_ref: np.ndarray, kind: str, calib_L: float, calib_ref: float) -> dict:
    lags = np.array([1, 2, 4, 8, 16, 32], dtype=np.float64)
    kL = kernel(phase_matrix(kind, lags, omega_L, calib_L))
    k0 = kernel(phase_matrix(kind, lags, omega_ref, calib_ref))
    drift = np.abs(kL - k0)
    return {"lags": lags.tolist(), "drift": drift.tolist(), "max_drift": float(drift.max())}


def burst_stream() -> np.ndarray:
    """Caustic timestamps. Unit = 1 radian of the fastest RoPE channel.

    Recent burst: 32 events at spacing 0.04 (well below the RoPE neighbor
    step of 1). Then a gap, then older events at spacing 6.
    """
    recent = np.arange(32, dtype=np.float64) * 0.04
    # place the burst at the end
    older = np.arange(160, dtype=np.float64) * 6.0
    # shift so the last recent event is the query time, older events precede it
    # older ends, gap of 40, then recent
    gap = 40.0
    t_older = older
    t_recent = older[-1] + gap + recent
    return np.concatenate([t_older, t_recent])


def _nn_stats(sim: np.ndarray, recent: np.ndarray, older: np.ndarray) -> dict:
    n = sim.shape[0]
    true_sim = np.diag(sim).copy()
    masked = sim.copy()
    np.fill_diagonal(masked, -np.inf)
    best_other = masked.max(axis=1)
    nn = np.argmax(sim, axis=1)
    margin = true_sim - best_other
    idx = np.arange(n)

    def pack(mask: np.ndarray) -> dict:
        return {
            "top1": float(np.mean(nn[mask] == idx[mask])),
            "mean_margin": float(np.mean(margin[mask])),
        }

    return {"recent_burst": pack(recent), "older": pack(older)}


def burst_margins(times: np.ndarray, omega: np.ndarray, kind: str, calib: float, rng: np.random.Generator) -> dict:
    """Identity of each event from its rotary feature.

    Lag is time-to-query, query = last event (end of the recent burst).
    Noiseless margin is deterministic. Noisy top-1 uses phase noise of
    BURST_NOISE radians per channel, same draw for every clock.
    """
    t_q = float(times[-1])
    lags = t_q - times
    ph = phase_matrix(kind, lags, omega, calib)
    clean = np.exp(1j * ph)
    n, j = clean.shape
    recent = np.arange(n) >= (n - 32)
    older = np.arange(n) < 160
    sim0 = np.real(clean @ clean.conj().T) / j
    noise = rng.normal(0.0, BURST_NOISE, size=(n, j))
    query = np.exp(1j * (ph + noise))
    sim = np.real(query @ clean.conj().T) / j
    return {"noiseless": _nn_stats(sim0, recent, older), "noisy": _nn_stats(sim, recent, older)}


def distractor_thresholds(L: int, rng: np.random.Generator) -> np.ndarray:
    d = DIM
    g = rng.standard_normal((N_REP, L, d))
    g /= np.linalg.norm(g, axis=-1, keepdims=True)
    q = rng.standard_normal((N_REP, d))
    q /= np.linalg.norm(q, axis=-1, keepdims=True)
    dots = np.einsum("rld,rd->rl", g, q, optimize=True)
    return dots.max(axis=1)


def harmonic_distortion() -> dict:
    """L2 of phase schedules against Kepler true anomaly on (0, pi).

    The target is v(M) - M. Linear RoPE on M has distortion equal to the
    whole equation of the center. Bisected and vicarious equants are scored
    the same way. This is the theorem metric, not a retrieval metric.
    """
    ecc = 0.09282
    M = np.linspace(1e-4, math.pi - 1e-4, 20001)
    # Kepler
    E = M.copy()
    for _ in range(40):
        E = E - (E - ecc * np.sin(E) - M) / (1.0 - ecc * np.cos(E))
    v = np.atan2(math.sqrt(1 - ecc * ecc) * np.sin(E), np.cos(E) - ecc)
    target = v  # absolute true anomaly, equals M + equation of the center
    def l2(th: np.ndarray) -> float:
        d = (th - target + np.pi) % (2 * np.pi) - np.pi
        return float(np.sqrt(np.mean(d * d)))

    def equant_on_M(alpha: float, beta: float) -> np.ndarray:
        return equant_theta(M, ecc, alpha, beta)

    # Möbius of M itself (not of E): lambda from e, phi(M)
    lam = math.sqrt((1 + ecc) / (1 - ecc))
    # Avoid the branch: M in (0, pi), tan(M/2) finite.
    phi = 2.0 * np.atan(lam * np.tan(M / 2.0))
    rows = {
        "linear_M": l2(M),
        "mobius_of_M": l2(phi),
        "equant_bisected": l2(equant_on_M(1.0, 1.0)),
        "equant_vicarious": l2(equant_on_M(1.25, 0.75)),
        "kepler_self": l2(target),
    }
    rows["vicarious_over_bisected"] = rows["equant_vicarious"] / rows["equant_bisected"]
    return rows


def main() -> None:
    rng = np.random.default_rng(SEED)
    # One channel-energy draw, reused for every clock and length (paired comparison).
    raw_a = rng.standard_normal((N_REP, N_FREQ, 2))
    a_energy = np.sum(raw_a * raw_a, axis=-1)
    a_energy /= a_energy.sum(axis=-1, keepdims=True)
    omega0 = rope_omega()
    # s=1 identities
    w_ntk_1 = ntk_omega(1.0)
    w_yarn_1, m_1 = yarn_omega(1.0)
    assert np.allclose(w_ntk_1, omega0)
    assert np.allclose(w_yarn_1, omega0)
    assert m_1 == 1.0

    harm = harmonic_distortion()
    print("harmonic L2 vs Kepler", json.dumps(harm))

    # thresholds per length, drawn once
    thresholds = {L: distractor_thresholds(L, rng) for L in LENGTHS}

    report: dict = {"harmonic_l2_vs_kepler": harm, "lengths": {}, "burst": {}, "config": {
        "L0": L0, "base": BASE, "dim": DIM, "e_eq": E_EQ, "n_rep": N_REP,
        "collision_gap": COLLISION_GAP, "collision_sim": COLLISION_SIM,
        "burst_noise": BURST_NOISE, "mscale_applied": False,
    }}

    times = burst_stream()
    for L in LENGTHS:
        scale = L / L0
        om_ntk = ntk_omega(scale)
        om_yarn, mscale = yarn_omega(scale)
        block = {"scale": scale, "yarn_mscale_unused": mscale, "clocks": {}}
        specs = [
            ("rope", omega0, "rope", L0),
            ("ntk", om_ntk, "rope", L0),  # NTK is linear in a rescaled omega; kind rope
            ("yarn", om_yarn, "rope", L0),
        ]
        for kind in CLOCKS_FIXED:
            specs.append((kind, omega0, kind, float(L0)))
        for kind in CLOCKS_RETARGET:
            specs.append((f"{kind}_at_L", omega0, kind, float(L)))
        # dedupe rope listed twice? rope is in CLOCKS_FIXED and specs. Remove duplicate later.
        seen = set()
        for name, om, kind, calib in specs:
            if name in seen:
                continue
            seen.add(name)
            vis = content_visibility(om, kind, L, calib, a_energy, thresholds[L])
            col = collision_and_local(om, kind, L, calib)
            # extrapolation drift of the short-range kernel vs the s=1 clock of the same family
            if name in ("ntk", "yarn"):
                drift = extrap_drift(om, omega0, "rope", float(L0), float(L0))
            elif name.endswith("_at_L"):
                base_kind = kind
                drift = extrap_drift(omega0, omega0, base_kind, calib, float(L0))
            else:
                drift = extrap_drift(om, omega0, kind, calib, float(L0))
            block["clocks"][name] = {
                "content": vis,
                "collision_rate": col["collision_rate"],
                "max_far_sim": col["max_far_sim"],
                "median_far_sim": col["median_far_sim"],
                "local_sep": col["local_sep"],
                "extrap_max_drift": drift["max_drift"],
            }
            print(f"L={L} {name}: hit={['%.3f'%x for x in vis['hit_rate']]} "
                  f"cos={['%.3f'%x for x in vis['mean_cos']]} "
                  f"coll={col['collision_rate']:.3f} local={col['local_sep']:.4f} "
                  f"drift={drift['max_drift']:.4f}")
        report["lengths"][str(L)] = block

    print("burst stream...")
    bspecs = [("rope", omega0, "rope", float(L0)),
              ("ntk_s4", ntk_omega(4.0), "rope", float(L0)),
              ("yarn_s4", yarn_omega(4.0)[0], "rope", float(L0))]
    for kind in ("loxo", "mobius", "equant", "eq_bisect", "eq_adapt"):
        bspecs.append((kind, omega0, kind, float(L0)))
    span = float(times[-1] - times[0])
    for kind in ("loxo", "mobius", "equant"):
        bspecs.append((f"{kind}_span", omega0, kind, span))
    # One noise field, shared. burst_margins draws from the rng, so reseed per clock.
    for name, om, kind, calib in bspecs:
        bm = burst_margins(times, om, kind, calib, np.random.default_rng(SEED + 7))
        report["burst"][name] = bm
        nb = bm["noiseless"]
        ny = bm["noisy"]
        print(f"burst {name}: clean recent {nb['recent_burst']} older {nb['older']} | "
              f"noisy recent {ny['recent_burst']} older {ny['older']}")

    out = Path(__file__).resolve().parent / "bench_results.json"
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
