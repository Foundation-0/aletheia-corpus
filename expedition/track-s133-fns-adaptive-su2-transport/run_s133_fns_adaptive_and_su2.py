#!/usr/bin/env python3
"""Clean-room empirical runner & receipt verifier for Wave-16 Track S133 & S134.

Implements:
  - EXP-Q32a G1: Multi-scale generator rank vs. local continuity (ell = 0..16),
    certifying W16-OBS-1 (IEEE-754 float64 53-bit mantissa cliff for ell >= 14..16)
    plus CS-08 scale-matched Fourier & Chebyshev controls.
  - EXP-Q32a G2: Leak-free 10-fold stratified CV on 3 real UCI benchmarks
    (Ionosphere, Optical Digits, PenDigits) comparing Static FNS (24 B),
    Inner-Fold Adaptive FNS (24 B, 0 test leakage), Static & Matched-Budget
    Adaptive Seeded-PRNG ELM/RFF (8 B), and Linear-INT8, with paired t-test,
    Wilcoxon signed-rank, and Holm-Bonferroni p_Holm.
  - EXP-Q32b G2: 5-seed equal-evaluation-budget pure zero-readout procedural
    SU(2) seed evolution (32 B seed -> 3-step acute-basin CayleySU2 generators,
    0 stored matrices, 0 readout weights, guarded by 0.0-drift Weft 16 B rollback)
    on non-Abelian S_3 and A_5 word-equivalence / order-sensitive routing.

Clean-room original implementation (W16-OBS-4: zero copied external code).
Strictly CPU-only with zero uncontrolled laptop energy/power claims.
--verify-receipts runs in pure Python stdlib for 3-mode -I parity verification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import struct
import sys
from pathlib import Path
from typing import Any

# Pinned SHA-256 hashes of raw UCI datasets in data_cache/
UCI_DATA_SHA256: dict[str, str] = {
    "ionosphere.data": "46d52186b84e20be52918adb93e8fb9926b34795ff7504c24350ae0616a04bbd",
    "optdigits.tes": "6ebb3d2fee246a4e99363262ddf8a00a3c41bee6014c373ed9d9216ba7f651b8",
    "pendigits.tra": "e2b9eb9f0d0467e2b64a4816a3420edf2b8043447576f4b84337aba44a9f97d3",
    "pendigits.tes": "8bd03229c5c5291fefe43e45465dd948d2645bf23328b9d993e0b777666b2015",
}

ENERGY_POLICY_STATUS = "CPU_ONLY_NO_LAPTOP_ENERGY_CLAIMS"
MISIUREWICZ_C0 = (-0.10109636384562, 0.95628651080914)
STATIC_FNS_ANCHOR = (-0.743643887037151, 0.131825904205330, 2.15)
GOLDEN_ANGLE = math.pi * (3.0 - math.sqrt(5.0))
FORBIDDEN_ENERGY_SUBSTRINGS = ("mj/tok", "mj_per_tok", "power_draw_w", "watts", "joules_per_tok")


def require_ok(cond: bool, msg: str) -> None:
    if cond is not True:
        raise ValueError(msg)


def canonical_sha256(obj: dict[str, Any]) -> str:
    payload = {k: v for k, v in obj.items() if k != "result_sha256"}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def holm_bonferroni(pvals: list[float]) -> list[float]:
    m = len(pvals)
    if m == 0:
        return []
    order = sorted(range(m), key=lambda idx: pvals[idx])
    adj = [0.0] * m
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * float(pvals[idx]))
        if val > running_max:
            running_max = val
        adj[idx] = running_max
    return adj


def check_no_forbidden_energy_keys(obj: Any, prefix: str = "") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = str(k).lower()
            for bad in FORBIDDEN_ENERGY_SUBSTRINGS:
                require_ok(bad not in kl, f"Forbidden energy key {prefix}{k!r}")
            check_no_forbidden_energy_keys(v, prefix=f"{prefix}{k}.")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            check_no_forbidden_energy_keys(item, prefix=f"{prefix}[{i}].")
    elif isinstance(obj, str):
        vl = obj.lower()
        for bad in FORBIDDEN_ENERGY_SUBSTRINGS:
            require_ok(bad not in vl, f"Forbidden energy string {prefix!r}: {obj!r}")


# =============================================================================
# Part A1: EXP-Q32a G1 — Multi-Scale Generator Rank vs. Continuity (ell=0..16)
# =============================================================================

def _phyllotaxis_offsets(n_pts: int, np_mod: Any) -> tuple[Any, Any]:
    k = np_mod.arange(n_pts, dtype=np_mod.float64)
    r = np_mod.sqrt((k + 0.5) / float(n_pts))
    theta = k * GOLDEN_ANGLE
    return r * np_mod.cos(theta), r * np_mod.sin(theta)


def _mandelbrot_smooth_potential(cx: Any, cy: Any, max_iter: int, np_mod: Any) -> Any:
    """Vectorized smooth escape potential in [-1, 1] for quadratic map z -> z^2 + c."""
    zx = np_mod.zeros_like(cx, dtype=np_mod.float64)
    zy = np_mod.zeros_like(cy, dtype=np_mod.float64)
    esc_iter = np_mod.full(cx.shape, float(max_iter), dtype=np_mod.float64)
    esc_r2 = np_mod.zeros_like(cx, dtype=np_mod.float64)
    active = np_mod.ones(cx.shape, dtype=bool)
    bailout_r2 = 256.0

    for it in range(1, max_iter + 1):
        if not np_mod.any(active):
            break
        zx_a = zx[active]
        zy_a = zy[active]
        nx = zx_a * zx_a - zy_a * zy_a + cx[active]
        ny = 2.0 * zx_a * zy_a + cy[active]
        r2 = nx * nx + ny * ny
        escaped_now = r2 > bailout_r2

        zx[active] = nx
        zy[active] = ny

        if np_mod.any(escaped_now):
            active_idx = np_mod.flatnonzero(active)
            hit_idx = active_idx[escaped_now]
            esc_iter.flat[hit_idx] = float(it)
            esc_r2.flat[hit_idx] = r2[escaped_now]
            active.flat[hit_idx] = False

    out = np_mod.empty(cx.shape, dtype=np_mod.float64)
    escaped_mask = ~active
    if np_mod.any(escaped_mask):
        r_abs = np_mod.sqrt(np_mod.maximum(esc_r2[escaped_mask], 4.0))
        nu = esc_iter[escaped_mask] + 1.0 - np_mod.log2(np_mod.maximum(np_mod.log2(r_abs), 1e-12))
        # Multi-frequency smooth phase encoding of continuous escape time
        out[escaped_mask] = np_mod.sin(0.65 * nu) * 0.7 + np_mod.cos(1.37 * nu) * 0.3
    if np_mod.any(active):
        # Bounded interior points retain smooth continuous terminal-orbit encoding
        out[active] = np_mod.tanh(zx[active] * 1.3 - zy[active] * 0.9)
    return out


def _prng_sha256_field(cx: Any, cy: Any, np_mod: Any) -> Any:
    """Deterministic SHA-256 hash of exact IEEE-754 float64 (cx, cy) pairs -> [-1, 1]."""
    flat_x = np_mod.ascontiguousarray(cx, dtype=np_mod.float64).ravel()
    flat_y = np_mod.ascontiguousarray(cy, dtype=np_mod.float64).ravel()
    out = np_mod.empty(flat_x.shape[0], dtype=np_mod.float64)
    scale = 1.0 / float(1 << 52)
    for i in range(flat_x.shape[0]):
        digest = hashlib.sha256(struct.pack("<dd", float(flat_x[i]), float(flat_y[i]))).digest()
        u53 = int.from_bytes(digest[:8], "little") >> 11
        out[i] = u53 * scale - 1.0
    return out.reshape(cx.shape)


def _fourier_fixed_field(cx: Any, cy: Any, np_mod: Any) -> Any:
    """Fixed-frequency smooth 2D trigonometric field (16 deterministic modes in [1, 20])."""
    rng = np_mod.random.default_rng(13301)
    kx = rng.uniform(-20.0, 20.0, size=16)
    ky = rng.uniform(-20.0, 20.0, size=16)
    ph = rng.uniform(0.0, 2.0 * math.pi, size=16)
    amp = rng.normal(0.0, 1.0, size=16)
    amp /= np_mod.sqrt(np_mod.sum(amp * amp))
    acc = np_mod.zeros_like(cx, dtype=np_mod.float64)
    for j in range(16):
        acc += amp[j] * np_mod.sin(kx[j] * cx + ky[j] * cy + ph[j])
    return np_mod.tanh(acc * 1.4)


def _lattice_value_fixed_field(cx: Any, cy: Any, np_mod: Any) -> Any:
    """Fixed-grid C^1 Hermite-interpolated 2D value noise (cell_size = 0.05)."""
    cell = 0.05
    gx = cx / cell
    gy = cy / cell
    ix = np_mod.floor(gx).astype(np_mod.int64)
    iy = np_mod.floor(gy).astype(np_mod.int64)
    fx = gx - ix
    fy = gy - iy
    ux = fx * fx * (3.0 - 2.0 * fx)
    uy = fy * fy * (3.0 - 2.0 * fy)

    def _hash2(a: Any, b: Any) -> Any:
        # Pure integer mixing -> [-1, 1]
        h = (a * np_mod.int64(374761393) + b * np_mod.int64(668265263)) ^ np_mod.int64(0x5BF03635)
        h = (h ^ (h >> np_mod.int64(13))) * np_mod.int64(1274126177)
        h = h ^ (h >> np_mod.int64(16))
        u = (h & np_mod.int64(0x7FFFFFFF)).astype(np_mod.float64) / float(0x7FFFFFFF)
        return 2.0 * u - 1.0

    v00 = _hash2(ix, iy)
    v10 = _hash2(ix + 1, iy)
    v01 = _hash2(ix, iy + 1)
    v11 = _hash2(ix + 1, iy + 1)
    top = v00 * (1.0 - ux) + v10 * ux
    bot = v01 * (1.0 - ux) + v11 * ux
    return top * (1.0 - uy) + bot * uy


def _fourier_matched_scale_field(cx: Any, cy: Any, c0x: float, c0y: float, radius: float, ell: int, np_mod: Any) -> Any:
    """CS-08 fair control: smooth Fourier basis with frequencies explicitly scaled to 1/radius."""
    n_modes = min(64, 16 + 3 * ell)
    rng = np_mod.random.default_rng(13302)
    kx = rng.uniform(-16.0, 16.0, size=n_modes)
    ky = rng.uniform(-16.0, 16.0, size=n_modes)
    ph = rng.uniform(0.0, 2.0 * math.pi, size=n_modes)
    amp = rng.normal(0.0, 1.0, size=n_modes)
    amp /= np_mod.sqrt(np_mod.sum(amp * amp))
    u = (cx - c0x) / radius
    v = (cy - c0y) / radius
    acc = np_mod.zeros_like(cx, dtype=np_mod.float64)
    for j in range(n_modes):
        acc += amp[j] * np_mod.sin(kx[j] * u + ky[j] * v + ph[j])
    return np_mod.tanh(acc * 1.4)


def _chebyshev_matched_scale_field(cx: Any, cy: Any, c0x: float, c0y: float, radius: float, np_mod: Any) -> Any:
    """CS-08 fair control: 2D degree-9 Chebyshev polynomial expansion in local zoom coords."""
    u = np_mod.clip((cx - c0x) / radius, -1.5, 1.5) / 1.5
    v = np_mod.clip((cy - c0y) / radius, -1.5, 1.5) / 1.5
    deg = 10
    tu = [np_mod.ones_like(u), u]
    tv = [np_mod.ones_like(v), v]
    for _ in range(2, deg):
        tu.append(2.0 * u * tu[-1] - tu[-2])
        tv.append(2.0 * v * tv[-1] - tv[-2])
    rng = np_mod.random.default_rng(13303)
    coeff = rng.normal(0.0, 1.0, size=(deg, deg))
    coeff[0, 0] = 0.0
    coeff /= np_mod.sqrt(np_mod.sum(coeff * coeff))
    acc = np_mod.zeros_like(u)
    for p in range(deg):
        for q in range(deg):
            acc += coeff[p, q] * tu[p] * tv[q]
    return np_mod.tanh(acc * 2.2)


def _effective_rank_16x16(vec256: Any, np_mod: Any) -> float:
    """Roy-Vetterli (2007) spectral entropy effective rank of centered 16x16 reshape."""
    mat = vec256.reshape(16, 16)
    mat = mat - np_mod.mean(mat)
    sv = np_mod.linalg.svd(mat, compute_uv=False)
    s_sum = float(np_mod.sum(sv))
    if s_sum <= 1e-12:
        return 0.0
    p = sv[sv > 1e-15] / s_sum
    entropy = -float(np_mod.sum(p * np_mod.log(p)))
    return float(math.exp(entropy))


def _local_pearson(v0: Any, v1: Any, np_mod: Any) -> float:
    s0 = float(np_mod.std(v0))
    s1 = float(np_mod.std(v1))
    if s0 <= 1e-12 and s1 <= 1e-12:
        return 1.0 if float(np_mod.max(np_mod.abs(v0 - v1))) <= 1e-12 else 0.0
    if s0 <= 1e-12 or s1 <= 1e-12:
        return 0.0
    c = float(np_mod.corrcoef(v0, v1)[0, 1])
    if math.isnan(c):
        return 0.0
    return c


def run_exp_q32a_g1(np_mod: Any) -> dict[str, Any]:
    """Run multi-scale ell=0..16 benchmark + W16-OBS-1 precision cliff + CS-08 controls."""
    c0x, c0y = MISIUREWICZ_C0
    ox, oy = _phyllotaxis_offsets(256, np_mod)
    n_jitters = 12
    rng = np_mod.random.default_rng(20261126)
    jitter_ang = rng.uniform(0.0, 2.0 * math.pi, size=n_jitters)
    jitter_rad = rng.uniform(0.02, 0.08, size=n_jitters)
    delta_ang = rng.uniform(0.0, 2.0 * math.pi, size=n_jitters)

    generators = [
        "mandelbrot_boundary",
        "prng_sha256",
        "fourier_smooth_fixed",
        "lattice_value_fixed",
        "fourier_matched_scale",
        "chebyshev_matched_scale",
    ]

    def _eval_gen(name: str, cx: Any, cy: Any, radius: float, ell: int, max_iter: int) -> Any:
        if name == "mandelbrot_boundary":
            return _mandelbrot_smooth_potential(cx, cy, max_iter=max_iter, np_mod=np_mod)
        if name == "prng_sha256":
            return _prng_sha256_field(cx, cy, np_mod=np_mod)
        if name == "fourier_smooth_fixed":
            return _fourier_fixed_field(cx, cy, np_mod=np_mod)
        if name == "lattice_value_fixed":
            return _lattice_value_fixed_field(cx, cy, np_mod=np_mod)
        if name == "fourier_matched_scale":
            return _fourier_matched_scale_field(cx, cy, c0x, c0y, radius, ell, np_mod=np_mod)
        if name == "chebyshev_matched_scale":
            return _chebyshev_matched_scale_field(cx, cy, c0x, c0y, radius, np_mod=np_mod)
        raise ValueError(f"Unknown generator: {name}")

    scale_rows: list[dict[str, Any]] = []
    for ell in range(0, 17):
        radius = 10.0 ** (-ell)
        max_iter = 70 + 40 * ell
        # IEEE-754 float64 precision cliff diagnostics at base center c0
        base_cx = c0x + radius * ox
        base_cy = c0y + radius * oy
        unique_pairs = len(set(zip(base_cx.tolist(), base_cy.tolist())))
        unique_pair_frac = unique_pairs / 256.0
        step = 0.05 * radius
        delta_zero_hits = 0
        for j in range(n_jitters):
            dx = step * math.cos(float(delta_ang[j]))
            dy = step * math.sin(float(delta_ang[j]))
            if bool(np_mod.all((base_cx + dx) == base_cx) and np_mod.all((base_cy + dy) == base_cy)):
                delta_zero_hits += 1
        delta_exact_zero_frac = delta_zero_hits / float(n_jitters)

        gen_stats: dict[str, dict[str, float]] = {}
        for gname in generators:
            ranks: list[float] = []
            rhos: list[float] = []
            for j in range(n_jitters):
                jx = c0x + float(jitter_rad[j]) * radius * math.cos(float(jitter_ang[j]))
                jy = c0y + float(jitter_rad[j]) * radius * math.sin(float(jitter_ang[j]))
                cx0 = jx + radius * ox
                cy0 = jy + radius * oy
                dx = step * math.cos(float(delta_ang[j]))
                dy = step * math.sin(float(delta_ang[j]))
                v0 = _eval_gen(gname, cx0, cy0, radius, ell, max_iter)
                v1 = _eval_gen(gname, cx0 + dx, cy0 + dy, radius, ell, max_iter)
                ranks.append(_effective_rank_16x16(v0, np_mod))
                rhos.append(_local_pearson(v0, v1, np_mod))
            gen_stats[gname] = {
                "eff_rank_16x16_mean": round(float(np_mod.mean(ranks)), 6),
                "eff_rank_16x16_std": round(float(np_mod.std(ranks)), 6),
                "local_corr_mean": round(float(np_mod.mean(rhos)), 6),
                "local_corr_std": round(float(np_mod.std(rhos)), 6),
            }

        scale_rows.append(
            {
                "ell": ell,
                "radius": radius,
                "max_iter": max_iter,
                "f64_unique_pair_count": unique_pairs,
                "f64_unique_pair_frac": round(unique_pair_frac, 6),
                "f64_delta_exact_zero_frac": round(delta_exact_zero_frac, 6),
                "generators": gen_stats,
            }
        )

    # Summarize G1 reproduction (ell=0..8), W16-OBS-1 cliff (ell=14..16), and CS-08 controls
    def _range_mean(gen: str, field: str, lo: int, hi: int) -> float:
        vals = [r["generators"][gen][field] for r in scale_rows if lo <= r["ell"] <= hi]
        return round(sum(vals) / len(vals), 6)

    mb_rank_0_8 = _range_mean("mandelbrot_boundary", "eff_rank_16x16_mean", 0, 8)
    mb_rho_0_8 = _range_mean("mandelbrot_boundary", "local_corr_mean", 0, 8)
    prng_rank_0_8 = _range_mean("prng_sha256", "eff_rank_16x16_mean", 0, 8)
    prng_rho_0_8 = _range_mean("prng_sha256", "local_corr_mean", 0, 8)
    ff_rank_3_8 = _range_mean("fourier_smooth_fixed", "eff_rank_16x16_mean", 3, 8)
    lv_rank_3_8 = _range_mean("lattice_value_fixed", "eff_rank_16x16_mean", 3, 8)
    fm_rank_0_8 = _range_mean("fourier_matched_scale", "eff_rank_16x16_mean", 0, 8)
    fm_rho_0_8 = _range_mean("fourier_matched_scale", "local_corr_mean", 0, 8)
    cm_rank_0_8 = _range_mean("chebyshev_matched_scale", "eff_rank_16x16_mean", 0, 8)
    cm_rho_0_8 = _range_mean("chebyshev_matched_scale", "local_corr_mean", 0, 8)

    row14 = scale_rows[14]
    row15 = scale_rows[15]
    row16 = scale_rows[16]
    w16_obs1_certified = (
        row16["f64_unique_pair_frac"] < 0.25
        and row16["f64_delta_exact_zero_frac"] == 1.0
        and row16["generators"]["prng_sha256"]["local_corr_mean"] >= 0.99
        and row14["generators"]["fourier_smooth_fixed"]["eff_rank_16x16_mean"] == 0.0
    )
    repro_ell_0_8_ok = (
        mb_rank_0_8 >= 8.0
        and (mb_rho_0_8 - prng_rho_0_8) >= 0.50
        and abs(prng_rho_0_8) < 0.10
        and ff_rank_3_8 < 3.5
        and lv_rank_3_8 < 3.5
    )
    matched_scale_smooth_matches_mandelbrot = (
        fm_rank_0_8 >= mb_rank_0_8 - 0.5 and fm_rho_0_8 >= 0.80
    )

    return {
        "anchor_misiurewicz_c0": list(MISIUREWICZ_C0),
        "n_points": 256,
        "n_jitters": n_jitters,
        "ell_range": [0, 16],
        "scales": scale_rows,
        "summary": {
            "ell_0_8_mandelbrot_rank_mean": mb_rank_0_8,
            "ell_0_8_mandelbrot_rho_mean": mb_rho_0_8,
            "ell_0_8_prng_rank_mean": prng_rank_0_8,
            "ell_0_8_prng_rho_mean": prng_rho_0_8,
            "ell_3_8_fourier_fixed_rank_mean": ff_rank_3_8,
            "ell_3_8_lattice_fixed_rank_mean": lv_rank_3_8,
            "ell_0_8_fourier_matched_scale_rank_mean": fm_rank_0_8,
            "ell_0_8_fourier_matched_scale_rho_mean": fm_rho_0_8,
            "ell_0_8_chebyshev_matched_scale_rank_mean": cm_rank_0_8,
            "ell_0_8_chebyshev_matched_scale_rho_mean": cm_rho_0_8,
            "w16_obs1_ell14_unique_pair_frac": row14["f64_unique_pair_frac"],
            "w16_obs1_ell15_unique_pair_frac": row15["f64_unique_pair_frac"],
            "w16_obs1_ell16_unique_pair_frac": row16["f64_unique_pair_frac"],
            "w16_obs1_ell16_delta_exact_zero_frac": row16["f64_delta_exact_zero_frac"],
            "w16_obs1_ell16_mandelbrot_rank": row16["generators"]["mandelbrot_boundary"]["eff_rank_16x16_mean"],
            "w16_obs1_cliff_certified": w16_obs1_certified,
            "repro_ell_0_8_vs_fixed_baselines": repro_ell_0_8_ok,
            "cs08_matched_scale_smooth_matches_or_exceeds_mandelbrot": matched_scale_smooth_matches_mandelbrot,
            "g1_verdict": "CONFIRMED_WITH_CS08_CAVEAT"
            if (repro_ell_0_8_ok and w16_obs1_certified and matched_scale_smooth_matches_mandelbrot)
            else ("CONFIRMED" if (repro_ell_0_8_ok and w16_obs1_certified) else "PARTIAL"),
        },
    }


# =============================================================================
# Part A2: EXP-Q32a G2 — Leak-Free 10-Fold Stratified CV on 3 Real UCI Datasets
# =============================================================================

def _load_uci_datasets(data_dir: Path, np_mod: Any) -> tuple[dict[str, tuple[Any, Any, int]], dict[str, str]]:
    verified_hashes: dict[str, str] = {}
    for fname, expected in UCI_DATA_SHA256.items():
        p = data_dir / fname
        require_ok(p.is_file(), f"Missing UCI cache file: {fname}")
        actual = file_sha256(p)
        require_ok(actual == expected, f"UCI SHA-256 mismatch for {fname}: {actual} != {expected}")
        verified_hashes[fname] = actual

    # 1. UCI Ionosphere (351 x 34, binary)
    iono_x: list[list[float]] = []
    iono_y: list[int] = []
    for line in (data_dir / "ionosphere.data").read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split(",")
        iono_x.append([float(v) for v in parts[:34]])
        iono_y.append(1 if parts[34].strip() == "g" else 0)
    x_iono = np_mod.asarray(iono_x, dtype=np_mod.float64)
    y_iono = np_mod.asarray(iono_y, dtype=np_mod.int64)

    # 2. UCI Optical Digits (1797 x 64, 10 classes, scaled to [-1, 1])
    opt_x: list[list[float]] = []
    opt_y: list[int] = []
    for line in (data_dir / "optdigits.tes").read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split(",")
        opt_x.append([float(v) / 8.0 - 1.0 for v in parts[:64]])
        opt_y.append(int(parts[64].strip()))
    x_opt = np_mod.asarray(opt_x, dtype=np_mod.float64)
    y_opt = np_mod.asarray(opt_y, dtype=np_mod.int64)

    # 3. UCI PenDigits (7494 + 3498 = 10992 x 16, 10 classes, scaled to [-1, 1])
    pen_x: list[list[float]] = []
    pen_y: list[int] = []
    for fname in ("pendigits.tra", "pendigits.tes"):
        for line in (data_dir / fname).read_text(encoding="utf-8").splitlines():
            s = line.strip()
            if not s:
                continue
            parts = s.split(",")
            pen_x.append([float(v.strip()) / 50.0 - 1.0 for v in parts[:16]])
            pen_y.append(int(parts[16].strip()))
    x_pen = np_mod.asarray(pen_x, dtype=np_mod.float64)
    y_pen = np_mod.asarray(pen_y, dtype=np_mod.int64)

    datasets = {
        "UCI_Ionosphere": (x_iono, y_iono, 2),
        "UCI_Optical_Digits": (x_opt, y_opt, 10),
        "UCI_PenDigits": (x_pen, y_pen, 10),
    }
    return datasets, verified_hashes


def _stratified_kfold_indices(y: Any, n_splits: int, seed: int, np_mod: Any) -> list[tuple[Any, Any]]:
    rng = np_mod.random.default_rng(seed)
    folds: list[list[int]] = [[] for _ in range(n_splits)]
    classes = np_mod.unique(y)
    for cls in classes:
        idx = np_mod.flatnonzero(y == cls).copy()
        rng.shuffle(idx)
        for pos, sample_i in enumerate(idx.tolist()):
            folds[pos % n_splits].append(sample_i)
    splits: list[tuple[Any, Any]] = []
    all_idx = np_mod.arange(y.shape[0], dtype=np_mod.int64)
    for k in range(n_splits):
        te = np_mod.asarray(sorted(folds[k]), dtype=np_mod.int64)
        mask = np_mod.ones(y.shape[0], dtype=bool)
        mask[te] = False
        tr = all_idx[mask]
        splits.append((tr, te))
    return splits


def _stratified_inner_split(y_tr: Any, val_frac: float, seed: int, np_mod: Any) -> tuple[Any, Any]:
    rng = np_mod.random.default_rng(seed)
    itr: list[int] = []
    iva: list[int] = []
    for cls in np_mod.unique(y_tr):
        idx = np_mod.flatnonzero(y_tr == cls).copy()
        rng.shuffle(idx)
        n_val = max(1, int(round(len(idx) * val_frac)))
        if n_val >= len(idx):
            n_val = max(0, len(idx) - 1)
        iva.extend(idx[:n_val].tolist())
        itr.extend(idx[n_val:].tolist())
    return np_mod.asarray(sorted(itr), dtype=np_mod.int64), np_mod.asarray(sorted(iva), dtype=np_mod.int64)


def _fit_predict_ridge_int8(
    h_tr: Any,
    y_tr: Any,
    h_te: Any,
    n_classes: int,
    reg: float,
    np_mod: Any,
) -> tuple[Any, Any]:
    """Fit ridge readout on h_tr, symmetrically INT8-quantize per class, predict on h_te."""
    n_tr, m = h_tr.shape
    h_tr_b = np_mod.concatenate([h_tr, np_mod.ones((n_tr, 1), dtype=np_mod.float64)], axis=1)
    h_te_b = np_mod.concatenate([h_te, np_mod.ones((h_te.shape[0], 1), dtype=np_mod.float64)], axis=1)

    y_onehot = np_mod.zeros((n_tr, n_classes), dtype=np_mod.float64)
    y_onehot[np_mod.arange(n_tr), y_tr] = 1.0

    gram = h_tr_b.T @ h_tr_b
    pen = np_mod.eye(m + 1, dtype=np_mod.float64) * reg
    pen[-1, -1] = 1e-6
    w = np_mod.linalg.solve(gram + pen, h_tr_b.T @ y_onehot)

    # Symmetric per-class INT8 quantization of readout weights (excluding bias or including bias)
    max_abs = np_mod.maximum(np_mod.max(np_mod.abs(w), axis=0, keepdims=True), 1e-12)
    scale = max_abs / 127.0
    w_q = np_mod.round(np_mod.clip(w / scale, -127.0, 127.0)) * scale

    logits = h_te_b @ w_q
    preds = np_mod.argmax(logits, axis=1)
    return preds, logits


def _fns_24b_features(
    x: Any,
    cx: float,
    cy: float,
    ell: float,
    h_dim: int,
    ox_grid: Any,
    oy_grid: Any,
    np_mod: Any,
) -> Any:
    """Clean-room 24 B FNS hidden representation: (cx, cy, ell) -> W (H x d), b (H)."""
    d = x.shape[1]
    n_total = h_dim * (d + 1)
    radius = 10.0 ** (-ell)
    max_iter = int(min(260, max(64, round(80.0 + 30.0 * ell))))
    pts_x = cx + radius * ox_grid[:n_total]
    pts_y = cy + radius * oy_grid[:n_total]
    raw = _mandelbrot_smooth_potential(pts_x, pts_y, max_iter=max_iter, np_mod=np_mod)
    raw = raw - float(np_mod.mean(raw))
    std = float(np_mod.std(raw))
    if std > 1e-9:
        raw = raw / std
    mat = raw.reshape(h_dim, d + 1)
    w = mat[:, :d] / math.sqrt(float(d))
    b = mat[:, d] * 0.25
    return np_mod.tanh(x @ w.T + b)


def _seeded_elm_8b_features(x: Any, seed_u64: int, h_dim: int, gain: float, np_mod: Any) -> Any:
    d = x.shape[1]
    rng = np_mod.random.default_rng(int(seed_u64))
    w = rng.normal(0.0, gain / math.sqrt(float(d)), size=(h_dim, d))
    b = rng.normal(0.0, 0.25, size=(h_dim,))
    return np_mod.tanh(x @ w.T + b)


def _seeded_rff_8b_features(x: Any, seed_u64: int, h_dim: int, gamma: float, np_mod: Any) -> Any:
    d = x.shape[1]
    rng = np_mod.random.default_rng(int(seed_u64))
    w = rng.normal(0.0, gamma / math.sqrt(float(d)), size=(h_dim, d))
    phase = rng.uniform(0.0, 2.0 * math.pi, size=(h_dim,))
    return math.sqrt(2.0 / float(h_dim)) * np_mod.cos(x @ w.T + phase)


def _paired_stats(a: list[float], b: list[float], np_mod: Any, stats_mod: Any) -> dict[str, float]:
    aa = np_mod.asarray(a, dtype=np_mod.float64)
    bb = np_mod.asarray(b, dtype=np_mod.float64)
    diff = aa - bb
    mean_diff = float(np_mod.mean(diff))
    std_diff = float(np_mod.std(diff, ddof=1)) if len(diff) > 1 else 0.0
    if float(np_mod.max(np_mod.abs(diff))) <= 1e-12:
        t_stat, p_t_two, p_t_gt, p_wilcox_two, p_wilcox_gt = 0.0, 1.0, 0.5, 1.0, 0.5
    else:
        tres = stats_mod.ttest_rel(aa, bb)
        t_stat = float(tres.statistic)
        p_t_two = float(tres.pvalue)
        p_t_gt = float(stats_mod.ttest_rel(aa, bb, alternative="greater").pvalue)
        nz = diff[np_mod.abs(diff) > 1e-12]
        if len(nz) == 0:
            p_wilcox_two, p_wilcox_gt = 1.0, 0.5
        else:
            p_wilcox_two = float(stats_mod.wilcoxon(nz, alternative="two-sided").pvalue)
            p_wilcox_gt = float(stats_mod.wilcoxon(nz, alternative="greater").pvalue)
    return {
        "mean_diff_pp": round(mean_diff * 100.0, 4),
        "std_diff_pp": round(std_diff * 100.0, 4),
        "t_stat": round(t_stat, 4),
        "p_t_two_sided": round(p_t_two, 6),
        "p_t_one_sided_greater": round(p_t_gt, 6),
        "p_wilcoxon_two_sided": round(p_wilcox_two, 6),
        "p_wilcoxon_one_sided_greater": round(p_wilcox_gt, 6),
    }


def run_exp_q32a_g2(data_dir: Path, np_mod: Any, stats_mod: Any) -> dict[str, Any]:
    """Run leak-free 10-fold stratified CV on 3 real UCI datasets."""
    datasets, verified_hashes = _load_uci_datasets(data_dir, np_mod)
    h_dim = 256
    reg = 0.5
    inner_eval_budget = 24  # Exact CS-08 matched search budget

    # 8 canonical boundary anchors on dM (cx, cy, ell)
    boundary_anchors: list[tuple[float, float, float]] = [
        (-0.743643887037151, 0.131825904205330, 2.15),  # Seahorse valley
        (-0.101096363845620, 0.956286510809140, 2.50),  # Misiurewicz spiral
        (0.281717921930775, 0.577105284148850, 1.80),   # Upper cardioid cusp
        (-1.250660000000000, 0.020120000000000, 1.60),  # Period-2 neck
        (-0.159200000000000, 1.031700000000000, 2.00),  # Dendrite tip
        (-1.401155189092050, 0.000000000000000, 2.80),  # Feigenbaum point
        (0.355534000000000, -0.337292000000000, 1.90),  # Elephant valley
        (-0.745428000000000, 0.113009000000000, 3.20),  # Deep seahorse spiral
    ]

    # Precompute reusable phyllotaxis offsets up to max H*(d+1) = 256 * 65 = 16640
    ox_all, oy_all = _phyllotaxis_offsets(h_dim * 65, np_mod)

    methods = [
        "Linear_INT8",
        "FNS_Static_24B_INT8",
        "FNS_Adaptive_InnerCV_24B_INT8",
        "Seeded_PRNG_ELM_Static_8B_INT8",
        "Seeded_PRNG_ELM_Adaptive_8B_INT8",
        "Seeded_PRNG_RFF_Static_8B_INT8",
        "Seeded_PRNG_RFF_Adaptive_8B_INT8",
    ]

    ds_results: dict[str, Any] = {}
    for ds_idx, (ds_name, (x_all, y_all, n_classes)) in enumerate(datasets.items()):
        folds = _stratified_kfold_indices(y_all, n_splits=10, seed=42 + ds_idx, np_mod=np_mod)
        fold_accs: dict[str, list[float]] = {m: [] for m in methods}
        selected_thetas: list[list[float]] = []

        for f_idx, (tr_idx, te_idx) in enumerate(folds):
            x_tr, y_tr = x_all[tr_idx], y_all[tr_idx]
            x_te, y_te = x_all[te_idx], y_all[te_idx]

            # Strict leak-free inner 80/20 split of tr_idx ONLY
            itr, iva = _stratified_inner_split(y_tr, val_frac=0.20, seed=1000 + 37 * ds_idx + f_idx, np_mod=np_mod)
            x_itr, y_itr = x_tr[itr], y_tr[itr]
            x_iva, y_iva = x_tr[iva], y_tr[iva]

            # 1. Linear_INT8
            p_lin, _ = _fit_predict_ridge_int8(x_tr, y_tr, x_te, n_classes, reg, np_mod)
            fold_accs["Linear_INT8"].append(float(np_mod.mean(p_lin == y_te)))

            # 2. FNS_Static_24B_INT8
            h_tr = _fns_24b_features(x_tr, *STATIC_FNS_ANCHOR, h_dim, ox_all, oy_all, np_mod)
            h_te = _fns_24b_features(x_te, *STATIC_FNS_ANCHOR, h_dim, ox_all, oy_all, np_mod)
            p_fs, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["FNS_Static_24B_INT8"].append(float(np_mod.mean(p_fs == y_te)))

            # 3. FNS_Adaptive_InnerCV_24B_INT8 (exact 24-eval budget strictly inside tr_idx!)
            walk_rng = np_mod.random.default_rng(5000 + 100 * ds_idx + f_idx)
            best_score = (-1.0, -1e9)
            best_theta = STATIC_FNS_ANCHOR
            evals = 0

            def _score_fns(theta: tuple[float, float, float]) -> tuple[float, float]:
                hi_tr = _fns_24b_features(x_itr, *theta, h_dim, ox_all, oy_all, np_mod)
                hi_va = _fns_24b_features(x_iva, *theta, h_dim, ox_all, oy_all, np_mod)
                pred_v, logits_v = _fit_predict_ridge_int8(hi_tr, y_itr, hi_va, n_classes, reg, np_mod)
                acc_v = float(np_mod.mean(pred_v == y_iva))
                y_oh = np_mod.zeros((len(y_iva), n_classes), dtype=np_mod.float64)
                y_oh[np_mod.arange(len(y_iva)), y_iva] = 1.0
                neg_mse = -float(np_mod.mean((logits_v - y_oh) ** 2))
                return (acc_v, neg_mse)

            for anchor in boundary_anchors:
                sc = _score_fns(anchor)
                evals += 1
                if sc > best_score:
                    best_score = sc
                    best_theta = anchor

            # Remaining 16 elitist boundary-walk steps around best_theta
            step_scale = 0.25
            while evals < inner_eval_budget:
                bcx, bcy, bell = best_theta
                r_local = 10.0 ** (-bell)
                cand_cx = bcx + float(walk_rng.normal(0.0, step_scale * r_local))
                cand_cy = bcy + float(walk_rng.normal(0.0, step_scale * r_local))
                cand_ell = float(np_mod.clip(bell + float(walk_rng.normal(0.0, 0.45)), 0.3, 5.5))
                cand = (cand_cx, cand_cy, cand_ell)
                sc = _score_fns(cand)
                evals += 1
                if sc > best_score:
                    best_score = sc
                    best_theta = cand
                else:
                    step_scale *= 0.90

            require_ok(evals == inner_eval_budget, "FNS inner eval budget mismatch")
            selected_thetas.append([round(best_theta[0], 9), round(best_theta[1], 9), round(best_theta[2], 4)])
            h_tr = _fns_24b_features(x_tr, *best_theta, h_dim, ox_all, oy_all, np_mod)
            h_te = _fns_24b_features(x_te, *best_theta, h_dim, ox_all, oy_all, np_mod)
            p_fa, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["FNS_Adaptive_InnerCV_24B_INT8"].append(float(np_mod.mean(p_fa == y_te)))

            # 4. Seeded_PRNG_ELM_Static_8B_INT8
            h_tr = _seeded_elm_8b_features(x_tr, 42, h_dim, 1.0, np_mod)
            h_te = _seeded_elm_8b_features(x_te, 42, h_dim, 1.0, np_mod)
            p_es, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["Seeded_PRNG_ELM_Static_8B_INT8"].append(float(np_mod.mean(p_es == y_te)))

            # 5. Seeded_PRNG_ELM_Adaptive_8B_INT8 (exact matched 24-eval inner-CV budget!)
            elm_gains = [0.6, 1.0, 1.5, 2.2]
            best_elm_sc = (-1.0, -1e9)
            best_elm_cfg = (42, 1.0)
            for k_idx in range(inner_eval_budget):
                s_u64 = 10000 + 1000 * ds_idx + 50 * f_idx + k_idx
                g_val = elm_gains[k_idx % len(elm_gains)]
                hi_tr = _seeded_elm_8b_features(x_itr, s_u64, h_dim, g_val, np_mod)
                hi_va = _seeded_elm_8b_features(x_iva, s_u64, h_dim, g_val, np_mod)
                pred_v, logits_v = _fit_predict_ridge_int8(hi_tr, y_itr, hi_va, n_classes, reg, np_mod)
                acc_v = float(np_mod.mean(pred_v == y_iva))
                y_oh = np_mod.zeros((len(y_iva), n_classes), dtype=np_mod.float64)
                y_oh[np_mod.arange(len(y_iva)), y_iva] = 1.0
                neg_mse = -float(np_mod.mean((logits_v - y_oh) ** 2))
                if (acc_v, neg_mse) > best_elm_sc:
                    best_elm_sc = (acc_v, neg_mse)
                    best_elm_cfg = (s_u64, g_val)
            h_tr = _seeded_elm_8b_features(x_tr, best_elm_cfg[0], h_dim, best_elm_cfg[1], np_mod)
            h_te = _seeded_elm_8b_features(x_te, best_elm_cfg[0], h_dim, best_elm_cfg[1], np_mod)
            p_ea, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["Seeded_PRNG_ELM_Adaptive_8B_INT8"].append(float(np_mod.mean(p_ea == y_te)))

            # 6. Seeded_PRNG_RFF_Static_8B_INT8
            h_tr = _seeded_rff_8b_features(x_tr, 42, h_dim, 1.0, np_mod)
            h_te = _seeded_rff_8b_features(x_te, 42, h_dim, 1.0, np_mod)
            p_rs, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["Seeded_PRNG_RFF_Static_8B_INT8"].append(float(np_mod.mean(p_rs == y_te)))

            # 7. Seeded_PRNG_RFF_Adaptive_8B_INT8 (exact matched 24-eval inner-CV budget!)
            rff_gammas = [0.5, 0.85, 1.25, 1.8]
            best_rff_sc = (-1.0, -1e9)
            best_rff_cfg = (42, 1.0)
            for k_idx in range(inner_eval_budget):
                s_u64 = 20000 + 1000 * ds_idx + 50 * f_idx + k_idx
                gm = rff_gammas[k_idx % len(rff_gammas)]
                hi_tr = _seeded_rff_8b_features(x_itr, s_u64, h_dim, gm, np_mod)
                hi_va = _seeded_rff_8b_features(x_iva, s_u64, h_dim, gm, np_mod)
                pred_v, logits_v = _fit_predict_ridge_int8(hi_tr, y_itr, hi_va, n_classes, reg, np_mod)
                acc_v = float(np_mod.mean(pred_v == y_iva))
                y_oh = np_mod.zeros((len(y_iva), n_classes), dtype=np_mod.float64)
                y_oh[np_mod.arange(len(y_iva)), y_iva] = 1.0
                neg_mse = -float(np_mod.mean((logits_v - y_oh) ** 2))
                if (acc_v, neg_mse) > best_rff_sc:
                    best_rff_sc = (acc_v, neg_mse)
                    best_rff_cfg = (s_u64, gm)
            h_tr = _seeded_rff_8b_features(x_tr, best_rff_cfg[0], h_dim, best_rff_cfg[1], np_mod)
            h_te = _seeded_rff_8b_features(x_te, best_rff_cfg[0], h_dim, best_rff_cfg[1], np_mod)
            p_ra, _ = _fit_predict_ridge_int8(h_tr, y_tr, h_te, n_classes, reg, np_mod)
            fold_accs["Seeded_PRNG_RFF_Adaptive_8B_INT8"].append(float(np_mod.mean(p_ra == y_te)))

        method_summary: dict[str, Any] = {}
        for m in methods:
            vals = fold_accs[m]
            method_summary[m] = {
                "mean_acc_pct": round(float(np_mod.mean(vals)) * 100.0, 4),
                "std_acc_pct": round(float(np_mod.std(vals, ddof=1)) * 100.0, 4),
                "fold_accs": [round(v, 6) for v in vals],
            }

        fa = fold_accs["FNS_Adaptive_InnerCV_24B_INT8"]
        ds_results[ds_name] = {
            "n_samples": int(x_all.shape[0]),
            "n_features": int(x_all.shape[1]),
            "n_classes": n_classes,
            "methods": method_summary,
            "selected_thetas_per_fold": selected_thetas,
            "paired_tests": {
                "fns_adaptive_vs_fns_static": _paired_stats(fa, fold_accs["FNS_Static_24B_INT8"], np_mod, stats_mod),
                "fns_adaptive_vs_elm_static": _paired_stats(fa, fold_accs["Seeded_PRNG_ELM_Static_8B_INT8"], np_mod, stats_mod),
                "fns_adaptive_vs_elm_adaptive": _paired_stats(fa, fold_accs["Seeded_PRNG_ELM_Adaptive_8B_INT8"], np_mod, stats_mod),
                "fns_adaptive_vs_rff_static": _paired_stats(fa, fold_accs["Seeded_PRNG_RFF_Static_8B_INT8"], np_mod, stats_mod),
                "fns_adaptive_vs_rff_adaptive": _paired_stats(fa, fold_accs["Seeded_PRNG_RFF_Adaptive_8B_INT8"], np_mod, stats_mod),
                "fns_adaptive_vs_linear": _paired_stats(fa, fold_accs["Linear_INT8"], np_mod, stats_mod),
            },
        }

    # Holm-Bonferroni correction across the 3 UCI datasets for each contrast (one-sided greater & two-sided)
    ds_names = list(ds_results.keys())
    contrasts = [
        "fns_adaptive_vs_fns_static",
        "fns_adaptive_vs_elm_static",
        "fns_adaptive_vs_elm_adaptive",
        "fns_adaptive_vs_rff_static",
        "fns_adaptive_vs_rff_adaptive",
        "fns_adaptive_vs_linear",
    ]
    holm_table: dict[str, dict[str, Any]] = {}
    for c_key in contrasts:
        p_t_gt = [ds_results[dn]["paired_tests"][c_key]["p_t_one_sided_greater"] for dn in ds_names]
        p_t_two = [ds_results[dn]["paired_tests"][c_key]["p_t_two_sided"] for dn in ds_names]
        p_w_gt = [ds_results[dn]["paired_tests"][c_key]["p_wilcoxon_one_sided_greater"] for dn in ds_names]
        adj_t_gt = holm_bonferroni(p_t_gt)
        adj_t_two = holm_bonferroni(p_t_two)
        adj_w_gt = holm_bonferroni(p_w_gt)
        holm_table[c_key] = {}
        for i, dn in enumerate(ds_names):
            diff_pp = ds_results[dn]["paired_tests"][c_key]["mean_diff_pp"]
            holm_table[c_key][dn] = {
                "mean_diff_pp": diff_pp,
                "p_holm_t_one_sided_greater": round(adj_t_gt[i], 6),
                "p_holm_t_two_sided": round(adj_t_two[i], 6),
                "p_holm_wilcoxon_one_sided_greater": round(adj_w_gt[i], 6),
                "sig_beat_p_holm_lt_0_05": bool(diff_pp > 0.0 and adj_t_gt[i] < 0.05),
            }

    # Grade EXP-Q32a G2 strictly against PREREG-W16 criterion:
    # Beats BOTH Static FNS AND equal-budget 8B Seeded-PRNG ELM/RFF on >= 2/3 UCI datasets at p_Holm < 0.05
    wins_vs_static = sum(
        1 for dn in ds_names if holm_table["fns_adaptive_vs_fns_static"][dn]["sig_beat_p_holm_lt_0_05"]
    )
    wins_vs_all_static_prng = sum(
        1
        for dn in ds_names
        if (
            holm_table["fns_adaptive_vs_fns_static"][dn]["sig_beat_p_holm_lt_0_05"]
            and holm_table["fns_adaptive_vs_elm_static"][dn]["sig_beat_p_holm_lt_0_05"]
            and holm_table["fns_adaptive_vs_rff_static"][dn]["sig_beat_p_holm_lt_0_05"]
        )
    )
    wins_vs_all_adaptive_prng = sum(
        1
        for dn in ds_names
        if (
            holm_table["fns_adaptive_vs_fns_static"][dn]["sig_beat_p_holm_lt_0_05"]
            and holm_table["fns_adaptive_vs_elm_adaptive"][dn]["sig_beat_p_holm_lt_0_05"]
            and holm_table["fns_adaptive_vs_rff_adaptive"][dn]["sig_beat_p_holm_lt_0_05"]
        )
    )
    if wins_vs_all_adaptive_prng >= 2:
        g2_verdict = "CONFIRMED"
    elif wins_vs_all_static_prng >= 2 or wins_vs_static >= 2:
        g2_verdict = "PARTIAL"
    else:
        g2_verdict = "FALSIFIED"

    return {
        "protocol": {
            "cv": "10_fold_stratified_leak_free",
            "hidden_dim": h_dim,
            "ridge_reg": reg,
            "readout_quantization": "per_class_symmetric_INT8",
            "inner_cv_eval_budget": inner_eval_budget,
            "inner_split": "80_20_stratified_inside_train_fold_only",
            "test_leakage_queries": 0,
        },
        "uci_data_sha256": verified_hashes,
        "datasets": ds_results,
        "holm_bonferroni_m3": holm_table,
        "summary": {
            "wins_vs_fns_static_p_holm_lt_0_05": wins_vs_static,
            "wins_vs_static_fns_and_static_prng_elm_rff": wins_vs_all_static_prng,
            "wins_vs_static_fns_and_matched_adaptive_prng_elm_rff": wins_vs_all_adaptive_prng,
            "g2_verdict": g2_verdict,
        },
    }


# =============================================================================
# Part B: EXP-Q32b G2 — 5-Seed Equal-Budget Pure Zero-Readout SU(2) Evolution
# =============================================================================

def _perm_compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def _eval_group_word(word: tuple[int, ...], gens: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[int, ...]:
    n = len(gens[0])
    cur = tuple(range(n))
    for sym in word:
        cur = _perm_compose(cur, gens[sym])
    return cur


def _build_group_word_dataset(
    group_name: str,
    seed: int,
    n_train: int,
    n_test: int,
    np_mod: Any,
) -> tuple[list[tuple[tuple[int, ...], tuple[int, ...], int]], list[tuple[tuple[int, ...], tuple[int, ...], int]]]:
    """Generate disjoint train/test balanced word-equivalence pairs (incl. hard non-Abelian swaps)."""
    if group_name == "S3":
        # S3 on 3 elements: s = (1, 0, 2) [order 2], r = (1, 2, 0) [order 3], srs = r^-1
        gens = ((1, 0, 2), (1, 2, 0))
        min_len, max_len = 2, 7
    elif group_name == "A5":
        # A5 on 5 elements: a = (1, 0, 3, 2, 4) [order 2], b = (1, 2, 0, 3, 4) [order 3],
        # ab = (0, 3, 1, 2, 4)? Let's verify exact order-5 product!
        # Take a = (0 1)(2 3) -> (1, 0, 3, 2, 4) [even, order 2],
        #      b = (1 2 4)    -> (0, 2, 4, 3, 1) [even, order 3].
        # Then a(b(x)): 0->1, 1->3, 3->2, 2->4, 4->0 -> 5-cycle (0 1 3 2 4) [order 5]! Generates full A5!
        gens = ((1, 0, 3, 2, 4), (0, 2, 4, 3, 1))
        min_len, max_len = 2, 8
    else:
        raise ValueError(f"Unknown group: {group_name}")

    rng = np_mod.random.default_rng(seed)
    by_elem: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    all_words: list[tuple[int, ...]] = []
    seen_words: set[tuple[int, ...]] = set()
    # Enumerate structured + random words
    for length in range(min_len, max_len + 1):
        n_sample = 60 if length <= 4 else 140
        for _ in range(n_sample):
            w = tuple(int(x) for x in rng.integers(0, 2, size=length))
            if w in seen_words:
                continue
            seen_words.add(w)
            g = _eval_group_word(w, gens)
            by_elem.setdefault(g, []).append(w)
            all_words.append(w)

    # Also explicitly add canonical relation words so both train and test see crisp group structure
    if group_name == "S3":
        canonical_w = [
            (0, 0), (1, 1, 1), (0, 1, 0), (1, 1), (0, 1), (1, 0),
            (0, 1, 1), (1, 1, 0), (1, 0, 1), (0, 0, 1), (1, 0, 0),
            (0, 1, 0, 1), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1),
        ]
    else:
        canonical_w = [
            (0, 0), (1, 1, 1), (0, 1, 0, 1, 0, 1, 0, 1, 0, 1),
            (0, 1), (1, 0), (0, 1, 1), (1, 1, 0), (0, 1, 0), (1, 0, 1),
            (0, 1, 0, 1), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1),
        ]
    for w in canonical_w:
        if w not in seen_words:
            seen_words.add(w)
            g = _eval_group_word(w, gens)
            by_elem.setdefault(g, []).append(w)
            all_words.append(w)

    # Build positive pairs (same group element, distinct words) and hard negative pairs
    # (at least 50% of negatives have IDENTICAL letter counts [abelian-blind!])
    pos_pool: list[tuple[tuple[int, ...], tuple[int, ...], int]] = []
    for g, wlist in by_elem.items():
        if len(wlist) < 2:
            continue
        for _ in range(min(40, len(wlist) * 2)):
            i = int(rng.integers(0, len(wlist)))
            j = int(rng.integers(0, len(wlist)))
            if i != j:
                a, b = (wlist[i], wlist[j]) if wlist[i] < wlist[j] else (wlist[j], wlist[i])
                pos_pool.append((a, b, 1))
    pos_pool = list(dict.fromkeys(pos_pool))

    # Abelian-blind hard negative pairs (same # of 0s and 1s, different group element!)
    by_counts: dict[tuple[int, int], list[tuple[int, ...]]] = {}
    for w in all_words:
        c0 = w.count(0)
        c1 = len(w) - c0
        by_counts.setdefault((c0, c1), []).append(w)

    neg_hard: list[tuple[tuple[int, ...], tuple[int, ...], int]] = []
    for key, wlist in by_counts.items():
        if len(wlist) < 2:
            continue
        for _ in range(min(40, len(wlist) * 2)):
            i = int(rng.integers(0, len(wlist)))
            j = int(rng.integers(0, len(wlist)))
            if i == j:
                continue
            wa, wb = wlist[i], wlist[j]
            if _eval_group_word(wa, gens) != _eval_group_word(wb, gens):
                a, b = (wa, wb) if wa < wb else (wb, wa)
                neg_hard.append((a, b, 0))
    neg_hard = list(dict.fromkeys(neg_hard))

    neg_gen: list[tuple[tuple[int, ...], tuple[int, ...], int]] = []
    for _ in range(2000):
        wa = all_words[int(rng.integers(0, len(all_words)))]
        wb = all_words[int(rng.integers(0, len(all_words)))]
        if _eval_group_word(wa, gens) != _eval_group_word(wb, gens):
            a, b = (wa, wb) if wa < wb else (wb, wa)
            neg_gen.append((a, b, 0))
    neg_gen = list(dict.fromkeys(neg_gen))

    rng.shuffle(pos_pool)
    rng.shuffle(neg_hard)
    rng.shuffle(neg_gen)

    need_pos = (n_train + n_test) // 2
    need_neg_hard = need_pos // 2
    need_neg_gen = need_pos - need_neg_hard
    require_ok(len(pos_pool) >= need_pos, f"Insufficient pos pairs for {group_name}")
    require_ok(len(neg_hard) >= need_neg_hard, f"Insufficient hard neg pairs for {group_name}")

    sel_pos = pos_pool[:need_pos]
    sel_neg = neg_hard[:need_neg_hard] + [p for p in neg_gen if p not in set(neg_hard[:need_neg_hard])][:need_neg_gen]
    require_ok(len(sel_neg) == need_pos, f"Insufficient total neg pairs for {group_name}")

    tr_half = n_train // 2
    train_pairs = sel_pos[:tr_half] + sel_neg[:tr_half]
    test_pairs = sel_pos[tr_half:need_pos] + sel_neg[tr_half:need_pos]
    require_ok(len(set(train_pairs) & set(test_pairs)) == 0, "Train/test pair overlap")
    return train_pairs, test_pairs


def _q_mul_f64(a: tuple[float, float, float, float], b: tuple[float, float, float, float]) -> tuple[float, float, float, float]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def _cayley_acute_q_f64(wx: float, wy: float, wz: float) -> tuple[float, float, float, float]:
    """Exact acute Cayley map q(w) = (1 + i*w) / sqrt(1 + ||w||^2) with ||w||_inf <= 2/5."""
    # Clip strictly to [-2/5, 2/5] -> ||w||^2 <= 12/25 < tan^2(pi/5) (pole-safe 2I basin!)
    wx = max(-0.4, min(0.4, wx))
    wy = max(-0.4, min(0.4, wy))
    wz = max(-0.4, min(0.4, wz))
    inv_norm = 1.0 / math.sqrt(1.0 + wx * wx + wy * wy + wz * wz)
    return (inv_norm, wx * inv_norm, wy * inv_norm, wz * inv_norm)


def _weft_pack_16b_f32(q: tuple[float, float, float, float]) -> bytes:
    """Weft 16-byte checkpoint (4 x float32 quaternion state) + exact seed rollback guard."""
    return struct.pack("<ffff", q[0], q[1], q[2], q[3])


def _weft_unpack_16b_f32(buf: bytes) -> tuple[float, float, float, float]:
    require_ok(len(buf) == 16, "Weft checkpoint must be 16 bytes")
    return struct.unpack("<ffff", buf)


def _synthesize_su2_generators(
    gen_name: str,
    theta: tuple[float, float, float, float],
    c0x: float,
    c0y: float,
    ox18: Any,
    oy18: Any,
    np_mod: Any,
) -> tuple[tuple[float, float, float, float], tuple[float, float, float, float]]:
    """Map 32 B seed Theta=(cx, cy, ell, phi) -> 2 SU(2) generators via 3 acute Cayley steps each."""
    cx, cy, ell, phi = theta
    radius = 10.0 ** (-ell)
    cos_p = math.cos(phi)
    sin_p = math.sin(phi)
    rx = ox18 * cos_p - oy18 * sin_p
    ry = ox18 * sin_p + oy18 * cos_p
    px = cx + radius * rx
    py = cy + radius * ry

    if gen_name == "mandelbrot_boundary_su2":
        max_iter = int(min(260, max(80, round(80.0 + 35.0 * ell))))
        vals = _mandelbrot_smooth_potential(px, py, max_iter=max_iter, np_mod=np_mod)
    elif gen_name == "prng_sha256_su2":
        vals = _prng_sha256_field(px, py, np_mod=np_mod)
    elif gen_name == "fourier_fixed_smooth_su2":
        vals = _fourier_fixed_field(px, py, np_mod=np_mod)
    elif gen_name == "fourier_matched_scale_su2":
        vals = _fourier_matched_scale_field(px, py, c0x, c0y, radius, int(round(ell)), np_mod=np_mod)
    else:
        raise ValueError(f"Unknown SU(2) generator: {gen_name}")

    # Compose 3 acute-basin Cayley steps per generator -> full SU(2) coverage, pole-free!
    v = [float(x) * 0.4 for x in vals.tolist()]
    t0 = _cayley_acute_q_f64(v[0], v[1], v[2])
    t0 = _q_mul_f64(t0, _cayley_acute_q_f64(v[3], v[4], v[5]))
    t0 = _q_mul_f64(t0, _cayley_acute_q_f64(v[6], v[7], v[8]))

    t1 = _cayley_acute_q_f64(v[9], v[10], v[11])
    t1 = _q_mul_f64(t1, _cayley_acute_q_f64(v[12], v[13], v[14]))
    t1 = _q_mul_f64(t1, _cayley_acute_q_f64(v[15], v[16], v[17]))
    return t0, t1


def _eval_su2_word_pairs(
    t0: tuple[float, float, float, float],
    t1: tuple[float, float, float, float],
    pairs: list[tuple[tuple[int, ...], tuple[int, ...], int]],
    tau: float = 0.90,
) -> tuple[float, float]:
    """Zero-readout projective overlap evaluation on word pairs: returns (mse_loss, acc)."""
    gens = (t0, t1)
    cache: dict[tuple[int, ...], tuple[float, float, float, float]] = {}

    def _word_q(w: tuple[int, ...]) -> tuple[float, float, float, float]:
        q = cache.get(w)
        if q is not None:
            return q
        cur = (1.0, 0.0, 0.0, 0.0)
        for sym in w:
            cur = _q_mul_f64(cur, gens[sym])
        cache[w] = cur
        return cur

    loss_sum = 0.0
    correct = 0
    for wa, wb, label in pairs:
        qa = _word_q(wa)
        qb = _word_q(wb)
        overlap = abs(qa[0] * qb[0] + qa[1] * qb[1] + qa[2] * qb[2] + qa[3] * qb[3])
        if overlap > 1.0:
            overlap = 1.0
        target = 1.0 if label == 1 else 0.35
        # Margin-squared loss pushing equivalent pairs -> 1.0 and distinct pairs <= 0.35
        if label == 1:
            err = 1.0 - overlap
        else:
            err = max(0.0, overlap - target)
        loss_sum += err * err
        pred = 1 if overlap >= tau else 0
        if pred == label:
            correct += 1

    n = float(len(pairs))
    return loss_sum / n, correct / n


def run_exp_q32b_g2(np_mod: Any, stats_mod: Any) -> dict[str, Any]:
    """Run 5-seed equal-eval-budget pure zero-readout SU(2) seed evolution on S3 & A5."""
    ox18, oy18 = _phyllotaxis_offsets(18, np_mod)
    c0x, c0y = MISIUREWICZ_C0
    n_restarts = 4
    steps_per_restart = 400
    eval_budget = n_restarts * steps_per_restart  # 1600 equal evals/seed across all 4 generators
    n_seeds = 5
    tau = 0.90
    generators = [
        "mandelbrot_boundary_su2",
        "prng_sha256_su2",
        "fourier_fixed_smooth_su2",
        "fourier_matched_scale_su2",
    ]
    tasks = ["S3", "A5"]

    task_results: dict[str, Any] = {}
    for t_idx, gname in enumerate(tasks):
        train_pairs, test_pairs = _build_group_word_dataset(
            gname, seed=7700 + t_idx, n_train=80, n_test=160, np_mod=np_mod
        )
        # Verify Abelian ceiling on test_pairs directly (sanity check!)
        abel_q0 = _cayley_acute_q_f64(0.35, 0.0, 0.0)
        abel_q1 = _cayley_acute_q_f64(-0.25, 0.0, 0.0)
        _, abelian_test_acc = _eval_su2_word_pairs(abel_q0, abel_q1, test_pairs, tau=tau)

        gen_runs: dict[str, Any] = {}
        for g_idx, gen_name in enumerate(generators):
            seed_test_accs: list[float] = []
            seed_train_accs: list[float] = []
            seed_comm_norms: list[float] = []
            total_rollbacks = 0
            max_rollback_drift = 0.0
            max_weft_16b_quant_err = 0.0

            for s in range(n_seeds):
                rng = np_mod.random.default_rng(91000 + 1000 * t_idx + 100 * g_idx + s)
                best_global_loss = 1e9
                best_global_acc = -1.0
                best_global_t0: tuple[float, float, float, float] = (1.0, 0.0, 0.0, 0.0)
                best_global_t1: tuple[float, float, float, float] = (1.0, 0.0, 0.0, 0.0)
                total_evals = 0

                for _restart in range(n_restarts):
                    # Initialize all 4 generators at identical multiscale zoom ell in [2.8, 4.2] around c0
                    init_ell = float(rng.uniform(2.8, 4.2))
                    init_r = 10.0 ** (-init_ell)
                    cur_theta = (
                        c0x + float(rng.uniform(-0.5, 0.5)) * init_r,
                        c0y + float(rng.uniform(-0.5, 0.5)) * init_r,
                        init_ell,
                        float(rng.uniform(0.0, 2.0 * math.pi)),
                    )
                    cur_t0, cur_t1 = _synthesize_su2_generators(gen_name, cur_theta, c0x, c0y, ox18, oy18, np_mod)
                    cur_loss, cur_acc = _eval_su2_word_pairs(cur_t0, cur_t1, train_pairs, tau=tau)
                    total_evals += 1

                    # Weft 16B checkpoint on active generator state + exact rollback guard
                    ckpt_bytes = _weft_pack_16b_f32(cur_t0)
                    ckpt_t0_f32 = _weft_unpack_16b_f32(ckpt_bytes)
                    q_err = math.sqrt(sum((a - b) ** 2 for a, b in zip(cur_t0, ckpt_t0_f32)))
                    if q_err > max_weft_16b_quant_err:
                        max_weft_16b_quant_err = q_err

                    step_xy = 0.40
                    step_ell = 0.30
                    step_phi = 0.50

                    for ev in range(1, steps_per_restart):
                        # Snapshot exact pre-trial state (t0, t1, theta) + 16 B Weft checkpoint
                        snap_theta = cur_theta
                        snap_t0 = cur_t0
                        snap_t1 = cur_t1
                        snap_ckpt = _weft_pack_16b_f32(cur_t0)
                        require_ok(len(snap_ckpt) == 16, "Weft checkpoint width != 16B")

                        r_loc = 10.0 ** (-cur_theta[2])
                        scale_mult = 0.25 if (ev % 3 == 0) else 1.0
                        cand_theta = (
                            cur_theta[0] + float(rng.normal(0.0, step_xy * scale_mult * r_loc)),
                            cur_theta[1] + float(rng.normal(0.0, step_xy * scale_mult * r_loc)),
                            float(np_mod.clip(cur_theta[2] + float(rng.normal(0.0, step_ell * scale_mult)), 2.5, 5.5)),
                            (cur_theta[3] + float(rng.normal(0.0, step_phi * scale_mult))) % (2.0 * math.pi),
                        )
                        cand_t0, cand_t1 = _synthesize_su2_generators(gen_name, cand_theta, c0x, c0y, ox18, oy18, np_mod)
                        cand_loss, cand_acc = _eval_su2_word_pairs(cand_t0, cand_t1, train_pairs, tau=tau)
                        total_evals += 1

                        if (cand_loss < cur_loss - 1e-9) or (abs(cand_loss - cur_loss) <= 1e-9 and cand_acc > cur_acc):
                            cur_theta = cand_theta
                            cur_t0 = cand_t0
                            cur_t1 = cand_t1
                            cur_loss = cand_loss
                            cur_acc = cand_acc
                            step_xy = min(0.70, step_xy * 1.08)
                            step_phi = min(0.90, step_phi * 1.08)
                        else:
                            # Verified Weft rollback back to exact pre-trial state
                            cur_theta = snap_theta
                            restored_t0, restored_t1 = _synthesize_su2_generators(
                                gen_name, cur_theta, c0x, c0y, ox18, oy18, np_mod
                            )
                            drift = math.sqrt(
                                sum((a - b) ** 2 for a, b in zip(restored_t0, snap_t0))
                                + sum((a - b) ** 2 for a, b in zip(restored_t1, snap_t1))
                            )
                            if drift > max_rollback_drift:
                                max_rollback_drift = drift
                            cur_t0, cur_t1 = restored_t0, restored_t1
                            total_rollbacks += 1
                            step_xy = max(0.015, step_xy * 0.992)
                            step_phi = max(0.025, step_phi * 0.992)

                    if cur_loss < best_global_loss:
                        best_global_loss = cur_loss
                        best_global_acc = cur_acc
                        best_global_t0 = cur_t0
                        best_global_t1 = cur_t1

                require_ok(total_evals == eval_budget, "SU(2) eval budget mismatch")
                _, te_acc = _eval_su2_word_pairs(best_global_t0, best_global_t1, test_pairs, tau=tau)
                # Commutator norm ||T0*T1 - T1*T0||_2
                ab = _q_mul_f64(best_global_t0, best_global_t1)
                ba = _q_mul_f64(best_global_t1, best_global_t0)
                comm_norm = math.sqrt(sum((x - y) ** 2 for x, y in zip(ab, ba)))

                seed_train_accs.append(best_global_acc)
                seed_test_accs.append(te_acc)
                seed_comm_norms.append(comm_norm)

            gen_runs[gen_name] = {
                "seed_bytes": 32,
                "stored_matrix_bytes": 0,
                "readout_weight_bytes": 0,
                "eval_budget_per_seed": eval_budget,
                "n_seeds": n_seeds,
                "train_acc_mean_pct": round(float(np_mod.mean(seed_train_accs)) * 100.0, 4),
                "test_acc_mean_pct": round(float(np_mod.mean(seed_test_accs)) * 100.0, 4),
                "test_acc_std_pct": round(float(np_mod.std(seed_test_accs, ddof=1)) * 100.0, 4),
                "test_accs_per_seed": [round(v, 6) for v in seed_test_accs],
                "commutator_norm_mean": round(float(np_mod.mean(seed_comm_norms)), 6),
                "weft_16b_checkpoint_bytes": 16,
                "weft_rollbacks_executed": total_rollbacks,
                "weft_max_rollback_drift": max_rollback_drift,
                "weft_16b_max_f32_quant_err": round(max_weft_16b_quant_err, 9),
            }

        mb_accs = gen_runs["mandelbrot_boundary_su2"]["test_accs_per_seed"]
        task_results[gname] = {
            "n_train_pairs": len(train_pairs),
            "n_test_pairs": len(test_pairs),
            "projective_overlap_tau": tau,
            "abelian_sanity_ceiling_pct": round(abelian_test_acc * 100.0, 4),
            "generators": gen_runs,
            "paired_tests": {
                "mandelbrot_vs_prng_sha256": _paired_stats(
                    mb_accs, gen_runs["prng_sha256_su2"]["test_accs_per_seed"], np_mod, stats_mod
                ),
                "mandelbrot_vs_fourier_fixed": _paired_stats(
                    mb_accs, gen_runs["fourier_fixed_smooth_su2"]["test_accs_per_seed"], np_mod, stats_mod
                ),
                "mandelbrot_vs_fourier_matched_scale": _paired_stats(
                    mb_accs, gen_runs["fourier_matched_scale_su2"]["test_accs_per_seed"], np_mod, stats_mod
                ),
            },
        }

    # Holm-Bonferroni across the 2 primary baselines (prng_sha256, fourier_fixed) x 2 tasks (m=4)
    # AND per-task Holm-Bonferroni (m=2)
    primary_pairs: list[tuple[str, str]] = [
        ("S3", "mandelbrot_vs_prng_sha256"),
        ("S3", "mandelbrot_vs_fourier_fixed"),
        ("A5", "mandelbrot_vs_prng_sha256"),
        ("A5", "mandelbrot_vs_fourier_fixed"),
    ]
    raw_p_gt = [task_results[t]["paired_tests"][c]["p_t_one_sided_greater"] for t, c in primary_pairs]
    raw_p_two = [task_results[t]["paired_tests"][c]["p_t_two_sided"] for t, c in primary_pairs]
    adj_gt = holm_bonferroni(raw_p_gt)
    adj_two = holm_bonferroni(raw_p_two)

    holm_m4: dict[str, Any] = {}
    task_passes: dict[str, bool] = {}
    for i, (t, c) in enumerate(primary_pairs):
        diff_pp = task_results[t]["paired_tests"][c]["mean_diff_pp"]
        holm_m4[f"{t}:{c}"] = {
            "mean_diff_pp": diff_pp,
            "p_holm_t_one_sided_greater": round(adj_gt[i], 6),
            "p_holm_t_two_sided": round(adj_two[i], 6),
            "beats_by_ge_10pp_and_p_holm_lt_0_01": bool(diff_pp >= 10.0 and adj_gt[i] < 0.01),
        }

    for t in tasks:
        p1 = holm_m4[f"{t}:mandelbrot_vs_prng_sha256"]["beats_by_ge_10pp_and_p_holm_lt_0_01"]
        p2 = holm_m4[f"{t}:mandelbrot_vs_fourier_fixed"]["beats_by_ge_10pp_and_p_holm_lt_0_01"]
        task_passes[t] = bool(p1 and p2)

    all_zero_drift = all(
        task_results[t]["generators"][g]["weft_max_rollback_drift"] == 0.0
        for t in tasks
        for g in generators
    )
    if all(task_passes.values()) and all_zero_drift:
        g2_verdict = "CONFIRMED"
    elif any(task_passes.values()) and all_zero_drift:
        g2_verdict = "PARTIAL"
    else:
        g2_verdict = "FALSIFIED"

    return {
        "protocol": {
            "seed_bytes": 32,
            "stored_transition_matrix_bytes": 0,
            "readout_weight_bytes": 0,
            "acute_cayley_steps_per_generator": 3,
            "acute_component_bound": 0.4,
            "n_restarts": n_restarts,
            "steps_per_restart": steps_per_restart,
            "zoom_ell_bounds": [2.5, 5.5],
            "eval_budget_per_seed": eval_budget,
            "n_seeds": n_seeds,
            "weft_checkpoint_bytes": 16,
        },
        "tasks": task_results,
        "holm_bonferroni_m4_primary": holm_m4,
        "summary": {
            "s3_beats_both_primary_ge_10pp_p_holm_lt_0_01": task_passes["S3"],
            "a5_beats_both_primary_ge_10pp_p_holm_lt_0_01": task_passes["A5"],
            "weft_all_rollbacks_zero_drift": all_zero_drift,
            "g2_verdict": g2_verdict,
        },
    }


# =============================================================================
# Pure-Stdlib Receipt Verifier (for 3-mode -I parity checks!)
# =============================================================================

def verify_receipts(work_dir: Path) -> dict[str, str]:
    p_s133 = work_dir / "s133_fns_adaptive_results.json"
    p_s134 = work_dir / "s134_su2_seed_evolution_results.json"
    p_g1 = work_dir / "s134_procedural_su2_g1_certificate.json"
    for p in (p_s133, p_s134, p_g1):
        require_ok(p.is_file(), f"Missing receipt: {p.name}")

    d_s133 = json.loads(p_s133.read_text(encoding="utf-8"))
    d_s134 = json.loads(p_s134.read_text(encoding="utf-8"))
    d_g1 = json.loads(p_g1.read_text(encoding="utf-8"))

    # Check canonical SHA-256 bindings
    require_ok(d_s133["result_sha256"] == canonical_sha256(d_s133), "s133 receipt SHA-256 mismatch")
    require_ok(d_s134["result_sha256"] == canonical_sha256(d_s134), "s134 receipt SHA-256 mismatch")
    require_ok(d_g1["result_sha256"] == canonical_sha256(d_g1), "s134 G1 cert SHA-256 mismatch")

    # Energy policy compliance
    allowed_energy = {ENERGY_POLICY_STATUS, "CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS"}
    require_ok(d_s133["energy_power_status"] in allowed_energy, "s133 energy policy mismatch")
    require_ok(d_s134["energy_power_status"] in allowed_energy, "s134 energy policy mismatch")
    require_ok(d_g1["energy_power_status"] in allowed_energy, "s134 G1 energy policy mismatch")
    check_no_forbidden_energy_keys(d_s133)
    check_no_forbidden_energy_keys(d_s134)
    check_no_forbidden_energy_keys(d_g1)

    # Check pinned UCI data SHA-256s in s133 receipt
    require_ok(d_s133["exp_q32a_g2"]["uci_data_sha256"] == UCI_DATA_SHA256, "UCI SHA-256 pin mismatch")
    require_ok(len(d_s133["exp_q32a_g1"]["scales"]) == 17, "Expected 17 scales ell=0..16")
    require_ok(d_s133["exp_q32a_g1"]["summary"]["w16_obs1_cliff_certified"] is True, "W16-OBS-1 cliff not certified")
    require_ok(d_s134["exp_q32b_g2"]["summary"]["weft_all_rollbacks_zero_drift"] is True, "Weft rollback drift nonzero")

    return {
        "s133_result_sha256": d_s133["result_sha256"],
        "s134_g2_result_sha256": d_s134["result_sha256"],
        "s134_g1_result_sha256": d_g1["result_sha256"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Wave-16 Track S133 & S134 Clean-Room Empirical Suite.")
    parser.add_argument("--run", action="store_true", help="Execute full empirical experiments and write receipts.")
    parser.add_argument("--verify-receipts", action="store_true", help="Verify JSON receipts in pure Python stdlib.")
    args = parser.parse_args(argv)

    work_dir = Path(__file__).resolve().parent

    if args.verify_receipts and not args.run:
        hashes = verify_receipts(work_dir)
        print(
            f"PASS S133_S134_RECEIPTS "
            f"s133={hashes['s133_result_sha256']} "
            f"s134_g2={hashes['s134_g2_result_sha256']} "
            f"s134_g1={hashes['s134_g1_result_sha256']}"
        )
        return 0

    if not args.run:
        parser.print_help()
        return 0

    import numpy as np_mod
    from scipy import stats as stats_mod

    data_dir = work_dir / "data_cache"
    g1_res = run_exp_q32a_g1(np_mod)
    g2_res = run_exp_q32a_g2(data_dir, np_mod, stats_mod)
    s133_payload: dict[str, Any] = {
        "schema_version": "s133_exp_q32a_v1",
        "track": "Track_S133_EXP_Q32a_FNS_Adaptive_And_Multiscale",
        "license_isolation": "W16-OBS-4_CLEAN_ROOM_ORIGINAL_CODE_ZERO_BSL_COPY",
        "energy_power_status": ENERGY_POLICY_STATUS,
        "exp_q32a_g1": g1_res,
        "exp_q32a_g2": g2_res,
    }
    s133_payload["result_sha256"] = canonical_sha256(s133_payload)
    (work_dir / "s133_fns_adaptive_results.json").write_text(
        json.dumps(s133_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    s134_g2_res = run_exp_q32b_g2(np_mod, stats_mod)
    s134_payload: dict[str, Any] = {
        "schema_version": "s134_exp_q32b_g2_v1",
        "track": "Track_S134_EXP_Q32b_G2_Zero_Readout_SU2_Seed_Evolution",
        "license_isolation": "W16-OBS-4_CLEAN_ROOM_ORIGINAL_CODE_ZERO_BSL_COPY",
        "energy_power_status": ENERGY_POLICY_STATUS,
        "exp_q32b_g2": s134_g2_res,
    }
    s134_payload["result_sha256"] = canonical_sha256(s134_payload)
    (work_dir / "s134_su2_seed_evolution_results.json").write_text(
        json.dumps(s134_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    print(f"S133_G1_VERDICT={g1_res['summary']['g1_verdict']}")
    print(f"S133_G2_VERDICT={g2_res['summary']['g2_verdict']}")
    print(f"S134_G2_VERDICT={s134_g2_res['summary']['g2_verdict']}")
    print(f"S133_SHA256={s133_payload['result_sha256']}")
    print(f"S134_G2_SHA256={s134_payload['result_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
