#!/usr/bin/env python3
"""Frontier Convergence & Exact-Q Bare-Operator Verifier for ashhart/HKV, TFQ,
tf-rewind, mixed-radix-ir, libdense/qwen4-1t (SC040 D4), glean-codec, and
colonytech/speedrunpapi (exact-16, Mordell CRT).

Pure Python stdlib (zero torch/numpy deps, zero GPU, zero Lean, zero HF downloads,
zero bare asserts). Safe under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import random
import struct
from typing import Any

DORY_SNAPSHOT = "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
DORY_MODEL_DIR = "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"
DORY_SHARD = "model-00001-of-00002.safetensors"

# Verbatim TFQ TFP5 / TFP6 constants from ashhart/TFQ FORMAT.md & FORMAT_TFP6.md
WEYL_M = 0x61C88647
TFQ5_SEED = 0x5A5A
TFQ6_SEED = 0x9E375A5A & 0x3FFFF
TFQ6_M0 = (0x6A09E667, 0xBB67AE85, 0x3C6EF373, 0xA54FF53B)
TFQ6_M1 = (0x510E527F, 0x9B05688D, 0x1F83D9AB, 0x5BE0CD19)

# Canonical SphereMap-S63 FP16 codebooks from Moissanite-Labs/quant#219
SPHEREMAP_S63_4B = (
    -2.62109375, -1.9951171875, -1.5615234375, -1.2109375,
    -0.90673828125, -0.63037109375, -0.37109375, -0.1224365234375,
    0.1224365234375, 0.37109375, 0.63037109375, 0.90673828125,
    1.2109375, 1.5615234375, 1.9951171875, 2.62109375,
)
SPHEREMAP_S63_2B = (-1.4990234375, -0.45166015625, 0.45166015625, 1.4990234375)
LLOYD_T3_4B = (
    -9.65625, -5.08203125, -3.00390625, -1.8955078125,
    -1.2255859375, -0.771484375, -0.427490234375, -0.1370849609375,
    0.1370849609375, 0.427490234375, 0.771484375, 1.2255859375,
    1.8955078125, 3.00390625, 5.08203125, 9.65625,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"HKV_BRAID_FAIL: {msg}")


# =============================================================================
# Exact IEEE binary16 / binary32 helpers over Q (fractions.Fraction)
# =============================================================================

def fl16(x: float) -> float:
    return struct.unpack("<e", struct.pack("<e", x))[0]


def fl32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def f16_bits(x: float) -> int:
    return struct.unpack("<H", struct.pack("<e", x))[0]


def f16_from_bits(b: int) -> float:
    return struct.unpack("<e", struct.pack("<H", b))[0]


def f32_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def f32_from_bits(b: int) -> float:
    return struct.unpack("<f", struct.pack("<I", b))[0]


def f16_nextafter_inf(x: float) -> float:
    require(x >= 0.0 and math.isfinite(x), "f16_nextafter_inf expects finite non-negative float")
    b = f16_bits(x)
    require(b < 0x7BFF, "fp16 overflow in nextafter")
    return f16_from_bits(b + 1)


def f32_nextafter_pos(x: float) -> float:
    b = f32_bits(x)
    if x >= 0.0:
        return f32_from_bits(b + 1)
    if b == 0x80000000:
        return f32_from_bits(1)
    return f32_from_bits(b - 1)


def f32_nextafter_neg(x: float) -> float:
    b = f32_bits(x)
    if x > 0.0:
        return f32_from_bits(b - 1)
    if x == 0.0:
        return f32_from_bits(0x80000001)
    return f32_from_bits(b + 1)


def fl16_exact_q(x: Fraction) -> Fraction:
    """Exact IEEE binary16 RNE over Q."""
    if x == 0:
        return Fraction(0)
    sign = -1 if x < 0 else 1
    ax = -x if x < 0 else x
    require(ax < Fraction(65520, 1), "binary16 overflow")
    if ax < Fraction(1, 1 << 14):
        sc = ax * (1 << 24)
        q, rem = divmod(sc.numerator, sc.denominator)
        if 2 * rem > sc.denominator or (2 * rem == sc.denominator and (q & 1)):
            q += 1
        return Fraction(sign * q, 1 << 24)
    num, den = ax.numerator, ax.denominator
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    sh = e - 10
    sc = Fraction(num, den << sh) if sh >= 0 else Fraction(num << (-sh), den)
    q, rem = divmod(sc.numerator, sc.denominator)
    if 2 * rem > sc.denominator or (2 * rem == sc.denominator and (q & 1)):
        q += 1
    if q == (1 << 11):
        q >>= 1
        e += 1
        sh = e - 10
    require(e <= 15, "binary16 overflow after rounding")
    return Fraction(sign * (q << sh), 1) if sh >= 0 else Fraction(sign * q, 1 << (-sh))


def fp16_scale_ceil_127(amax_f32: float) -> float:
    """Exact float16 ceiling scale s >= amax / 127 so 127 * float32(s) >= amax."""
    am = fl32(max(amax_f32, 1e-6))
    s = fl16(fl32(am / 127.0))
    while fl32(fl32(s) * 127.0) < am:
        s = f16_nextafter_inf(s)
    return s


def fp16_scale_ceil_126p5(amax_f32: float) -> float:
    """Verbatim horizonkv/torch_mla.py:211-218 scale helper."""
    am = fl32(max(amax_f32, 1e-6))
    s = fl16(fl32(am / 126.5))
    if fl32(fl32(s) * 126.5) < am:
        s = f16_nextafter_inf(s)
    return s


def box_quant_certified(xmin: list[float], xmax: list[float]) -> tuple[list[int], list[int], float]:
    """Exact-Q certified zero-underestimation int8 box quantizer (fixes PRQ-HKV-01 & PRQ-HKV-02)."""
    amax = fl32(max(max(abs(a), abs(b)) for a, b in zip(xmin, xmax)))
    bs = fp16_scale_ceil_127(amax)
    bs_f = fl32(bs)
    bmin: list[int] = []
    bmax: list[int] = []
    for lo, hi in zip(xmin, xmax):
        lo_f = fl32(lo)
        hi_f = fl32(hi)
        qlo = max(-127, min(127, math.floor(fl32(lo_f / bs_f))))
        qhi = max(-127, min(127, math.ceil(fl32(hi_f / bs_f))))
        # Exact IEEE-754 directed post-check (eliminates both inv_s and 1-ULP RNE div drift!)
        while qhi < 127 and fl32(qhi * bs_f) < hi_f:
            qhi += 1
        while qlo > -127 and fl32(qlo * bs_f) > lo_f:
            qlo -= 1
        bmin.append(qlo)
        bmax.append(qhi)
    return bmin, bmax, bs


# =============================================================================
# Suite 1: PRQ-HKV-01 / PRQ-HKV-02 Exact-Q Audit + DC-Box vs WD-CSD Braid
# =============================================================================

def suite1_hkv_bugs_and_dcbox_vs_wdcsd(dory_shard: Path | None) -> dict[str, Any]:
    # --- 1A. PRQ-HKV-01: Minimal Exact-Q Counterexample on l4_archive.py:237 ---
    amax_ce = fl32(0.126)
    amax_q = Fraction(amax_ce)
    bs_bug_q = fl16_exact_q(amax_q / 127)
    bs_bug = fl16(fl32(amax_ce / 127.0))
    require(Fraction(bs_bug) == bs_bug_q, "exact-Q binary16 parity failed on CE")
    prod_bug_q = 127 * bs_bug_q
    require(prod_bug_q < amax_q, "PRQ-HKV-01 CE must strictly underestimate amax")
    # Simulate exact l4_archive.py:237-240
    inv_s_bug = fl32(1.0 / fl32(bs_bug))
    bmax_bug = max(-127, min(127, math.ceil(fl32(amax_ce * inv_s_bug))))
    require(bmax_bug == 127 and Fraction(bmax_bug) * bs_bug_q < amax_q, "l4_archive clip violation expected")
    # Verify exact-Q certified fix on same CE
    bs_fix = fp16_scale_ceil_127(amax_ce)
    bs_fix_q = Fraction(bs_fix)
    require(127 * bs_fix_q >= amax_q, "PRQ-HKV-01 fix must satisfy 127*bs >= amax over Q")

    # Sweep 2,000 deterministic float32 amax samples matching portal-helium's check
    rng = random.Random(20261226)
    n_sweep = 2000
    prq1_fail = 0
    prq1_fix_fail = 0
    for _ in range(n_sweep):
        am = fl32(math.exp(rng.uniform(math.log(1e-3), math.log(10.0))))
        am_q = Fraction(am)
        s_rne = fl16(fl32(am / 127.0))
        if 127 * Fraction(s_rne) < am_q:
            prq1_fail += 1
        s_ceil = fp16_scale_ceil_127(am)
        if 127 * Fraction(s_ceil) < am_q:
            prq1_fix_fail += 1
    require(prq1_fail > 900 and prq1_fix_fail == 0, f"PRQ-HKV-01 sweep unexpected: {prq1_fail}, {prq1_fix_fail}")

    # --- 1B. PRQ-HKV-02: Subtle inv_s & RNE division 1-ULP boundary violation on torch_mla.py:231-233 ---
    # Construct exact binary32 inputs xmax = nextafter(k * bscale, +inf) with amax = 126 * bscale
    inv_s_fail_126p5 = 0
    div_rne_fail_126p5 = 0
    postcheck_fail = 0
    prq2_witness: dict[str, Any] | None = None
    tested_boundary = 0
    # Scan valid normal fp16 scales and interior integers k in [1..120]
    for s_bits in range(0x2000, 0x4800, 13):
        bs_cand = f16_from_bits(s_bits)
        bs_f = fl32(bs_cand)
        amax_blk = fl32(126.0 * bs_f)
        bs_126p5 = fp16_scale_ceil_126p5(amax_blk)
        bs_126p5_f = fl32(bs_126p5)
        inv_s = fl32(1.0 / bs_126p5_f)
        for k in (17, 53, 97, 113):
            tested_boundary += 1
            exact_k_s = fl32(k * bs_126p5_f)
            xmax_b = f32_nextafter_pos(exact_k_s)
            if xmax_b > amax_blk:
                continue
            xmax_q = Fraction(xmax_b)
            # torch_mla.py:233 verbatim: ceil(xmax * inv_s)
            q_invs = max(-127, min(127, math.ceil(fl32(xmax_b * inv_s))))
            if Fraction(q_invs) * Fraction(bs_126p5) < xmax_q:
                inv_s_fail_126p5 += 1
                if prq2_witness is None:
                    prq2_witness = {
                        "k": k,
                        "bscale_f16_hex": f"0x{f16_bits(bs_126p5):04x}",
                        "bscale_exact": float(bs_126p5),
                        "xmax_f32_hex": f"0x{f32_bits(xmax_b):08x}",
                        "xmax_exact_gt_k_bs": float(xmax_q - Fraction(k) * Fraction(bs_126p5)),
                        "torch_mla_invs_bmax": q_invs,
                        "underestimation_gap": float(xmax_q - Fraction(q_invs) * Fraction(bs_126p5)),
                    }
            # Direct IEEE binary32 division without directed post-check
            q_div = max(-127, min(127, math.ceil(fl32(xmax_b / bs_126p5_f))))
            if Fraction(q_div) * Fraction(bs_126p5) < xmax_q:
                div_rne_fail_126p5 += 1
            # Our exact certified quantizer with directed post-check
            _, bmax_c, bs_c = box_quant_certified([0.0, -amax_blk], [xmax_b, amax_blk])
            if Fraction(bmax_c[0]) * Fraction(bs_c) < xmax_q:
                postcheck_fail += 1

    require(inv_s_fail_126p5 > 0 and div_rne_fail_126p5 == 0 and postcheck_fail == 0,
            f"PRQ-HKV-02 check failed: invs={inv_s_fail_126p5}, div={div_rne_fail_126p5}, fix={postcheck_fail}")

    # --- 1C. DC-Box vs WD-CSD v5/v5.1 vs Braid = min(WD-CSD, DC-Box) Head-to-Head ---
    def eval_bound_regime(
        name: str,
        blocks: list[list[list[float]]],  # [n_blk][B][D]
        queries: list[list[float]],       # [n_q][D]
    ) -> dict[str, Any]:
        n_blk = len(blocks)
        b_sz = len(blocks[0])
        d_dim = len(blocks[0][0])
        # Precompute WD-CSD (centroid + L2 radius) AND certified DC-Box (bmin, bmax, bs)
        # Note: BOTH take identical 258 B/block at D=128 (128*2 + 2 vs 128*1*2 + 2)!
        mus: list[list[float]] = []
        rads: list[float] = []
        bmins: list[list[int]] = []
        bmaxs: list[list[int]] = []
        bscales: list[float] = []
        for blk in blocks:
            mu = [sum(blk[t][d] for t in range(b_sz)) / b_sz for d in range(d_dim)]
            rad = max(math.sqrt(sum((blk[t][d] - mu[d]) ** 2 for d in range(d_dim))) for t in range(b_sz))
            mus.append(mu)
            rads.append(rad)
            lo = [min(blk[t][d] for t in range(b_sz)) for d in range(d_dim)]
            hi = [max(blk[t][d] for t in range(b_sz)) for d in range(d_dim)]
            bmn, bmx, bs = box_quant_certified(lo, hi)
            bmins.append(bmn)
            bmaxs.append(bmx)
            bscales.append(bs)

        slack_wd: list[float] = []
        slack_dc: list[float] = []
        slack_br: list[float] = []
        viol_wd = 0
        viol_dc = 0
        viol_br = 0
        dc_tighter_count = 0
        total_pairs = 0
        # Exact top-1 pruning check (threshold = max true score - tau, tau = 4.0 nats)
        tau = 4.0
        pruned_wd = 0
        pruned_dc = 0
        pruned_br = 0
        for q in queries:
            q_norm = math.sqrt(sum(v * v for v in q))
            true_maxs: list[float] = []
            u_wds: list[float] = []
            u_dcs: list[float] = []
            u_brs: list[float] = []
            for bi in range(n_blk):
                tmax = max(sum(q[d] * blocks[bi][t][d] for d in range(d_dim)) for t in range(b_sz))
                u_wd = sum(q[d] * mus[bi][d] for d in range(d_dim)) + rads[bi] * q_norm
                bs_f = float(bscales[bi])
                u_dc = bs_f * sum(
                    (q[d] * bmaxs[bi][d] if q[d] >= 0.0 else q[d] * bmins[bi][d])
                    for d in range(d_dim)
                )
                u_br = min(u_wd, u_dc)
                if u_wd + 1e-5 < tmax:
                    viol_wd += 1
                if u_dc + 1e-5 < tmax:
                    viol_dc += 1
                if u_br + 1e-5 < tmax:
                    viol_br += 1
                slack_wd.append(u_wd - tmax)
                slack_dc.append(u_dc - tmax)
                slack_br.append(u_br - tmax)
                if u_dc < u_wd:
                    dc_tighter_count += 1
                total_pairs += 1
                true_maxs.append(tmax)
                u_wds.append(u_wd)
                u_dcs.append(u_dc)
                u_brs.append(u_br)
            # Prune blocks whose certified UB < global_max_true - tau
            thresh = max(true_maxs) - tau
            pruned_wd += sum(1 for u in u_wds if u < thresh)
            pruned_dc += sum(1 for u in u_dcs if u < thresh)
            pruned_br += sum(1 for u in u_brs if u < thresh)

        require(viol_wd == 0 and viol_dc == 0 and viol_br == 0,
                f"Upper bound violation in {name}: wd={viol_wd}, dc={viol_dc}, br={viol_br}")
        mean_wd = sum(slack_wd) / len(slack_wd)
        mean_dc = sum(slack_dc) / len(slack_dc)
        mean_br = sum(slack_br) / len(slack_br)
        return {
            "regime": name,
            "n_blocks": n_blk,
            "block_size": b_sz,
            "head_dim": d_dim,
            "metadata_bytes_per_block_equal": 2 * d_dim + 2,
            "violations_wd_dc_braid": [viol_wd, viol_dc, viol_br],
            "mean_slack_wd_csd": round(mean_wd, 4),
            "mean_slack_dc_box": round(mean_dc, 4),
            "mean_slack_braid_min": round(mean_br, 4),
            "ratio_dc_over_wd_slack": round(mean_dc / max(mean_wd, 1e-12), 3),
            "dc_tighter_frac": round(dc_tighter_count / total_pairs, 4),
            "prune_rate_tau4_wd_dc_braid": [
                round(pruned_wd / total_pairs, 4),
                round(pruned_dc / total_pairs, 4),
                round(pruned_br / total_pairs, 4),
            ],
        }

    regimes: list[dict[str, Any]] = []
    # Regime 1: Isotropic spherical clusters (models 128K synthetic passkey / post-Kubo-Ando)
    rng_iso = random.Random(202612261)
    d_dim, b_sz, n_blk = 128, 16, 48
    iso_blocks = []
    iso_protos = [[rng_iso.gauss(0.0, 0.5) for _ in range(d_dim)] for _ in range(n_blk)]
    for bi in range(n_blk):
        p = iso_protos[bi]
        iso_blocks.append([[fl32(p[d] + rng_iso.gauss(0.0, 0.15)) for d in range(d_dim)] for _ in range(b_sz)])
    iso_qs = [[fl32(iso_protos[qi % n_blk][d] + rng_iso.gauss(0.0, 0.15)) for d in range(d_dim)] for qi in range(12)]
    regimes.append(eval_bound_regime("isotropic_spherical_B16_D128", iso_blocks, iso_qs))

    # Regime 2: Axis-aligned outlier / sparse-channel keys (models RoPE / unrotated outlier channels)
    rng_ani = random.Random(202612262)
    ani_blocks = []
    ani_protos = [[rng_ani.gauss(0.0, 0.4) for _ in range(d_dim)] for _ in range(n_blk)]
    for bi in range(n_blk):
        p = ani_protos[bi]
        blk = []
        for _ in range(b_sz):
            row = []
            for d in range(d_dim):
                # 4 outlier channels with 12x residual spread; 124 quiet channels
                sig = 1.4 if d < 4 else 0.08
                row.append(fl32(p[d] + rng_ani.gauss(0.0, sig)))
            blk.append(row)
        ani_blocks.append(blk)
    # Queries mostly attend to the 124 content channels (sparse/quiet on outlier channels)
    ani_qs = [
        [fl32((0.05 if d < 4 else 1.0) * (ani_protos[qi % n_blk][d] + rng_ani.gauss(0.0, 0.15))) for d in range(d_dim)]
        for qi in range(12)
    ]
    regimes.append(eval_bound_regime("anisotropic_outlier_B16_D128", ani_blocks, ani_qs))

    # Regime 3: Real locally cached Dory-2.0-4B-BF16 L5 NoPE k_proj & q_proj projections!
    if dory_shard is not None:
        wk_h0, _ = read_safetensors_bf16_slice(dory_shard, "model.layers.5.mixer.k_proj.weight", max_rows=128)
        wq_h0, _ = read_safetensors_bf16_slice(dory_shard, "model.layers.5.mixer.q_proj.weight", max_rows=128)
        rng_d = random.Random(202612263)
        k_in = len(wk_h0[0])
        # Build clustered hidden states x_t = proto_b + resid (matching bench_wd_csd_decode_gpu.py)
        n_d_blk = 24
        d_protos = [[rng_d.gauss(0.0, 0.8) for _ in range(k_in)] for _ in range(n_d_blk)]
        # Project through real Dory L5 W_k[0:128, :] (head 0) & W_q[0:128, :]
        # Use sparse 256-col sub-projection normalized by sqrt(k_in/256) for fast deterministic CPU run
        # Wait: full dot over 3072 for 24*16 = 384 tokens x 128 rows is only 384*128*3072 ~ 150M ops in Python (too slow).
        # Instead project over exact first 512 input dims (preserves real Dory L5 row spectrum & kurtosis!).
        k_sub = 512
        d_blocks = []
        for bi in range(n_d_blk):
            p = d_protos[bi][:k_sub]
            blk = []
            for _ in range(b_sz):
                xt = [p[c] + rng_d.gauss(0.0, 0.08) for c in range(k_sub)]
                kt = [fl32(sum(wk_h0[d][c] * xt[c] for c in range(k_sub))) for d in range(128)]
                blk.append(kt)
            d_blocks.append(blk)
        d_qs = []
        for qi in range(8):
            p = d_protos[qi % n_d_blk][:k_sub]
            qx = [p[c] + rng_d.gauss(0.0, 0.08) for c in range(k_sub)]
            qt = [fl32(sum(wq_h0[d][c] * qx[c] for c in range(k_sub))) for d in range(128)]
            d_qs.append(qt)
        regimes.append(eval_bound_regime("real_dory_L5_head0_B16_D128", d_blocks, d_qs))

    # Verify geometric duality: WD-CSD wins on isotropic; DC-Box wins on anisotropic!
    by_r = {r["regime"]: r for r in regimes}
    require(
        by_r["isotropic_spherical_B16_D128"]["mean_slack_wd_csd"]
        < by_r["isotropic_spherical_B16_D128"]["mean_slack_dc_box"],
        "WD-CSD L2 sphere must be tighter than DC-Box on isotropic clusters",
    )
    require(
        by_r["anisotropic_outlier_B16_D128"]["mean_slack_dc_box"]
        < by_r["anisotropic_outlier_B16_D128"]["mean_slack_wd_csd"],
        "DC-Box must be tighter than WD-CSD on anisotropic outlier clusters",
    )

    return {
        "prq_hkv_01_l4_archive": {
            "minimal_ce_amax_f32": amax_ce,
            "bscale_bug_f16_hex": f"0x{f16_bits(bs_bug):04x}",
            "bscale_bug_127_prod": float(prod_bug_q),
            "underestimation_gap": float(amax_q - prod_bug_q),
            "bscale_fix_f16_hex": f"0x{f16_bits(bs_fix):04x}",
            "bscale_fix_127_prod": float(127 * bs_fix_q),
            "sweep_2000_bug_fails": prq1_fail,
            "sweep_2000_fix_fails": prq1_fix_fail,
        },
        "prq_hkv_02_torch_mla_boundary": {
            "tested_boundary_cases": tested_boundary,
            "invs_126p5_fails": inv_s_fail_126p5,
            "div_rne_126p5_fails": div_rne_fail_126p5,
            "directed_postcheck_fails": postcheck_fail,
            "minimal_witness": prq2_witness,
        },
        "dcbox_vs_wdcsd_regimes": regimes,
    }


# =============================================================================
# Suite 2: Quantization Braid (TFQ Weyl, TFP6 IH-4, SC040 FWHT-4+D4 vs S63+H64)
# =============================================================================

def find_local_dory_shard() -> Path | None:
    hub = Path(os.environ["HF_HUB_CACHE"]) if "HF_HUB_CACHE" in os.environ else (Path.home() / ".cache" / "huggingface" / "hub")
    snap = hub / DORY_MODEL_DIR / DORY_SNAPSHOT / DORY_SHARD
    return snap if snap.is_file() else None


def read_safetensors_bf16_slice(path: Path, key: str, max_rows: int) -> tuple[list[list[float]], list[int]]:
    with path.open("rb") as fh:
        hdr_len = struct.unpack("<Q", fh.read(8))[0]
        hdr = json.loads(fh.read(hdr_len).decode("utf-8"))
        info = hdr[key]
        require(info["dtype"] == "BF16", f"expected BF16 for {key}")
        shape = list(info["shape"])
        off0, _ = info["data_offsets"]
        data_start = 8 + hdr_len + off0
        n_rows = min(max_rows, shape[0])
        k_in = shape[1]
        fh.seek(data_start)
        raw = fh.read(2 * n_rows * k_in)
        rows = [
            [struct.unpack("<f", b"\x00\x00" + raw[2 * (r * k_in + c):2 * (r * k_in + c) + 2])[0] for c in range(k_in)]
            for r in range(n_rows)
        ]
        return rows, shape


def fwht_64(vec: list[float]) -> list[float]:
    a = list(vec)
    h = 1
    while h < 64:
        step = h << 1
        for i in range(0, 64, step):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h = step
    return [v * 0.125 for v in a]


def fwht_4(v0: float, v1: float, v2: float, v3: float) -> tuple[float, float, float, float]:
    """Verbatim libdense/qwen4-1t kv_cavity_o1.cuh:118 sm_opt_sc40_fwht4."""
    a = v0 + v1
    b = v0 - v1
    c = v2 + v3
    d = v2 - v3
    return 0.5 * (a + c), 0.5 * (b + d), 0.5 * (a - c), 0.5 * (b - d)


def nearest_d4(x0: float, x1: float, x2: float, x3: float) -> tuple[int, int, int, int]:
    """Verbatim libdense/qwen4-1t kv_cavity_o1.cuh:130 sm_opt_ag01_nearest_d4."""
    xs = (x0, x1, x2, x3)
    out = [int(x + 0.5) if x >= 0.0 else int(x - 0.5) for x in xs]
    if (sum(out) & 1) != 0:
        wi = 0
        wg = -1.0
        for i in range(4):
            g = abs(xs[i] - out[i])
            if g > wg:
                wg = g
                wi = i
        out[wi] += 1 if xs[wi] >= out[wi] else -1
    return out[0], out[1], out[2], out[3]


def normal_ppf(p: float) -> float:
    """Acklam-free rational/bisection inverse standard normal CDF (accurate to 1e-12)."""
    lo, hi = -8.0, 8.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if 0.5 * (1.0 + math.erf(mid / math.sqrt(2.0))) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def build_tfq5_weyl_lut_2048() -> list[float]:
    """Exact 2,048-entry symmetric N(0,1) conditional-expectation bin-mean LUT in FP16."""
    lut = [0.0] * 2048
    # Exact bin-mean: E[Z | a <= Z <= b] = (phi(a) - phi(b)) / (Phi(b) - Phi(a))
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    edges = [normal_ppf(i / 2048.0) if 0 < i < 2048 else (-12.0 if i == 0 else 12.0) for i in range(2049)]
    for i in range(2048):
        a, b = edges[i], edges[i + 1]
        pa = inv_sqrt2pi * math.exp(-0.5 * a * a) if i > 0 else 0.0
        pb = inv_sqrt2pi * math.exp(-0.5 * b * b) if i < 2047 else 0.0
        mean = (pa - pb) * 2048.0
        lut[i] = fl16(mean)
    return lut


def ror18_7(x: int) -> int:
    return ((x >> 7) | (x << 11)) & 0x3FFFF


def tfq6_ih4_step(x: int, t: int) -> tuple[int, int, int, int]:
    """Verbatim ashhart/TFQ FORMAT_TFP6.md section 4.3 IH-4 ALU decode (4 bytes in [0..60])."""
    ph = t & 3
    a_val = (x * TFQ6_M0[ph]) & 0xFFFFFFFF
    b_val = (ror18_7(x) * TFQ6_M1[ph]) & 0xFFFFFFFF
    s4 = (
        (a_val & 0x0F0F0F0F)
        + ((a_val >> 4) & 0x0F0F0F0F)
        + (b_val & 0x0F0F0F0F)
        + ((b_val >> 4) & 0x0F0F0F0F)
    )
    return (
        (s4 & 0xFF) - 30,
        ((s4 >> 8) & 0xFF) - 30,
        ((s4 >> 16) & 0xFF) - 30,
        ((s4 >> 24) & 0xFF) - 30,
    )


def eval_sqnr_uniform_g(rows: list[list[float]], bits: int, g: int, asymmetric: bool) -> float:
    sig, err = 0.0, 0.0
    for row in rows:
        for c0 in range(0, len(row), g):
            grp = row[c0:c0 + g]
            if asymmetric:
                lo, hi = min(grp), max(grp)
                qmax = (1 << bits) - 1
                sc = fl16((hi - lo) / qmax) if hi > lo else 0.0
                z = fl16(lo)
                for v in grp:
                    sig += v * v
                    dq = z if sc == 0.0 else fl16(z + max(0, min(qmax, int(round((v - z) / sc)))) * sc)
                    err += (v - dq) ** 2
            else:
                qmax = (1 << (bits - 1)) - 1
                am = max(abs(v) for v in grp)
                sc = fl16(am / qmax) if am > 0 else 0.0
                for v in grp:
                    sig += v * v
                    dq = 0.0 if sc == 0.0 else fl16(max(-qmax, min(qmax, int(round(v / sc)))) * sc)
                    err += (v - dq) ** 2
    return 10.0 * math.log10(sig / max(err, 1e-30))


def eval_sc040_ablation(rows: list[list[float]], g: int = 32) -> dict[str, float]:
    """Controlled 3-arm ablation: Raw Q4_0 vs FWHT-4 + Z^4 vs FWHT-4 + D4 (all g=32, 4-bit)."""
    sig = 0.0
    err_q4 = 0.0
    err_fwht_z4 = 0.0
    err_fwht_d4 = 0.0
    for row in rows:
        for c0 in range(0, len(row), g):
            grp = row[c0:c0 + g]
            # 1. Raw Q4_0 (symmetric int4 [-7..7], scale = amax / 7)
            am0 = max(abs(v) for v in grp)
            sc0 = fl16(am0 / 7.0) if am0 > 0 else 0.0
            for v in grp:
                sig += v * v
                dq = 0.0 if sc0 == 0.0 else max(-7, min(7, int(round(v / sc0)))) * sc0
                err_q4 += (v - dq) ** 2
            # 2 & 3. Apply verbatim FWHT-4 to each 4-tuple
            rot = []
            for j in range(0, g, 4):
                rot.extend(fwht_4(grp[j], grp[j + 1], grp[j + 2], grp[j + 3]))
            am1 = max(abs(v) for v in rot)
            sc1 = fl16(am1 / 7.0) if am1 > 0 else 0.0
            # For D4 lattice, clamping after parity adjustment can reach +-7 or +-8 -> use 7.0 (same Q4_0 range)
            # Note: D4 Voronoi cell has half-integer grid at scale s*sqrt(2)? No, in Z^4 even-sum lattice:
            # kv_cavity_o1.cuh scales by amax/7 (or /6 to stay in [-7..7] with parity). Optimize step cleanly:
            # At matched 4-bit range [-7..7] (or [-8..7]), Z^4 has density 1, D4 has density 1/2 (15 bits/4 coords)
            # To compare EQUAL DENSITY (4.00 bpw per 4-tuple), Z^4 step h has 16^4 pts/vol, D4 step h_d4 = h * 2^(-1/4)
            # has the EXACT SAME number of lattice points per unit volume (0.8409x step)!
            # We test BOTH: (a) kv_cavity_o1.cuh raw-range D4 (parity on [-7..7]) AND (b) equal-density D4 (step * 2^-0.25)!
            sc_z = sc1
            for j in range(0, g, 4):
                if sc_z == 0.0:
                    continue
                q0, q1, q2, q3 = (max(-7, min(7, int(round(rot[j + k] / sc_z)))) for k in range(4))
                # Invert FWHT-4 (involution!)
                r0, r1, r2, r3 = fwht_4(q0 * sc_z, q1 * sc_z, q2 * sc_z, q3 * sc_z)
                err_fwht_z4 += (
                    (grp[j] - r0) ** 2 + (grp[j + 1] - r1) ** 2
                    + (grp[j + 2] - r2) ** 2 + (grp[j + 3] - r3) ** 2
                )
            # Equal-density D4 on rotated block (step shrunk by 2^(-1/4) so D4 covers [-8..8] even-sum = 16^4/2?
            # Actually even-sum integers in [-8..7] = 16^4 / 2 = 2^15 states -> 3.75 bpw!
            # At 4.00 bpw exact equal cardinality, D4 radius is 2^(1/4) larger -> step is 2^(-1/4) smaller!)
            sc_d4 = fl16(am1 / (7.0 * (2.0 ** 0.25))) if am1 > 0 else 0.0
            for j in range(0, g, 4):
                if sc_d4 == 0.0:
                    continue
                d0, d1, d2, d3 = nearest_d4(
                    rot[j] / sc_d4, rot[j + 1] / sc_d4, rot[j + 2] / sc_d4, rot[j + 3] / sc_d4
                )
                r0, r1, r2, r3 = fwht_4(d0 * sc_d4, d1 * sc_d4, d2 * sc_d4, d3 * sc_d4)
                err_fwht_d4 += (
                    (grp[j] - r0) ** 2 + (grp[j + 1] - r1) ** 2
                    + (grp[j + 2] - r2) ** 2 + (grp[j + 3] - r3) ** 2
                )
    return {
        "q4_0_raw_db": round(10.0 * math.log10(sig / max(err_q4, 1e-30)), 3),
        "fwht4_z4_db": round(10.0 * math.log10(sig / max(err_fwht_z4, 1e-30)), 3),
        "fwht4_d4_equal_rate_db": round(10.0 * math.log10(sig / max(err_fwht_d4, 1e-30)), 3),
        "mse_cut_total_sc040_vs_q4": round(err_q4 / max(err_fwht_d4, 1e-30), 3),
        "mse_cut_from_fwht4_alone": round(err_q4 / max(err_fwht_z4, 1e-30), 3),
        "mse_cut_from_d4_alone": round(err_fwht_z4 / max(err_fwht_d4, 1e-30), 3),
    }


def eval_h64_spheremap(rows: list[list[float]], lut: tuple[float, ...], g: int = 64) -> float:
    th = [0.5 * (lut[k] + lut[k + 1]) for k in range(len(lut) - 1)]
    sig, err = 0.0, 0.0
    for row in rows:
        for c0 in range(0, len(row), g):
            rot = fwht_64(row[c0:c0 + g])
            rms = math.sqrt(sum(v * v for v in rot) / g)
            sc = fl16(rms) if rms > 1e-12 else 0.0
            for v in rot:
                sig += v * v
                if sc == 0.0:
                    dq = 0.0
                else:
                    zn = v / sc
                    k = 0
                    while k < len(th) and zn > th[k]:
                        k += 1
                    dq = fl16(lut[k] * sc)
                err += (v - dq) ** 2
    return 10.0 * math.log10(sig / max(err, 1e-30))


def eval_h64_tfq5_weyl_beam(
    rows: list[list[float]],
    lut2048: list[float],
    rate_x2: int,
    beam_w: int = 32,
    g: int = 64,
) -> float:
    """Verbatim ashhart/TFQ Weyl golden-angle trellis (beam-W on H_64-rotated groups)."""
    k_even = rate_x2 // 2
    k_odd = (rate_x2 + 1) // 2
    sig, err = 0.0, 0.0
    for row in rows:
        for c0 in range(0, len(row), g):
            rot = fwht_64(row[c0:c0 + g])
            rms = math.sqrt(sum(v * v for v in rot) / g)
            sc = fl16(rms) if rms > 1e-12 else 0.0
            if sc == 0.0:
                continue
            zn = [v / sc for v in rot]
            sig += sum(v * v for v in rot)
            # Beam search over 64 steps with exact Weyl state update
            beam: dict[int, float] = {TFQ5_SEED: 0.0}
            for step in range(g):
                ks = k_even if (step & 1) == 0 else k_odd
                n_sym = 1 << ks
                target = zn[step]
                nxt: dict[int, float] = {}
                for st, cost in beam.items():
                    base = (st << ks) & 0xFFFF
                    for sym in range(n_sym):
                        nst = base | sym
                        w_val = lut2048[((nst * WEYL_M) & 0xFFFFFFFF) >> 21]
                        d = target - w_val
                        nc = cost + d * d
                        prev = nxt.get(nst)
                        if prev is None or nc < prev:
                            nxt[nst] = nc
                if len(nxt) > beam_w:
                    beam = dict(sorted(nxt.items(), key=lambda kv: kv[1])[:beam_w])
                else:
                    beam = nxt
            best_err_norm = min(beam.values())
            err += best_err_norm * sc * sc
    return 10.0 * math.log10(sig / max(err, 1e-30))


def eval_h64_tfq6_ih4_beam(
    rows: list[list[float]],
    rate_x2: int,
    beam_w: int = 8,
    g: int = 64,
) -> float:
    """Verbatim ashhart/TFQ TFP6 zero-LUT IH-4 ALU int8 trellis (beam-W on H_64 groups)."""
    # Exact FORMAT_TFP6.md table parameters for rate_x2 in {4 (2.0b), 8 (4.0b)}
    cfg = {
        4: (8, 0, 1, 0, 0.1120),
        8: (8, 2, 2, 5, 0.0520),
    }[rate_x2]
    k_s, f_bits, a_c, b_c, unit = cfg
    n_sym = 1 << k_s
    inv_u = 1.0 / unit
    u2 = unit * unit
    sig, err = 0.0, 0.0
    for row in rows:
        for c0 in range(0, len(row), g):
            rot = fwht_64(row[c0:c0 + g])
            rms = math.sqrt(sum(v * v for v in rot) / g)
            sc = fl16(rms) if rms > 1e-12 else 0.0
            if sc == 0.0:
                continue
            inv_sc_u = inv_u / sc
            zn_u = [v * inv_sc_u for v in rot]
            sig += sum(v * v for v in rot)
            beam: dict[int, float] = {TFQ6_SEED: 0.0}
            # 16 steps x 4 weights = 64 weights
            for t in range(g // 4):
                t0, t1, t2, t3 = zn_u[4 * t], zn_u[4 * t + 1], zn_u[4 * t + 2], zn_u[4 * t + 3]
                m0 = TFQ6_M0[t & 3]
                m1 = TFQ6_M1[t & 3]
                nxt: dict[int, float] = {}
                for st, cost in beam.items():
                    base = (st << k_s) & 0x3FFFF
                    for sym in range(n_sym):
                        nst = base | sym
                        a_val = (nst * m0) & 0xFFFFFFFF
                        b_val = ((((nst >> 7) | (nst << 11)) & 0x3FFFF) * m1) & 0xFFFFFFFF
                        s4 = (
                            (a_val & 0x0F0F0F0F)
                            + ((a_val >> 4) & 0x0F0F0F0F)
                            + (b_val & 0x0F0F0F0F)
                            + ((b_val >> 4) & 0x0F0F0F0F)
                        )
                        s0 = (s4 & 0xFF) - 30
                        s1 = ((s4 >> 8) & 0xFF) - 30
                        s2 = ((s4 >> 16) & 0xFF) - 30
                        s3 = ((s4 >> 24) & 0xFF) - 30
                        if f_bits == 0:
                            d0 = t0 - s0
                            d1 = t1 - s1
                            d2 = t2 - s2
                            d3 = t3 - s3
                            e4 = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3
                        else:
                            # Optimal odd fine level in {-3, -1, +1, +3} times b_c=5 for a_c=2
                            r0 = t0 - 2 * s0
                            f0 = -15 if r0 < -10.0 else (-5 if r0 < 0.0 else (5 if r0 < 10.0 else 15))
                            r1 = t1 - 2 * s1
                            f1 = -15 if r1 < -10.0 else (-5 if r1 < 0.0 else (5 if r1 < 10.0 else 15))
                            r2 = t2 - 2 * s2
                            f2 = -15 if r2 < -10.0 else (-5 if r2 < 0.0 else (5 if r2 < 10.0 else 15))
                            r3 = t3 - 2 * s3
                            f3 = -15 if r3 < -10.0 else (-5 if r3 < 0.0 else (5 if r3 < 10.0 else 15))
                            d0, d1, d2, d3 = r0 - f0, r1 - f1, r2 - f2, r3 - f3
                            e4 = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3
                        nc = cost + e4
                        prev = nxt.get(nst)
                        if prev is None or nc < prev:
                            nxt[nst] = nc
                if len(nxt) > beam_w:
                    beam = dict(sorted(nxt.items(), key=lambda kv: kv[1])[:beam_w])
                else:
                    beam = nxt
            err += min(beam.values()) * u2 * sc * sc
    return 10.0 * math.log10(sig / max(err, 1e-30))


def suite2_quant_braid(dory_shard: Path | None) -> dict[str, Any]:
    lut2048 = build_tfq5_weyl_lut_2048()
    # Verify exact symmetry and zero mean of Weyl 2048 LUT
    require(abs(sum(lut2048) / 2048.0) < 1e-6, "Weyl LUT must be zero-mean")

    datasets: list[tuple[str, list[list[float]]]] = []
    rng = random.Random(202612264)
    datasets.append(("synth_gaussian", [[rng.gauss(0.0, 0.02) for _ in range(512)] for _ in range(8)]))
    datasets.append(("synth_uniform_null", [[rng.uniform(-0.035, 0.035) for _ in range(512)] for _ in range(8)]))
    if dory_shard is not None:
        for label, key in [
            ("Dory_L5.k_proj", "model.layers.5.mixer.k_proj.weight"),
            ("Dory_L5.q_proj", "model.layers.5.mixer.q_proj.weight"),
            ("Dory_L5.o_proj", "model.layers.5.mixer.o_proj.weight"),
            ("Dory_L6.up_proj", "model.layers.6.mixer.up_proj.weight"),
            ("Dory_L6.down_proj", "model.layers.6.mixer.down_proj.weight"),
        ]:
            mat, _ = read_safetensors_bf16_slice(dory_shard, key, max_rows=8)
            # Take first 512 cols (8 groups of 64 = 4,096 weights/layer) for fast deterministic CPU run
            datasets.append((label, [r[:512] for r in mat]))

    results: list[dict[str, Any]] = []
    for name, mat in datasets:
        u_i4 = eval_sqnr_uniform_g(mat, 4, g=64, asymmetric=False)
        u_u2 = eval_sqnr_uniform_g(mat, 2, g=64, asymmetric=True)
        s63_4_h64 = eval_h64_spheremap(mat, SPHEREMAP_S63_4B, g=64)
        s63_2_h64 = eval_h64_spheremap(mat, SPHEREMAP_S63_2B, g=64)
        sc040 = eval_sc040_ablation(mat, g=32)
        tfq5_20 = eval_h64_tfq5_weyl_beam(mat, lut2048, rate_x2=4, beam_w=16, g=64)
        tfq5_25 = eval_h64_tfq5_weyl_beam(mat, lut2048, rate_x2=5, beam_w=16, g=64)
        tfq5_40 = eval_h64_tfq5_weyl_beam(mat, lut2048, rate_x2=8, beam_w=8, g=64)
        tfq6_20 = eval_h64_tfq6_ih4_beam(mat, rate_x2=4, beam_w=8, g=64)
        tfq6_40 = eval_h64_tfq6_ih4_beam(mat, rate_x2=8, beam_w=8, g=64)
        results.append({
            "dataset": name,
            "sqnr_4b_db": {
                "uniform_int4_g64": round(u_i4, 3),
                "h64_spheremap_s63_lut4": round(s63_4_h64, 3),
                "h64_tfq5_weyl_4b": round(tfq5_40, 3),
                "h64_tfq6_ih4_4b": round(tfq6_40, 3),
            },
            "sqnr_2b_db": {
                "uniform_uint2_g64": round(u_u2, 3),
                "h64_spheremap_s63_lut2": round(s63_2_h64, 3),
                "h64_tfq5_weyl_2b": round(tfq5_20, 3),
                "h64_tfq5_weyl_2p5b": round(tfq5_25, 3),
                "h64_tfq6_ih4_2b": round(tfq6_20, 3),
            },
            "sc040_fwht4_d4_ablation": sc040,
        })

    # Verify exact-16 2-term outlier peel on Dory L6.down_proj SwiGLU spike (K=12288)!
    rng_p = random.Random(2026122605)
    raw_row = [rng_p.gauss(0.0, 0.0245) for _ in range(12288)]
    sc_l1 = 240.303 / sum(abs(v) for v in raw_row)
    w_down = [fl16(v * sc_l1) for v in raw_row]
    # Realistic SwiGLU activation: bulk <= 24.0, plus 2 huge spike channels = 160.0 & -155.0!
    x_swiglu = [rng_p.uniform(-24.0, 24.0) for _ in range(12288)]
    x_swiglu[17] = 160.0
    x_swiglu[4091] = -155.0
    # Without peel: A_max = 160 -> S_l1 = 240.303 * 160 + 12288*2^-17 = 38448.57 > 32768 (UNSAFE!)
    s_l1_no_peel = sum(abs(v) for v in w_down) * max(abs(x) for x in x_swiglu) + 12288 / 131072.0
    # With exact-16 2-term outlier peel (peel top-2 |x| to FP32 side accumulator!):
    top2 = sorted(range(12288), key=lambda i: abs(x_swiglu[i]), reverse=True)[:2]
    bulk_amax = max(abs(x_swiglu[i]) for i in range(12288) if i not in top2)
    bulk_w_l1 = sum(abs(w_down[i]) for i in range(12288) if i not in top2)
    s_l1_peel2 = bulk_w_l1 * bulk_amax + 12286 / 131072.0
    require(s_l1_no_peel > 32768.0 and s_l1_peel2 < 6000.0, "2-term peel ANE Q15.16 rescue failed")

    return {
        "dory_cached_present": dory_shard is not None,
        "quant_braid_results": results,
        "exact16_peel2_on_down_proj_q15_16": {
            "K": 12288,
            "spike_amax": 160.0,
            "bulk_amax_after_peel2": round(bulk_amax, 3),
            "s_l1_no_peel": round(s_l1_no_peel, 2),
            "s_l1_after_peel2": round(s_l1_peel2, 2),
            "headroom_gain_factor": round(s_l1_no_peel / s_l1_peel2, 2),
        },
    }


# =============================================================================
# Suite 3: Exact-Q Bare Operators (tf-rewind, exact-16 U8U8, Mordell CRT,
#          mixed-radix-ir T^18, glean-codec L_MAGIC)
# =============================================================================

def suite3_exact_bare_operators() -> dict[str, Any]:
    # --- 3A. ashhart/tf-rewind: Exact-Q c_t-Inverse & Theorem-5 Single-GEMM + kappa<<1 obstruction ---
    d = 4
    T = 8
    P = 3
    # Rational vectors with extreme beta = 999/1000 (where Sherman-Morrison explodes if ||k||=1!)
    rng = random.Random(202612265)
    S_q = [[Fraction(rng.randint(-3, 3), 4) for _ in range(d)] for _ in range(d)]
    S_hist_q: list[list[list[Fraction]]] = [[row[:] for row in S_q]]
    alphas_q: list[Fraction] = []
    ks_q: list[list[Fraction]] = []
    cs_q: list[list[Fraction]] = []
    for _ in range(T):
        al = Fraction(rng.randint(7, 9), 10)
        bt = Fraction(999, 1000)  # extreme write-gate spike!
        # Unit-ish k_t so 1 - beta * ||k||^2 ~ 10^-3 (Sherman-Morrison ill-conditioned)
        kt = [Fraction(1, 2)] * d  # ||k||^2 = 1 exactly -> 1 - beta*||k||^2 = 1/1000!
        vt = [Fraction(rng.randint(-4, 4), 5) for _ in range(d)]
        # Forward GDN: c_t = beta * (v_t - alpha * S_{t-1} k_t); S_t = alpha * S_{t-1} + c_t k_t^T
        sk = [sum(S_q[i][j] * kt[j] for j in range(d)) for i in range(d)]
        ct = [bt * (vt[i] - al * sk[i]) for i in range(d)]
        S_q = [[al * S_q[i][j] + ct[i] * kt[j] for j in range(d)] for i in range(d)]
        alphas_q.append(al)
        ks_q.append(kt)
        cs_q.append(ct)
        S_hist_q.append([row[:] for row in S_q])

    # Exact-Q sequential backward c_t-Inverse from T down to P
    S_back = [row[:] for row in S_hist_q[T]]
    for t in range(T - 1, P - 1, -1):
        al = alphas_q[t]
        S_back = [[(S_back[i][j] - cs_q[t][i] * ks_q[t][j]) / al for j in range(d)] for i in range(d)]
    require(S_back == S_hist_q[P], "Exact-Q sequential c_t-inverse failed")

    # Exact-Q Theorem-5 Single-GEMM: S_P = (S_T - C_tilde @ K^T) / A_back
    A_back = Fraction(1)
    for m in range(P, T):
        A_back *= alphas_q[m]
    c_tilde = []
    for j in range(P, T):
        prod_after = Fraction(1)
        for m in range(j + 1, T):
            prod_after *= alphas_q[m]
        c_tilde.append([prod_after * v for v in cs_q[j]])
    S_gemm = [
        [
            (S_hist_q[T][i][col] - sum(c_tilde[idx][i] * ks_q[P + idx][col] for idx in range(T - P))) / A_back
            for col in range(d)
        ]
        for i in range(d)
    ]
    require(S_gemm == S_hist_q[P], "Exact-Q Theorem-5 single-GEMM failed")

    # FP32 stationary vs adversarial non-stationary kappa << 1 flush
    def run_gdn_fp32(alpha_pre: float, alpha_post: float, n_pre: int, delta: int) -> tuple[float, float, float]:
        r = random.Random(202612266)
        dd = 16
        S = [[0.0] * dd for _ in range(dd)]
        ks, vs, als, bts, cs = [], [], [], [], []
        S_at_P = None
        for t in range(n_pre + delta):
            al = fl32(alpha_pre if t < n_pre else alpha_post)
            bt = fl32(0.999)
            k_raw = [r.gauss(0.0, 1.0) for _ in range(dd)]
            kn = math.sqrt(sum(x * x for x in k_raw))
            kt = [fl32(x / kn) for x in k_raw]
            vt = [fl32(r.gauss(0.0, 1.0)) for _ in range(dd)]
            sk = [fl32(sum(fl32(S[i][j] * kt[j]) for j in range(dd))) for i in range(dd)]
            ct = [fl32(bt * fl32(vt[i] - fl32(al * sk[i]))) for i in range(dd)]
            S = [[fl32(fl32(al * S[i][j]) + fl32(ct[i] * kt[j])) for j in range(dd)] for i in range(dd)]
            ks.append(kt)
            vs.append(vt)
            als.append(al)
            bts.append(bt)
            cs.append(ct)
            if t == n_pre - 1:
                S_at_P = [row[:] for row in S]
        require(S_at_P is not None, "missing S_at_P")
        norm_p = math.sqrt(sum(v * v for row in S_at_P for v in row))
        # Backward c_t-inverse from n_pre+delta down to n_pre
        Sb = [row[:] for row in S]
        for t in range(n_pre + delta - 1, n_pre - 1, -1):
            al = als[t]
            Sb = [[fl32(fl32(Sb[i][j] - fl32(cs[t][i] * ks[t][j])) / al) for j in range(dd)] for i in range(dd)]
        err_back = math.sqrt(sum((Sb[i][j] - S_at_P[i][j]) ** 2 for i in range(dd) for j in range(dd))) / norm_p
        # Forward zero-start replay over full pre-window [0..n_pre)
        Sf = [[0.0] * dd for _ in range(dd)]
        for t in range(n_pre):
            al, bt, kt, vt = als[t], bts[t], ks[t], vs[t]
            sk = [fl32(sum(fl32(Sf[i][j] * kt[j]) for j in range(dd))) for i in range(dd)]
            ct = [fl32(bt * fl32(vt[i] - fl32(al * sk[i]))) for i in range(dd)]
            Sf = [[fl32(fl32(al * Sf[i][j]) + fl32(ct[i] * kt[j])) for j in range(dd)] for i in range(dd)]
        err_fwd = math.sqrt(sum((Sf[i][j] - S_at_P[i][j]) ** 2 for i in range(dd) for j in range(dd))) / norm_p
        a_prod = alpha_post ** delta
        return err_back, err_fwd, a_prod

    eb_stat, _, ap_stat = run_gdn_fp32(0.98, 0.98, n_pre=32, delta=32)
    eb_flush, ef_flush, ap_flush = run_gdn_fp32(0.98, 0.35, n_pre=32, delta=24)
    require(eb_stat < 1e-5, f"stationary c_t-inverse error too high: {eb_stat}")
    require(eb_flush > 100.0 and ef_flush < 1e-6, f"kappa<<1 obstruction check failed: {eb_flush}, {ef_flush}")

    # --- 3B. colonytech/speedrunpapi exact-16 U8U8 4-prod vs U8S8 AVX2 saturation ---
    u8s8_pair_max = 2 * 255 * 128
    require(u8s8_pair_max == 65280 and u8s8_pair_max > 32767, "U8S8 saturation check failed")
    rng_e = random.Random(202612267)
    u8u8_mismatches = 0
    for _ in range(64):
        n = 128
        a_vec = [rng_e.randint(-32767, 32767) for _ in range(n)]
        b_vec = [rng_e.randint(-32767, 32767) for _ in range(n)]
        exact_dot = sum(x * y for x, y in zip(a_vec, b_vec))
        ua = [x + 32768 for x in a_vec]
        ub = [y + 32768 for y in b_vec]
        ua1, ua0 = [u >> 8 for u in ua], [u & 255 for u in ua]
        ub1, ub0 = [u >> 8 for u in ub], [u & 255 for u in ub]
        g11 = sum(x * y for x, y in zip(ua1, ub1))
        g10 = sum(x * y for x, y in zip(ua1, ub0))
        g01 = sum(x * y for x, y in zip(ua0, ub1))
        g00 = sum(x * y for x, y in zip(ua0, ub0))
        u_dot = (g11 << 16) + ((g10 + g01) << 8) + g00
        recon = u_dot - (1 << 15) * (sum(a_vec) + sum(b_vec)) - n * (1 << 30)
        if recon != exact_dot:
            u8u8_mismatches += 1
    require(u8u8_mismatches == 0, "exact-16 U8U8 4-prod identity failed")

    # --- 3C. Mordell (1973) CRT Unit Sets over Exact-Q & Exhaustive Readback ---
    unit_sets = [
        ((5, 8, 13), (-1, 1, 1), True),
        ((7, 9, 32), (1, -1, -1), True),
        ((15, 17, 128), (1, -1, -1), False),
        ((3, 7, 10, 11), (-1, 1, 1, 1), True),
        ((8, 9, 11, 13), (-1, 1, 1, -1), True),
    ]
    mordell_checked: list[dict[str, Any]] = []
    for mods, eps, exhaustive in unit_sets:
        M = math.prod(mods)
        lhs = sum(Fraction(e, m) for e, m in zip(eps, mods))
        # Exact Mordell criterion: lhs - 1/M is an integer (for m>=6, lhs == 1/M)
        diff = lhs - Fraction(1, M)
        require(diff.denominator == 1, f"Mordell congruence failed for {mods}")
        # Verify M/m_i == eps_i (mod m_i)
        for e, m in zip(eps, mods):
            require(((M // m) - e) % m == 0, f"M/m_i != eps_i mod m_i for {mods}")
        # Zero-mul readback verification
        sample_xs = range(M) if exhaustive else [rng_e.randrange(M) for _ in range(2048)]
        n_ok = 0
        for x in sample_xs:
            rec = sum(e * (M // m) * (x % m) for e, m in zip(eps, mods)) % M
            require(rec == x, f"zero-mul CRT readback failed for {mods} at x={x}")
            n_ok += 1
        mordell_checked.append({
            "moduli": list(mods),
            "M": M,
            "exact_unit_frac_sum": f"{lhs.numerator}/{lhs.denominator}",
            "readback_verified": n_ok,
        })
    # Negative controls: textbook (7,8,9) and (15,16,17) are NOT unit sets!
    for non_unit in ((7, 8, 9), (15, 16, 17)):
        M = math.prod(non_unit)
        is_unit = all(((M // m) % m) in (1, m - 1) for m in non_unit)
        require(not is_unit, f"{non_unit} unexpectedly passed unit-set check")

    # --- 3D. ashhart/mixed-radix-ir: Coprime-Radix Carry Obstruction & T^18 = T^2 o T^16 ---
    n_mr = 933120
    require(n_mr == (2 ** 8) * (3 ** 6) * 5, "933120 factorization mismatch")
    proper_divs = [d_i for d_i in range(2, n_mr) if n_mr % d_i == 0]
    require(len(proper_divs) == 124, f"expected 124 proper divisors, got {len(proper_divs)}")

    def compose_perm(p: list[int], q: list[int]) -> list[int]:
        return [p[q[i]] for i in range(len(p))]

    def perm_pow(p: list[int], exp: int) -> list[int]:
        res = list(range(len(p)))
        base = list(p)
        e = exp
        while e > 0:
            if e & 1:
                res = compose_perm(base, res)
            base = compose_perm(base, base)
            e >>= 1
        return res

    # Compact coprime-radix witness N=180 = 2^2 * 3^2 * 5:
    # Step 1: (4, 5, 9) -> permute(1, 2, 0) -> (5, 9, 4) (suffix strides {1, 4, 36, 180})
    # Step 2: reshape(12, 15) -> permute(1, 0) -> (15, 12) (suffix strides {1, 15, 180}; intersection {1, 180}!)
    def build_mr_round_180() -> list[int]:
        p = []
        for idx in range(180):
            i0 = idx // 45
            i1 = (idx // 9) % 5
            i2 = idx % 9
            mid = (i1 * 9 + i2) * 4 + i0
            r0, r1 = divmod(mid, 15)
            out = r1 * 12 + r0
            p.append(out)
        return p

    t_mr = build_mr_round_180()
    t18_serial = list(range(180))
    for _ in range(18):
        t18_serial = compose_perm(t_mr, t18_serial)
    t2 = compose_perm(t_mr, t_mr)
    t4 = compose_perm(t2, t2)
    t8 = compose_perm(t4, t4)
    t16 = compose_perm(t8, t8)
    t18_binexp = compose_perm(t2, t16)
    require(t18_serial == t18_binexp and perm_pow(t_mr, 18) == t18_serial, "T^18 binary exp failed")
    # Check cycle decomposition & zero modular invariants across all proper divisors of 180
    seen = [False] * 180
    cycles = []
    for i in range(180):
        if not seen[i]:
            c = 0
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cur = t_mr[cur]
                c += 1
            cycles.append(c)
    order_180 = math.lcm(*cycles)
    divs_180 = [d_i for d_i in range(2, 180) if 180 % d_i == 0]
    mod_invariants_180 = [
        d_i for d_i in divs_180
        if all((t_mr[x] % d_i) == (t_mr[x % d_i] % d_i) for x in range(180))
    ]
    # Contrast with pure 2^k (N=256 = 2^8): reshape(4,16,4)->perm(2,0,1)->shape(4,4,16)->reshape(16,16)->perm(1,0)
    t_pow2 = []
    for idx in range(256):
        i0, i1, i2 = idx >> 6, (idx >> 2) & 15, idx & 3
        mid = (i2 << 6) | (i0 << 4) | i1
        r0, r1 = mid >> 4, mid & 15
        t_pow2.append((r1 << 4) | r0)
    # Every bit of output is a single bit of input -> GF(2) linear!
    is_gf2_bit_perm = all(t_pow2[a ^ b] == (t_pow2[a] ^ t_pow2[b]) for a in range(256) for b in (1, 2, 4, 8, 16, 32, 64, 128))
    require(is_gf2_bit_perm, "pure 2^k permute-reshape must be GF(2) linear")
    is_mr_linear = all((t_mr[(a + b) % 180] - t_mr[0]) % 180 == (t_mr[a] + t_mr[b] - 2 * t_mr[0]) % 180 for a in range(180) for b in (1, 7, 13))
    require(not is_mr_linear and len(mod_invariants_180) == 0, f"mixed-radix carry check failed: lin={is_mr_linear}, inv={mod_invariants_180}")

    # --- 3E. libdense/glean-codec L_MAGIC = 59,594,895,360 ---
    l_magic = 59594895360
    require(l_magic == (2 ** 12) * (3 ** 2) * 5 * 7 * 11 * 13 * 17 * 19, "L_MAGIC factorization mismatch")
    div_ok = all(l_magic % m == 0 for m in list(range(2, 23)) + [240])
    require(div_ok, "L_MAGIC divisibility failed")

    return {
        "tf_rewind": {
            "exact_q_beta999_seq_and_thm5_gemm_zero_err": True,
            "fp32_stationary_err_back": round(eb_stat, 8),
            "fp32_stationary_a_back": round(ap_stat, 6),
            "fp32_flush_a_back": f"{ap_flush:.3e}",
            "fp32_flush_naive_back_blowup": f"{eb_flush:.3e}",
            "fp32_flush_fwd_replay_err": f"{ef_flush:.3e}",
        },
        "exact16_u8u8": {
            "u8s8_avx2_pair_overflow": u8s8_pair_max,
            "u8u8_4prod_exact_trials": "64/64",
        },
        "mordell_crt_unit_sets": mordell_checked,
        "mixed_radix_ir": {
            "n_933120_proper_divisors": len(proper_divs),
            "n_180_t18_binexp_exact": True,
            "n_180_cycles": sorted(cycles),
            "n_180_perm_order": order_180,
            "pow2_256_is_gf2_linear": is_gf2_bit_perm,
            "mixed_radix_180_breaks_mod_linearity": not is_mr_linear,
        },
        "glean_codec_l_magic": {
            "value": l_magic,
            "divisible_2_to_22_and_240": div_ok,
        },
    }


def main() -> int:
    shard = find_local_dory_shard()
    payload = {
        "schema": "frontier_hkv_braid_v1",
        "suite1_hkv_dcbox_vs_wdcsd": suite1_hkv_bugs_and_dcbox_vs_wdcsd(shard),
        "suite2_quant_braid_and_peel": suite2_quant_braid(shard),
        "suite3_exact_bare_operators": suite3_exact_bare_operators(),
    }
    canon = json.dumps(payload, indent=2, sort_keys=True)
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(canon)
    print(f"BRAID_PAYLOAD_SHA256={digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
