#!/usr/bin/env python3
"""Track S179 (`EXP-Q73a/b/c` + Amendment-1 `EXP-Q73d`) -- Live RTX 3080 Mechanistic Tomography
of Mid-Stack `LoRA-ES x SiliQuant A_16` on Qwen2.5-1.5B (0 B backprop, < 6.5 GiB, <= 12 min/run).

Locked inputs (verified by SHA-256 before any GPU work):
  - `PREREG_W22_LORA_A16_TOMOGRAPHY.json` (parent, never mutated)
  - `PREREG_W22_LORA_A16_AMEND1.json` (Amendment-1: pre-data errata, gate operationalization, Q73d)
  - `MECHANISM_PREP.md`, CPU prep script + measurements, and all parent pinned anchors.

Arms (identical S175d protocol: r=4 FP32 zero-residual LoRA-ES on q/k/v/o, 4 iters x 6 antithetic
pairs, sigma=0.003, eta=0.002, trust-region + half-step rollback, seeds 1751-1753):
  P1 (A16):   B0_A16, B2_A16_MidStack, B3_A16_EdgeOnly_14L, B4_A16_InvCurvature_28L
  P2 (A16):   B0_A16 parity, C1_A16_InLoop_PIWL_14L, D0a/D0b zero-shot SVD4 residual heal, D1_SVDInit
  P3 (Dense): B0_Dense, A1_Dense_MidStack, then in-place RTN45 -> B0_RTN45, C2_RTN45_Unrot_MidStack
Aggregation (`--aggregate`, pure Python) applies the locked gates and writes STAGE1_VERDICT.json and
STAGE1_REPORT.md. `--cpu-selftest` needs zero torch and is 3x -I bit-identical.

Governance: real cached weights only (WEIGHTS=0 inside expedition/), energy
`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, zero bare asserts, seeded RNG only.
"""
from __future__ import annotations

import argparse
import contextlib
import gc
import hashlib
import math
import os
from pathlib import Path
import random
import sys
import time
from typing import Any, Callable, Sequence

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
S175D_DIR = EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1"
if str(S175D_DIR) not in sys.path:
    sys.path.insert(0, str(S175D_DIR))

import s175d_1p5b_lora_es as s175d  # noqa: E402

torch = s175d.torch
F = s175d.F
_HAS_TORCH = bool(s175d._HAS_TORCH)

HOME_DIR = Path.home()
HF_HUB_CACHE = HOME_DIR / ".cache" / "huggingface" / "hub"
HF_RELEASES_DIR = Path(os.environ.get("ALETHEIA_HF_RELEASES", str(HOME_DIR / "hf-releases")))
SILIQUANT_DIR = s175d.SILIQUANT_15B_DIR
DENSE_DIR = HF_HUB_CACHE / "models--Qwen--Qwen2.5-1.5B" / "snapshots" / "8faed761d45a263340a0528343f099c05c9a4323"
DENSE_SAFETENSORS_SHA256 = "a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796"

PREREG_PATH = TRACK_DIR / "PREREG_W22_LORA_A16_TOMOGRAPHY.json"
AMEND_PATH = TRACK_DIR / "PREREG_W22_LORA_A16_AMEND1.json"
MECH_PATH = TRACK_DIR / "MECHANISM_PREP.md"
CPU_PREP_JSON = TRACK_DIR / "cpu_prep_measurements.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"
PHASE_FILES: dict[str, Path] = {
    "p1": TRACK_DIR / "gpu_phase_p1_a16_q73ab.json",
    "p2": TRACK_DIR / "gpu_phase_p2_a16_q73cd.json",
    "p3": TRACK_DIR / "gpu_phase_p3_dense_q73ac.json",
}

PREREG_SHA256 = "65c0a1a0a7d07b84fa9496bce5e1b1b90e1d470a5d7f4897bc316fb8a0a9cef4"
MECH_SHA256 = "bd322cfb7a09dd5474e65dabedc0a0ee44274e79bf0e962313a73d1da5fbcbc6"
PREREG_ID = "PREREG-W22-LORA-A16-TOMOGRAPHY"
AMEND_ID = "PREREG-W22-LORA-A16-AMEND1"
TRACK_ID = "TRACK-S179"
SCHEMA_PHASE = "aletheia.s179.gpu_phase.v1"
SCHEMA_VERDICT = "aletheia.s179.stage1_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s179.stage1_cpu_selftest.v1"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

SEEDS = (1751, 1752, 1753)
N_LAYERS = 28
MID_LAYERS = tuple(range(10, 24))
EDGE_LAYERS = tuple(range(0, 10)) + tuple(range(24, 28))
PROJS = ("q_proj", "k_proj", "v_proj", "o_proj")
LORA_NAMES_CANON = tuple(f"model.layers.{l}.self_attn.{p}" for l in range(N_LAYERS) for p in PROJS)
NEEDLES_22 = (
    (4, "q_proj"), (4, "k_proj"), (4, "v_proj"), (15, "q_proj"),
    (17, "q_proj"), (17, "k_proj"), (17, "v_proj"), (20, "q_proj"), (20, "k_proj"), (20, "v_proj"),
    (21, "q_proj"), (21, "k_proj"), (21, "v_proj"), (23, "q_proj"), (23, "k_proj"), (23, "v_proj"),
    (24, "q_proj"), (24, "k_proj"), (24, "v_proj"), (25, "q_proj"), (25, "k_proj"), (25, "v_proj"),
)
NEEDLE_COS_THRESHOLD = 0.45
D_PER_LAYER = 38912
ETA_LOCKED = 0.002
NULL_SEED_BASE = 179000
PERM_SEED = 179999
N_PERM = 20000
WALL_CAP_S = 720.0
VRAM_CAP_MIB = 6656.0
IDLE_CAP_MIB = 50
COS_MAX_PARITY_TOL = 2e-3
PARITY_B0_TOL = 0.002
REPLICATION_TOL = 0.005
DECODE_CHUNK = 16384

# Locked gate constants (parent prereg text; Amendment-1 Section B/C operationalization)
Q73A_EXCESS_MIN = 0.015
Q73A_CLOSURE_FRAC = 0.5
Q73A_COS_MIN = 0.05
Q73A_P_MAX = 0.01
Q73A_RHO_MIN = 0.30
Q73A_FALS_FRAC = 0.85
Q73A_FALS_MARGIN = 0.010
Q73A_FALS_COS = 0.02
Q73B_B4_WT2_MAX = 0.055
Q73B_SEED_MARGIN = 0.015
Q73B_WT2_MARGIN = 0.015
Q73B_PURE_DP = 0.010
Q73C_C1_RET_MAX = 0.40
Q73C_C1_ABS_MAX = 0.025
Q73C_FLIP_MAX = 0.05
Q73C_FALS_RET = 0.80
Q73C_PASS_TOL = 0.02
Q73D_ZS_WT2 = -0.002
Q73D_ES_CONF = 0.010
Q73D_ES_FALS = 0.003
Q73D_WT2_CONF = 0.005
Q73D_WT2_FALS = 0.015
B1_SENSITIVITY_STATED = {"mean_gt_nll": 0.4876, "gt_gain": 0.0465, "wt2_drift": 0.0757, "prompt_kl": 0.0497}


class S179Error(ValueError):
    """Fail-closed typed error for Track S179 Stage-1."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S179Error(code, message)


def _require_torch() -> None:
    _require(_HAS_TORCH and torch is not None, "TORCH_REQUIRED", "PyTorch + transformers + pyarrow required")


def _utc_now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def _mean(vals: Sequence[float]) -> float:
    _require(len(vals) >= 1, "EMPTY_MEAN", "mean of empty sequence")
    return sum(float(v) for v in vals) / float(len(vals))


def _read_json(path_obj: Path, label: str) -> tuple[Any, str]:
    raw = s175d.strict_read_bytes_nofollow(path_obj, label)
    return s175d.parse_json_bytes_strict(raw, label), hashlib.sha256(raw).hexdigest()


# =============================================================================
# Locked anchors: parent prereg, Amendment-1, mechanism prep, pinned files
# =============================================================================


def _resolve_anchor_path(rel: str) -> Path:
    _require(isinstance(rel, str) and rel and not rel.startswith("/") and ".." not in rel, "BAD_ANCHOR_PATH", rel)
    if rel.startswith("hf-releases/"):
        return HF_RELEASES_DIR / rel[len("hf-releases/") :]
    return EXPEDITION_DIR / rel


def verify_locked_inputs() -> dict[str, Any]:
    """Verify parent prereg + Amendment-1 + all pinned anchors (with disclosed Amendment-1 errata)."""
    prereg, prereg_sha = _read_json(PREREG_PATH, "prereg")
    _require(prereg_sha == PREREG_SHA256, "PREREG_MUTATED", f"parent prereg sha {prereg_sha}")
    _require(prereg.get("prereg_id") == PREREG_ID, "BAD_PREREG_ID", "prereg_id mismatch")
    _require(prereg.get("status") == "LOCKED_FOR_STAGE1_EXECUTION", "BAD_PREREG_STATUS", "parent not locked")
    mech_sha = s175d.sha256_file_nofollow(MECH_PATH, "mechanism_prep")
    _require(mech_sha == MECH_SHA256, "MECH_PREP_MUTATED", f"mechanism prep sha {mech_sha}")

    amend, amend_sha = _read_json(AMEND_PATH, "amend1")
    _require(amend.get("amendment_id") == AMEND_ID, "BAD_AMEND_ID", "amendment_id mismatch")
    _require(amend.get("status") == "LOCKED_BEFORE_ANY_GPU_EXECUTION", "BAD_AMEND_STATUS", "amendment not locked")
    par = amend.get("parent_preregistration", {})
    _require(par.get("sha256") == PREREG_SHA256 and par.get("mutated_by_this_amendment") is False, "AMEND_PARENT", "bad parent")
    _require(amend.get("parent_mechanism_prep", {}).get("sha256") == MECH_SHA256, "AMEND_MECH", "bad mech pin")
    reg_utc = amend.get("registered_utc")
    _require(isinstance(reg_utc, str) and len(reg_utc) == 20 and reg_utc.endswith("Z"), "AMEND_UTC", "bad registered_utc")

    errata = amend["section_A_pre_data_errata_no_threshold_changes"]["A1_s175d_bench_script_sha_transcription"]
    anchors = prereg.get("pinned_anchors_sha256")
    _require(isinstance(anchors, dict) and len(anchors) == 14, "BAD_ANCHOR_MAP", "expected 14 pinned anchors")
    _require(errata["parent_stated_sha256"] == anchors["s175d_bench_script"]["sha256"], "ERRATA_UNBOUND", "errata mismatch")
    verified: dict[str, str] = {}
    disclosed: dict[str, Any] = {}
    for key in sorted(anchors.keys()):
        ent = anchors[key]
        p_obj = _resolve_anchor_path(ent["path"])
        actual = s175d.sha256_file_nofollow(p_obj, f"anchor:{key}")
        expected = ent["sha256"]
        if key == "s175d_bench_script":
            expected = errata["actual_file_sha256"]
            disclosed[key] = {"parent_stated": ent["sha256"], "verified_actual": actual}
        _require(actual == expected, "ANCHOR_SHA_MISMATCH", f"{key}: expected {expected}, got {actual}")
        verified[key] = actual
    s175d_verdict, _ = _read_json(_resolve_anchor_path(anchors["s175d_stage1_verdict"]["path"]), "s175d_verdict")
    _require(
        s175d_verdict.get("bench_script_sha256") == verified["s175d_bench_script"],
        "S175D_SELF_SHA",
        "S175d verdict bench_script_sha256 does not corroborate actual script sha",
    )
    return {
        "prereg": prereg,
        "prereg_sha256": prereg_sha,
        "amend": amend,
        "amend_sha256": amend_sha,
        "amend_registered_utc": reg_utc,
        "mechanism_prep_sha256": mech_sha,
        "anchors_verified": verified,
        "anchor_errata_disclosed": disclosed,
        "s175d_verdict": s175d_verdict,
    }


def b4_mask_from_prereg(prereg: dict[str, Any]) -> list[float]:
    arms = prereg["hypotheses_and_arms"]["EXP-Q73b_H_SNR_LAMINAR"]["arms"]
    b4 = [a for a in arms if a.get("arm_id") == "B4_A16_InvCurvature_28L"]
    _require(len(b4) == 1, "B4_MISSING", "B4 arm missing")
    mask = [float(v) for v in b4[0]["mask_weights_28L_l2_iso_b1"]]
    _require(len(mask) == N_LAYERS and all(v > 0.0 for v in mask), "B4_MASK_BAD", "bad B4 mask")
    sq = sum(v * v for v in mask)
    _require(abs(sq - 28.0) < 1e-6, "B4_MASK_NORM", f"sum m^2 = {sq}")
    return mask


def pinned_s175d_reference(s175d_verdict: dict[str, Any]) -> dict[str, Any]:
    """Recompute B1/B2 3-seed references directly from the sha-pinned S175d verdict (Amendment A3)."""
    b0 = s175d_verdict["b0_base_1p5b_a16"]
    out: dict[str, Any] = {"b0_gt_nll": float(b0["test_verified_gt_nll"]), "b0_wt2_nll": float(b0["wt2_test_nll"])}
    for tag, arm in (("b1", "B1_LoRA_ES_Uniform_28L"), ("b2", "B2_LoRA_ES_MidStack_P216")):
        runs = {int(r["seed"]): r for r in s175d_verdict["qwen15b_seed_runs"][arm]}
        _require(all(s in runs for s in SEEDS), "S175D_SEEDS", f"{arm} missing seeds")
        gts = [float(runs[s]["test_verified_gt_nll"]) for s in SEEDS]
        wts = [float(runs[s]["wt2_test_nll"]) for s in SEEDS]
        out[tag] = {
            "seed_gt_nll": {str(s): g for s, g in zip(SEEDS, gts)},
            "mean_gt_nll": _mean(gts),
            "gt_gain": out["b0_gt_nll"] - _mean(gts),
            "wt2_drift": _mean(wts) - out["b0_wt2_nll"],
            "prompt_kl": _mean([float(runs[s]["post_prompt_kl_to_b0"]) for s in SEEDS]),
            "mean_pass": _mean([float(runs[s]["test_exact_pass_rate"]) for s in SEEDS]),
        }
    return out


# =============================================================================
# Pure-Python exact operators: A16 lattice, SVD-init algebra, rank statistics
# =============================================================================


def a16_codewords_py() -> list[tuple[int, ...]]:
    """All 2048 extended-Hamming [16,11,4] codewords under the shipped SiliQuant parity checks."""
    out: list[tuple[int, ...]] = []
    for v in range(1 << 16):
        bits = tuple((v >> i) & 1 for i in range(16))
        if s175d.verify_a16_block_int(list(bits)) == 0:
            out.append(bits)
    _require(len(out) == 2048, "A16_CODE_SIZE", f"expected 2048 codewords, got {len(out)}")
    return out


def a16_nearest_point_py(x: Sequence[float], codewords: Sequence[tuple[int, ...]]) -> list[int]:
    """Exact ML nearest point in 2Z^16 + C (exhaustive 2048-codeword soft decode, half-even rounding)."""
    _require(len(x) == 16, "BAD_DECODE_LEN", "16 coordinates required")
    n0 = [2 * round(float(v) / 2.0) for v in x]
    n1 = [1 + 2 * round((float(v) - 1.0) / 2.0) for v in x]
    c0 = [(float(v) - a) ** 2 for v, a in zip(x, n0)]
    dlt = [(float(v) - b) ** 2 - c for v, b, c in zip(x, n1, c0)]
    best_i = 0
    best_c = math.inf
    for i, cw in enumerate(codewords):
        c = sum(d for d, b in zip(dlt, cw) if b == 1)
        if c < best_c:
            best_c = c
            best_i = i
    cw = codewords[best_i]
    return [int(n1[j]) if cw[j] == 1 else int(n0[j]) for j in range(16)]


def _gs_cols_py(cols: list[list[float]]) -> list[list[float]]:
    basis: list[list[float]] = []
    for raw in cols:
        v = list(raw)
        for b in basis:
            dot = sum(a * c for a, c in zip(v, b))
            v = [a - dot * c for a, c in zip(v, b)]
        nrm = math.sqrt(sum(a * a for a in v))
        _require(nrm > 1e-12, "GS_SINGULAR", "dependent column")
        basis.append([a / nrm for a in v])
    return basis


def verify_svd_init_algebra_py(m: int = 9, k: int = 7, r: int = 4) -> dict[str, Any]:
    """Exact SVD-residual init identity: s*(dB(A0+dA) + B0 dA) == U S V^T when dB=0 (Amendment Q73d)."""
    _require(m >= r and k >= r, "BAD_SVD_DIMS", "m,k >= r required")
    rng = random.Random(179311)
    s = 1.0 / math.sqrt(2.0 * float(r))
    u_cols = _gs_cols_py([[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(r)])
    v_cols = _gs_cols_py([[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)])
    sig = [3.0, 2.0, 1.25, 0.5]
    b0 = [[math.sqrt(float(m)) * u_cols[a][i] for a in range(r)] for i in range(m)]
    a0 = [[math.sqrt(float(k)) * v_cols[a][j] for j in range(k)] for a in range(r)]
    da = [[sig[a] * v_cols[a][j] / (s * math.sqrt(float(m))) for j in range(k)] for a in range(r)]
    err = 0.0
    for i in range(m):
        for j in range(k):
            dw = s * sum(b0[i][a] * da[a][j] for a in range(r))
            tgt = sum(u_cols[a][i] * sig[a] * v_cols[a][j] for a in range(r))
            err = max(err, abs(dw - tgt))
    a0_orth = max(
        abs(sum(a0[a][j] * a0[b][j] for j in range(k)) - (float(k) if a == b else 0.0)) for a in range(r) for b in range(r)
    )
    b0_orth = max(
        abs(sum(b0[i][a] * b0[i][b] for i in range(m)) - (float(m) if a == b else 0.0)) for a in range(r) for b in range(r)
    )
    _require(err < 1e-12 and a0_orth < 1e-9 and b0_orth < 1e-9, "SVD_INIT_ALGEBRA", f"err={err}")
    return {"max_abs_err_lt_1e-12": err < 1e-12, "a0_orth_ok": a0_orth < 1e-9, "b0_orth_ok": b0_orth < 1e-9}


def _avg_ranks(vals: Sequence[float]) -> list[float]:
    order = sorted(range(len(vals)), key=lambda i: (vals[i], i))
    ranks = [0.0] * len(vals)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for t in range(i, j + 1):
            ranks[order[t]] = avg
        i = j + 1
    return ranks


def spearman_rho(xs: Sequence[float], ys: Sequence[float]) -> float:
    _require(len(xs) == len(ys) and len(xs) >= 3, "BAD_SPEARMAN_N", "need >= 3 paired values")
    rx = _avg_ranks([float(v) for v in xs])
    ry = _avg_ranks([float(v) for v in ys])
    mx = _mean(rx)
    my = _mean(ry)
    sxy = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    sxx = sum((a - mx) ** 2 for a in rx)
    syy = sum((b - my) ** 2 for b in ry)
    if sxx <= 0.0 or syy <= 0.0:
        return 0.0
    return sxy / math.sqrt(sxx * syy)


def mc_signflip_p_1sided(diffs: Sequence[float], *, n_perm: int = N_PERM, seed: int = PERM_SEED) -> float:
    """Seeded Monte-Carlo one-sided (upper tail) paired sign-flip p = (extreme+1)/(n_perm+1)."""
    _require(len(diffs) >= 4 and n_perm >= 100, "BAD_PERM_ARGS", "need >= 4 diffs and >= 100 perms")
    vals = [float(d) for d in diffs]
    obs = sum(vals)
    rng = random.Random(seed)
    extreme = 0
    for _ in range(n_perm):
        s = 0.0
        for v in vals:
            s += v if rng.getrandbits(1) == 0 else -v
        if s >= obs - 1e-15:
            extreme += 1
    return (extreme + 1) / float(n_perm + 1)


# =============================================================================
# Locked gate adjudication (pure Python, strictly programmatic Law-4)
# =============================================================================


def _tri(confirmed: bool, falsified: bool) -> str:
    if confirmed and falsified:
        return "INCONCLUSIVE_CONTRADICTORY"
    if confirmed:
        return "CONFIRMED"
    if falsified:
        return "FALSIFIED"
    return "INCONCLUSIVE"


def gate_q73a(m: dict[str, Any]) -> dict[str, Any]:
    gain_b2 = float(m["gain_b2"])
    gain_a1 = float(m["gain_a1"])
    gap = max(0.0, float(m["gt_b0_a16"]) - float(m["gt_b0_dense"]))
    excess = gain_b2 - gain_a1
    cond_excess = excess >= Q73A_EXCESS_MIN
    cond_closure = excess >= Q73A_CLOSURE_FRAC * gap
    cond_cos = float(m["cos_mean_b2"]) >= Q73A_COS_MIN
    cond_p = float(m["p_perm_b2"]) < Q73A_P_MAX
    cond_rho = float(m["rho_b2"]) >= Q73A_RHO_MIN
    confirmed = cond_excess and cond_closure and cond_cos and cond_p and cond_rho
    a1_matches = (gain_a1 >= Q73A_FALS_FRAC * gain_b2) or (gain_a1 > gain_b2 - Q73A_FALS_MARGIN)
    cos_null = float(m["cos_mean_b2"]) < Q73A_FALS_COS
    falsified = a1_matches and cos_null
    return {
        "verdict": _tri(confirmed, falsified),
        "excess_gain_b2_minus_a1": excess,
        "gt_gap_b0_a16_minus_b0_dense_clamped": gap,
        "closure_frac": (excess / gap) if gap > 0.0 else None,
        "cond_excess_ge_0p015": cond_excess,
        "cond_closure_ge_50pct": cond_closure,
        "cond_cos_ge_0p05": cond_cos,
        "cond_p_perm_lt_0p01": cond_p,
        "cond_rho_ge_0p30": cond_rho,
        "fals_a1_ge_85pct_or_within_0p010": a1_matches,
        "fals_cos_lt_0p02": cos_null,
    }


def _gate_q73b_one(m: dict[str, Any], b1_gain: float, b1_drift: float) -> dict[str, Any]:
    gt2 = [float(v) for v in m["seed_gt_b2"]]
    gt3 = [float(v) for v in m["seed_gt_b3"]]
    _require(len(gt2) == len(gt3) == len(SEEDS), "Q73B_SEEDS", "3 seeds required")
    per_seed = [b - a for a, b in zip(gt2, gt3)]
    strict_3of3 = all(d >= Q73B_SEED_MARGIN for d in per_seed)
    wt2_b3_gt = float(m["wt2_b3"]) > float(m["wt2_b2"]) + Q73B_WT2_MARGIN
    b4_wt2_ok = float(m["drift_b4"]) <= Q73B_B4_WT2_MAX
    b4_gain_ok = float(m["gain_b4"]) > b1_gain
    snr = b4_wt2_ok and b4_gain_ok and strict_3of3 and wt2_b3_gt
    pure_dp = abs(float(m["gain_b2"]) - float(m["gain_b3"])) < Q73B_PURE_DP and float(m["gain_b3"]) > b1_gain
    fals_b3 = (
        float(m["gt_b3"]) <= float(m["gt_b2"])
        and float(m["pass_b3"]) >= float(m["pass_b2"])
        and float(m["drift_b3"]) <= float(m["drift_b2"])
    )
    fals_b4 = float(m["gain_b4"]) < b1_gain and float(m["drift_b4"]) > b1_drift
    falsified = fals_b3 or fals_b4
    if snr and falsified:
        summary = "INCONCLUSIVE_CONTRADICTORY"
    elif falsified:
        summary = "FALSIFIED"
    elif snr:
        summary = "SNR_COMPONENT_CONFIRMED"
    elif pure_dp:
        summary = "PURE_DP"
    else:
        summary = "INCONCLUSIVE"
    return {
        "verdict": summary,
        "b1_gain_used": b1_gain,
        "b1_drift_used": b1_drift,
        "per_seed_gt_b3_minus_b2": per_seed,
        "diag_mean_gt_b3_minus_b2": _mean(per_seed),
        "snr_b4_wt2_drift_le_0p055": b4_wt2_ok,
        "snr_b4_gain_gt_b1": b4_gain_ok,
        "snr_b2_beats_b3_3of3_ge_0p015_strict": strict_3of3,
        "snr_wt2_b3_gt_wt2_b2_plus_0p015": wt2_b3_gt,
        "kg_snr_component": snr,
        "kg_pure_dp": pure_dp,
        "fals_b3_ge_b2_gt_and_pass_with_le_drift": fals_b3,
        "fals_b4_worse_gt_and_higher_drift_than_b1": fals_b4,
        "kg_falsified": falsified,
    }


def gate_q73b(m: dict[str, Any]) -> dict[str, Any]:
    prim = _gate_q73b_one(m, float(m["b1_primary_gain"]), float(m["b1_primary_drift"]))
    sens = _gate_q73b_one(m, float(m["b1_sensitivity_gain"]), float(m["b1_sensitivity_drift"]))
    return {
        "verdict": prim["verdict"],
        "reading_sensitive": prim["verdict"] != sens["verdict"],
        "primary_b1_from_pinned_verdict": prim,
        "sensitivity_b1_parent_stated": sens,
    }


def gate_q73c(m: dict[str, Any]) -> dict[str, Any]:
    gain_b2 = float(m["gain_b2"])
    gain_c1 = float(m["gain_c1"])
    ret = (gain_c1 / gain_b2) if gain_b2 > 1e-12 else None
    stall = (gain_c1 <= Q73C_C1_RET_MAX * gain_b2) or (gain_c1 <= Q73C_C1_ABS_MAX)
    flips_low = float(m["flip_frac_c1"]) < Q73C_FLIP_MAX
    vor_conf = stall and flips_low
    vor_fals = gain_c1 >= Q73C_FALS_RET * gain_b2 and float(m["pass_c1"]) >= float(m["pass_b2"]) - Q73C_PASS_TOL
    b0_better = float(m["wt2_b0_a16"]) < float(m["wt2_b0_rtn"]) and float(m["gt_b0_a16"]) < float(m["gt_b0_rtn"])
    b2_better = float(m["gt_b2"]) < float(m["gt_c2"]) or (
        float(m["pass_b2"]) > float(m["pass_c2"]) and float(m["wt2_b2"]) < float(m["wt2_c2"])
    )
    bh4_conf = b0_better and b2_better
    bh4_fals = (
        float(m["gt_c2"]) < float(m["gt_b2"])
        and float(m["pass_c2"]) > float(m["pass_b2"])
        and float(m["wt2_c2"]) < float(m["wt2_b2"])
    )
    return {
        "voronoi_verdict": _tri(vor_conf, vor_fals),
        "blockh4_verdict": _tri(bh4_conf, bh4_fals),
        "c1_retention_of_b2_gain": ret,
        "vor_c1_le_40pct_or_le_0p025": stall,
        "vor_flip_frac_lt_5pct": flips_low,
        "vor_fals_c1_ge_80pct_with_comparable_pass": vor_fals,
        "bh4_b0_a16_beats_b0_rtn45_wt2_and_gt": b0_better,
        "bh4_b2_beats_c2": b2_better,
        "bh4_fals_c2_beats_b2_gt_pass_wt2": bh4_fals,
    }


def gate_q73d(m: dict[str, Any]) -> dict[str, Any]:
    def _zs(d_wt2: float, d_gt: float) -> str:
        return _tri(d_wt2 <= Q73D_ZS_WT2 and d_gt <= 0.0, d_wt2 >= 0.0 and d_gt >= 0.0)

    d0a = _zs(float(m["d0a_wt2_delta"]), float(m["d0a_gt_delta"]))
    d0b = _zs(float(m["d0b_wt2_delta"]), float(m["d0b_gt_delta"]))
    gt1 = [float(v) for v in m["seed_gt_d1"]]
    gt2 = [float(v) for v in m["seed_gt_b2"]]
    mean_d1 = _mean(gt1)
    mean_b2 = _mean(gt2)
    wt2_d = float(m["wt2_d1"]) - float(m["wt2_b2"])
    es_conf = (
        mean_d1 <= mean_b2 - Q73D_ES_CONF and all(a < b for a, b in zip(gt1, gt2)) and wt2_d <= Q73D_WT2_CONF
    )
    es_fals = mean_d1 > mean_b2 - Q73D_ES_FALS or wt2_d > Q73D_WT2_FALS
    zs_gain = -float(m["d0a_gt_delta"])
    return {
        "zs_heal_verdict_d0a": d0a,
        "zs_heal_verdict_d0b_reported": d0b,
        "es_verdict": _tri(es_conf, es_fals),
        "mean_gt_d1_minus_b2": mean_d1 - mean_b2,
        "seeds_d1_better": sum(1 for a, b in zip(gt1, gt2) if a < b),
        "wt2_d1_minus_b2": wt2_d,
        "diag_additivity_ratio": ((mean_b2 - mean_d1) / zs_gain) if zs_gain > 0.0 else None,
    }


def decision_matrix(q73a: str, q73b: str, q73c_vor: str) -> str:
    b_conf = q73b == "SNR_COMPONENT_CONFIRMED"
    if q73a == "CONFIRMED" and b_conf:
        return "MECHANISM_HYBRID_QERR_PLUS_LAMINAR"
    if q73a == "CONFIRMED":
        return "MECHANISM_H_QERR_PRIMARY"
    if q73a == "FALSIFIED" and b_conf and q73c_vor == "CONFIRMED":
        return "MECHANISM_H_SNR_LAMINAR_PRIMARY"
    return "NO_PREREGISTERED_MECHANISM_OUTCOME_MATCHED"


# =============================================================================
# Pure-Python CPU self-test (zero torch; 3x -I bit-identical)
# =============================================================================


def run_cpu_selftest() -> dict[str, Any]:
    locked = verify_locked_inputs()
    prereg = locked["prereg"]
    mask = b4_mask_from_prereg(prereg)
    mid_energy = sum(mask[l] ** 2 for l in MID_LAYERS) / 28.0
    _require(abs(mid_energy - 0.6635) < 5e-4, "B4_MID_ENERGY", f"{mid_energy}")
    ref = pinned_s175d_reference(locked["s175d_verdict"])
    _require(abs(ref["b2"]["mean_gt_nll"] - 0.4753) < 5e-4, "S175D_B2_REF", str(ref["b2"]["mean_gt_nll"]))

    # d/P identities
    d_mid = len(MID_LAYERS) * D_PER_LAYER
    d_all = N_LAYERS * D_PER_LAYER
    _require(d_mid == 544768 and d_all == 1089536 and len(EDGE_LAYERS) * D_PER_LAYER == d_mid, "D_SUBSPACE", "bad d")
    _require(
        Fraction_eq(d_all, 6, 181589, 3) and Fraction_eq(d_mid, 6, 90794, 3),
        "DP_FRACTION",
        "d/P fraction mismatch",
    )

    # Needle set parity vs pinned CPU prep (cos_max_r4 >= 0.45)
    prep, _ = _read_json(CPU_PREP_JSON, "cpu_prep")
    pl = prep["siliquant_a16_residual_tomography"]["per_layer_attn"]
    found = tuple(
        (int(d["layer"]), p)
        for d in pl
        for p in PROJS
        if float(d["projs"][p]["cos_max_r4"]) >= NEEDLE_COS_THRESHOLD
    )
    _require(tuple(sorted(found)) == tuple(sorted(NEEDLES_22)), "NEEDLE_SET", f"{found}")
    n_mid = sum(1 for l, _p in NEEDLES_22 if l in MID_LAYERS)
    _require(n_mid == 13, "NEEDLE_MID_COUNT", str(n_mid))

    # A16 lattice: code size, decoder correctness and packing-radius recovery
    cws = a16_codewords_py()
    rng = random.Random(179501)
    recovered = 0
    for _ in range(64):
        cw = cws[rng.randrange(len(cws))]
        y = [int(c) + 2 * rng.randint(-4, 4) for c in cw]
        noise = [rng.gauss(0.0, 1.0) for _ in range(16)]
        nn_ = math.sqrt(sum(v * v for v in noise))
        rad = 0.95 * rng.random()
        x = [a + rad * b / nn_ for a, b in zip(y, noise)]
        if a16_nearest_point_py(x, cws) == y:
            recovered += 1
    _require(recovered == 64, "A16_DECODE_RADIUS", f"recovered {recovered}/64")
    off = a16_nearest_point_py([0.4] * 15 + [0.9], cws)
    _require(s175d.verify_a16_block_int(off) == 0, "A16_DECODE_LATTICE", "decoded point not in lattice")

    svd_alg = verify_svd_init_algebra_py()

    # Rank statistics and permutation tests
    rho_pos = spearman_rho([1.0, 2.0, 3.0, 4.0, 5.0], [2.0, 4.0, 6.0, 8.0, 11.0])
    rho_neg = spearman_rho([1.0, 2.0, 3.0, 4.0], [4.0, 3.0, 2.0, 1.0])
    rho_tie = spearman_rho([1.0, 1.0, 2.0, 3.0], [1.0, 2.0, 3.0, 4.0])
    _require(rho_pos == 1.0 and rho_neg == -1.0 and abs(rho_tie - 0.9486832980505138) < 1e-12, "SPEARMAN", "bad rho")
    p_strong = mc_signflip_p_1sided([0.1] * 20, n_perm=2000, seed=PERM_SEED)
    p_null = mc_signflip_p_1sided([0.1, -0.1] * 10, n_perm=2000, seed=PERM_SEED)
    _require(p_strong < 0.01 and p_null > 0.3, "SIGNFLIP", f"p_strong={p_strong} p_null={p_null}")

    # Gate negative/positive controls (synthetic inputs, explicitly labeled synthetic)
    syn_a = {"gain_b2": 0.06, "gain_a1": 0.02, "gt_b0_a16": 0.53, "gt_b0_dense": 0.50,
             "cos_mean_b2": 0.08, "p_perm_b2": 0.001, "rho_b2": 0.5}
    _require(gate_q73a(syn_a)["verdict"] == "CONFIRMED", "GATE_A_POS", "synthetic confirm failed")
    syn_a2 = dict(syn_a, gain_a1=0.058, cos_mean_b2=0.001, p_perm_b2=0.4, rho_b2=0.0)
    _require(gate_q73a(syn_a2)["verdict"] == "FALSIFIED", "GATE_A_NEG", "synthetic falsify failed")
    _require(gate_q73a(dict(syn_a, rho_b2=0.29))["verdict"] == "INCONCLUSIVE", "GATE_A_EDGE", "rho edge")
    syn_b = {"seed_gt_b2": [0.47, 0.48, 0.47], "seed_gt_b3": [0.50, 0.50, 0.49], "gt_b2": 0.4733, "gt_b3": 0.4967,
             "pass_b2": 0.09, "pass_b3": 0.07, "wt2_b2": 2.67, "wt2_b3": 2.70, "drift_b2": 0.03, "drift_b3": 0.06,
             "gain_b2": 0.06, "gain_b3": 0.037, "gain_b4": 0.05, "drift_b4": 0.05,
             "b1_primary_gain": 0.0372, "b1_primary_drift": 0.0768,
             "b1_sensitivity_gain": 0.0465, "b1_sensitivity_drift": 0.0757}
    gb = gate_q73b(syn_b)
    _require(gb["verdict"] == "SNR_COMPONENT_CONFIRMED" and gb["reading_sensitive"] is False, "GATE_B_POS", str(gb["verdict"]))
    gb2 = gate_q73b(dict(syn_b, seed_gt_b3=[0.50, 0.49, 0.49]))
    _require(gb2["verdict"] != "SNR_COMPONENT_CONFIRMED", "GATE_B_STRICT", "strict 3/3 not enforced")
    gb3 = gate_q73b(dict(syn_b, gain_b4=0.040))
    _require(gb3["reading_sensitive"] is True, "GATE_B_SENS", "sensitivity reading not detected")
    syn_c = {"gain_b2": 0.06, "gain_c1": 0.01, "flip_frac_c1": 0.001, "pass_c1": 0.07, "pass_b2": 0.09,
             "wt2_b0_a16": 2.64, "wt2_b0_rtn": 2.70, "gt_b0_a16": 0.53, "gt_b0_rtn": 0.56,
             "gt_b2": 0.47, "gt_c2": 0.50, "pass_c2": 0.06, "wt2_b2": 2.67, "wt2_c2": 2.74}
    gc_ = gate_q73c(syn_c)
    _require(gc_["voronoi_verdict"] == "CONFIRMED" and gc_["blockh4_verdict"] == "CONFIRMED", "GATE_C_POS", "c")
    gc2 = gate_q73c(dict(syn_c, gain_c1=0.055, pass_c1=0.09, gt_c2=0.46, pass_c2=0.10, wt2_c2=2.60))
    _require(gc2["voronoi_verdict"] == "FALSIFIED" and gc2["blockh4_verdict"] == "FALSIFIED", "GATE_C_NEG", "c2")
    syn_d = {"d0a_wt2_delta": -0.004, "d0a_gt_delta": -0.001, "d0b_wt2_delta": 0.001, "d0b_gt_delta": 0.002,
             "seed_gt_d1": [0.45, 0.46, 0.45], "seed_gt_b2": [0.47, 0.48, 0.47], "wt2_d1": 2.66, "wt2_b2": 2.67}
    gd = gate_q73d(syn_d)
    _require(gd["zs_heal_verdict_d0a"] == "CONFIRMED" and gd["zs_heal_verdict_d0b_reported"] == "FALSIFIED", "GATE_D_ZS", "d")
    _require(gd["es_verdict"] == "CONFIRMED", "GATE_D_ES_POS", "d es")
    gd2 = gate_q73d(dict(syn_d, seed_gt_d1=[0.469, 0.479, 0.469]))
    _require(gd2["es_verdict"] == "FALSIFIED", "GATE_D_ES_NEG", "d es neg")
    _require(decision_matrix("CONFIRMED", "SNR_COMPONENT_CONFIRMED", "INCONCLUSIVE") == "MECHANISM_HYBRID_QERR_PLUS_LAMINAR", "DM1", "")
    _require(decision_matrix("FALSIFIED", "SNR_COMPONENT_CONFIRMED", "CONFIRMED") == "MECHANISM_H_SNR_LAMINAR_PRIMARY", "DM2", "")
    _require(decision_matrix("INCONCLUSIVE", "PURE_DP", "FALSIFIED") == "NO_PREREGISTERED_MECHANISM_OUTCOME_MATCHED", "DM3", "")

    return {
        "schema": SCHEMA_SELFTEST,
        "status": "PASS",
        "track_id": TRACK_ID,
        "prereg_sha256": locked["prereg_sha256"],
        "amend1_sha256": locked["amend_sha256"],
        "amend1_registered_utc": locked["amend_registered_utc"],
        "mechanism_prep_sha256": locked["mechanism_prep_sha256"],
        "anchors_verified": locked["anchors_verified"],
        "anchor_errata_disclosed": locked["anchor_errata_disclosed"],
        "b4_mask_sum_sq": round(sum(v * v for v in mask), 9),
        "b4_mask_mid_energy_frac": round(mid_energy, 6),
        "d_subspace": {"b2_b3_14L": d_mid, "b1_b4_28L": d_all, "d_per_layer": D_PER_LAYER},
        "s175d_pinned_reference": ref,
        "needles": {"n_total": len(NEEDLES_22), "n_inside_L10_23": n_mid, "threshold_cos_max_r4": NEEDLE_COS_THRESHOLD},
        "a16_lattice": {"n_codewords": len(cws), "packing_radius_recoveries": recovered, "decoder": "exhaustive_2048_soft"},
        "svd_init_algebra": svd_alg,
        "spearman_controls": {"pos": rho_pos, "neg": rho_neg, "tie": round(rho_tie, 12)},
        "signflip_controls": {"p_strong": p_strong, "p_null": p_null},
        "gate_controls": "PASS",
    }


def Fraction_eq(d: int, p: int, whole: int, den: int) -> bool:
    """Exact rational check d/p == whole + r/den (where r = d % p in 1..p-1 or 2/3)."""
    from fractions import Fraction

    rem = d % p
    return Fraction(d, p) == Fraction(whole) + Fraction(rem, p) and Fraction(rem, p).denominator == den


# =============================================================================
# GPU helpers (torch only)
# =============================================================================


def _gpu_mem_used_mib() -> int:
    try:
        return int(s175d._query_gpu_vram()["memory_used_mib"])
    except (OSError, ValueError, IndexError):
        return -1


def _sq_module() -> Any:
    if str(SILIQUANT_DIR) not in sys.path:
        sys.path.insert(0, str(SILIQUANT_DIR))
    import modeling_siliquant  # noqa: E402

    return modeling_siliquant


class ResidualProvider:
    """On-demand exact FP32 W_BF16, W_A16 and residuals E_l read from cached safetensors (no copies stored)."""

    def __init__(self, device: Any, stack: contextlib.ExitStack) -> None:
        from safetensors import safe_open

        self.device = device
        self.sq = _sq_module()
        self.f_fp = stack.enter_context(safe_open(str(DENSE_DIR / "model.safetensors"), framework="pt", device="cpu"))
        self.f_sq = stack.enter_context(safe_open(str(SILIQUANT_DIR / "model.safetensors"), framework="pt", device="cpu"))
        cfg, _ = _read_json(SILIQUANT_DIR / "config.json", "sq_config")
        self.layer_map: dict[str, Any] = cfg["siliquant_layer_map"]
        _require(len(self.layer_map) == 196, "SQ_LAYER_MAP", "expected 196 quantized layers")
        self.syn_errors = 0

    def w_bf16(self, name: str) -> Any:
        return self.f_fp.get_tensor(f"{name}.weight").to(device=self.device, dtype=torch.float32)

    def w_a16(self, name: str) -> Any:
        meta = self.layer_map[name]
        n_ov = int(meta.get("n_overflow", 0))

        def _g(suffix: str) -> Any:
            return self.f_sq.get_tensor(f"{name}.{suffix}").to(self.device)

        wq, syn = self.sq.dequantize_a16_weight(
            _g("qquot"),
            _g("qham11"),
            _g("scales_fp16_bits"),
            out_features=int(meta["out_features"]),
            in_features=int(meta["in_features"]),
            group_size=int(meta["group_size"]),
            rotation=str(meta["rotation"]),
            k_bits=int(meta["k_bits"]),
            qov_rowptr=_g("qov_rowptr") if n_ov > 0 else None,
            qov_col=_g("qov_col") if n_ov > 0 else None,
            qov_val=_g("qov_val") if n_ov > 0 else None,
            colscale_fp32_bits=_g("colscale_fp32_bits") if meta.get("has_colscale") else None,
            perm_in=_g("perm_in") if meta.get("has_perm_in") else None,
            verify_syndrome=True,
            target_dtype=torch.float32,
        )
        self.syn_errors += int(syn)
        _require(int(syn) == 0, "E_PROVIDER_SYNDROME", name)
        return wq

    def e_a16(self, name: str) -> Any:
        return self.w_bf16(name) - self.w_a16(name)

    def e_rtn45(self, name: str) -> Any:
        w = self.w_bf16(name)
        return w - _quantize_rtn_symmetric_torch(w, qmax=11, group_size=128)


def _quantize_rtn_symmetric_torch(w_f32: Any, qmax: int, group_size: int = 128) -> Any:
    """Verbatim of `_quantize_rtn_symmetric` in the pinned S179 CPU prep script (sha e28b09e2...)."""
    xg = w_f32.reshape(-1, group_size)
    amax = xg.abs().amax(dim=1).clamp_min(1e-30)
    scale = (amax / float(qmax)).to(torch.float16).to(torch.float32).clamp_min(1e-30)
    q = torch.clamp(torch.round(xg / scale.unsqueeze(1)), -float(qmax), float(qmax))
    return (q * scale.unsqueeze(1)).reshape(w_f32.shape)


def svd4_of(e: Any) -> dict[str, Any]:
    """Top-4 singular triplets of E via the symmetric Gram matrix (FP32, exact cos_max_r4 bookkeeping)."""
    m_r, k_c = int(e.shape[0]), int(e.shape[1])
    if m_r <= k_c:
        g = e @ e.T
        ev, vec = torch.linalg.eigh(g)
        u4 = vec[:, -4:].flip(1).contiguous()
        s4 = ev[-4:].flip(0).clamp_min(0.0).sqrt()
        v4 = (e.T @ u4) / s4.clamp_min(1e-30).unsqueeze(0)
    else:
        g = e.T @ e
        ev, vec = torch.linalg.eigh(g)
        v4 = vec[:, -4:].flip(1).contiguous()
        s4 = ev[-4:].flip(0).clamp_min(0.0).sqrt()
        u4 = (e @ v4) / s4.clamp_min(1e-30).unsqueeze(0)
    e2 = float((e * e).sum().item())
    top4 = float((s4 * s4).sum().item())
    return {
        "u4": u4.contiguous(),
        "s4": s4.contiguous(),
        "v4": v4.contiguous(),
        "e_fro2": e2,
        "cos_max_r4": math.sqrt(min(1.0, top4 / max(e2, 1e-30))),
        "sigma4": [float(v) for v in s4.cpu().tolist()],
    }


def lora_dw(bundle: dict[str, Any], name: str) -> Any:
    a0 = bundle["a0_map"][name]
    b0 = bundle["b0_map"][name]
    da = bundle["da_map"][name]
    db = bundle["db_map"][name]
    return s175d.LORA_SCALE * (db @ (a0 + da) + b0 @ da)


def tomography_matrix(dw: Any, e: Any, gidx: int, svd: dict[str, Any] | None, device: Any) -> dict[str, Any]:
    dw_n2 = float((dw * dw).sum().item())
    e_n2 = float((e * e).sum().item())
    dot = float((dw * e).sum().item())
    gen = torch.Generator(device=device)
    gen.manual_seed(NULL_SEED_BASE + int(gidx))
    r_null = torch.randn(tuple(dw.shape), generator=gen, device=device, dtype=torch.float32)
    r_n2 = float((r_null * r_null).sum().item())
    dot_null = float((dw * r_null).sum().item())
    del r_null
    resid = e - dw
    heal = (e_n2 - float((resid * resid).sum().item())) / max(e_n2, 1e-30)
    del resid
    zero_dw = dw_n2 <= 0.0
    rec: dict[str, Any] = {
        "global_lora_index": int(gidx),
        "dw_fro": math.sqrt(dw_n2),
        "e_fro": math.sqrt(e_n2),
        "cos_dw_e": 0.0 if zero_dw else dot / math.sqrt(dw_n2 * e_n2),
        "cos_dw_null": 0.0 if zero_dw else dot_null / math.sqrt(dw_n2 * r_n2),
        "residual_healing_frac": heal,
        "zero_dw": zero_dw,
    }
    if svd is not None:
        c = svd["u4"].T @ dw @ svd["v4"]
        diag2 = float((torch.diagonal(c) ** 2).sum().item())
        full2 = float((c * c).sum().item())
        rec["proj4_frac"] = 0.0 if zero_dw else math.sqrt(diag2 / dw_n2)
        rec["proj16_two_sided_frac"] = 0.0 if zero_dw else math.sqrt(full2 / dw_n2)
        rec["cos_max_r4"] = svd["cos_max_r4"]
    return rec


def _a16_lattice_tools(device: Any) -> dict[str, Any]:
    cws = a16_codewords_py()
    sq = _sq_module()
    return {
        "cw": torch.tensor(cws, dtype=torch.float32, device=device),
        "h4": sq._sylvester_hadamard_f32(4, device),
        "sq": sq,
    }


def a16_nearest_torch(x: Any, tools: dict[str, Any]) -> Any:
    """Exact exhaustive soft decode onto 2Z^16 + C for x [N, 16] FP32 -> int32 lattice points."""
    n0 = 2.0 * torch.round(x * 0.5)
    n1 = 1.0 + 2.0 * torch.round((x - 1.0) * 0.5)
    dlt = (x - n1) ** 2 - (x - n0) ** 2
    cw = tools["cw"]
    idx_parts: list[Any] = []
    for c0 in range(0, int(x.shape[0]), DECODE_CHUNK):
        c1 = min(c0 + DECODE_CHUNK, int(x.shape[0]))
        idx_parts.append(torch.argmin(dlt[c0:c1] @ cw.T, dim=1))
    idx = torch.cat(idx_parts, dim=0)
    bits = cw.index_select(0, idx) > 0.5
    return torch.where(bits, n1, n0).to(torch.int32)


def _lat_meta(mod: Any) -> dict[str, Any]:
    _require(str(mod.rotation) == "block_h4", "LAT_ROT", "block_h4 rotation required")
    sc = mod.scales_fp16_bits.view(torch.float16).to(torch.float32)
    _require(bool(torch.isfinite(sc).all().item()) and bool((sc != 0).all().item()), "LAT_SCALE", "zero/nonfinite scale")
    meta: dict[str, Any] = {"m": int(mod.out_features), "k": int(mod.in_features), "g": int(mod.group_size), "scales": sc}
    meta["cs"] = mod.colscale_fp32_bits.view(torch.float32) if mod.colscale_fp32_bits is not None else None
    if mod.perm_in is not None:
        p = mod.perm_in.to(torch.long)
        inv = torch.empty_like(p)
        inv[p] = torch.arange(p.numel(), device=p.device, dtype=torch.long)
        meta["perm"] = p
        meta["inv_perm"] = inv
    else:
        meta["perm"] = None
        meta["inv_perm"] = None
    return meta


def y_to_w(y: Any, meta: dict[str, Any], h4: Any) -> Any:
    """Bit-exact replica of `dequantize_a16_weight` post-unpack (verified against module dequant)."""
    m_r, k_c, g = meta["m"], meta["k"], meta["g"]
    wq = (y.to(torch.float32).reshape(-1, g) * meta["scales"].reshape(-1, 1)).reshape(m_r, k_c)
    wq = (wq.reshape(m_r, -1, 4) @ h4.T).reshape(m_r, k_c)
    if meta["cs"] is not None:
        wq = wq / meta["cs"].unsqueeze(0)
    if meta["inv_perm"] is not None:
        wq = wq.index_select(1, meta["inv_perm"])
    return wq


def w_to_x(w: Any, meta: dict[str, Any], h4: Any) -> Any:
    m_r, k_c, g = meta["m"], meta["k"], meta["g"]
    wp = w.index_select(1, meta["perm"]) if meta["perm"] is not None else w
    if meta["cs"] is not None:
        wp = wp * meta["cs"].unsqueeze(0)
    w0 = (wp.reshape(m_r, -1, 4) @ h4).reshape(m_r, k_c)
    return (w0.reshape(-1, g) / meta["scales"].reshape(-1, 1)).reshape(m_r, k_c)


def _module_y_int(mod: Any, sq: Any) -> Any:
    y, syn = sq.unpack_a16_integers(
        mod.qquot,
        mod.qham11,
        out_features=mod.out_features,
        in_features=mod.in_features,
        k_bits=mod.k_bits,
        qov_rowptr=mod.qov_rowptr,
        qov_col=mod.qov_col,
        qov_val=mod.qov_val,
        verify_syndrome=True,
    )
    _require(int(syn) == 0, "Y_SYNDROME", "shipped y_int syndrome error")
    return y


class PiwlState:
    """C1 in-loop discrete A16 lattice commit with persistent error-feedback accumulator EF_l."""

    def __init__(self, mod_map: dict[str, Any], names: Sequence[str], tools: dict[str, Any], device: Any) -> None:
        self.mod_map = mod_map
        self.names = list(names)
        self.tools = tools
        self.device = device
        self.meta = {n: _lat_meta(mod_map[n]) for n in self.names}
        self.y_cur: dict[str, Any] = {}
        self.ef: dict[str, Any] = {}
        for n in self.names:
            y = _module_y_int(mod_map[n], tools["sq"])
            self.y_cur[n] = y.to(torch.int32)
            self.ef[n] = torch.zeros((self.meta[n]["m"], self.meta[n]["k"]), device=device, dtype=torch.float32)
        self.commits: list[dict[str, Any]] = []

    def commit(self, names: Sequence[str], a0: dict[str, Any], b0: dict[str, Any], da: dict[str, Any], db: dict[str, Any]) -> dict[str, Any]:
        h4 = self.tools["h4"]
        acc_dw2 = 0.0
        move2 = 0.0
        ef2 = 0.0
        flips = 0
        tot = 0
        syn = 0
        with torch.no_grad():
            for n in names:
                meta = self.meta[n]
                dw = s175d.LORA_SCALE * (db[n] @ (a0[n] + da[n]) + b0[n] @ da[n])
                w_cur = y_to_w(self.y_cur[n], meta, h4)
                target = w_cur + dw + self.ef[n]
                x = w_to_x(target, meta, h4)
                y_new = a16_nearest_torch(x.reshape(-1, 16), self.tools).reshape(meta["m"], meta["k"])
                syn += int(self.tools["sq"].check_a16_syndrome_errors(y_new))
                w_new = y_to_w(y_new, meta, h4)
                self.ef[n] = target - w_new
                acc_dw2 += float((dw * dw).sum().item())
                mv = w_new - w_cur
                move2 += float((mv * mv).sum().item())
                ef2 += float((self.ef[n] * self.ef[n]).sum().item())
                flips += int((y_new != self.y_cur[n]).sum().item())
                tot += int(y_new.numel())
                self.y_cur[n] = y_new
                mod = self.mod_map[n]
                mod._cached_weight = w_new.to(torch.bfloat16)
                mod._cached_key = (self.device, torch.bfloat16)
                del dw, w_cur, target, x, y_new, w_new, mv
        _require(syn == 0, "PIWL_SYNDROME", f"{syn} committed blocks violate SECDED")
        rec = {
            "accepted_dw_fro": math.sqrt(acc_dw2),
            "snapped_move_fro": math.sqrt(move2),
            "ef_residual_fro": math.sqrt(ef2),
            "step_int_flip_frac": flips / float(max(tot, 1)),
            "committed_syndrome_errors": syn,
        }
        self.commits.append(rec)
        return rec

    def effective_dw(self, name: str) -> Any:
        h4 = self.tools["h4"]
        y0 = _module_y_int(self.mod_map[name], self.tools["sq"])
        return y_to_w(self.y_cur[name], self.meta[name], h4) - y_to_w(y0, self.meta[name], h4)

    def final_flip_frac(self) -> float:
        flips = 0
        tot = 0
        for n in self.names:
            y0 = _module_y_int(self.mod_map[n], self.tools["sq"])
            flips += int((self.y_cur[n] != y0).sum().item())
            tot += int(y0.numel())
        return flips / float(max(tot, 1))

    def restore(self) -> None:
        for n in self.names:
            mod = self.mod_map[n]
            with torch.no_grad():
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
            mod._cached_key = (self.device, torch.bfloat16)
        self.y_cur = {}
        self.ef = {}


# =============================================================================
# Generalized S175d LoRA-ES seed runner (identical ops when no override / commit)
# =============================================================================


def run_lora_es_seed(
    *,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    active_idx: Sequence[int],
    mults: Sequence[float],
    shapes_map: dict[str, tuple[int, int]],
    seed: int,
    fpack: dict[str, Any],
    device: Any,
    init_override: dict[str, tuple[Any, Any, Any]] | None = None,
    commit_fn: Callable[..., dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    r_k = s175d.LORA_RANK
    n_iters = s175d.N_ITERS_15B
    n_pairs = s175d.N_PAIRS_15B
    sigma_eval = s175d.SIGMA_EVAL
    eta_step = ETA_LOCKED
    bf16 = torch.bfloat16
    active_names = [lora_names[i] for i in active_idx]
    active_mults = [float(mults[i]) for i in active_idx]

    a0_map, b0_map = s175d._init_lora_orthonormal_bases(lora_names, active_idx, shapes_map, seed=seed, rank=r_k, device=device)
    da_map = {n: torch.zeros_like(a0_map[n]) for n in active_names}
    db_map = {n: torch.zeros_like(b0_map[n]) for n in active_names}
    has_init = False
    if init_override:
        for n, (a0_o, b0_o, da_o) in init_override.items():
            _require(n in da_map, "INIT_NOT_ACTIVE", n)
            _require(tuple(a0_o.shape) == tuple(a0_map[n].shape) and tuple(da_o.shape) == tuple(da_map[n].shape), "INIT_SHAPE", n)
            a0_map[n] = a0_o.contiguous().to(device=device, dtype=torch.float32)
            b0_map[n] = b0_o.contiguous().to(device=device, dtype=torch.float32)
            da_map[n] = da_o.contiguous().to(device=device, dtype=torch.float32)
            has_init = True

    a0_t_bf16 = {n: a0_map[n].T.contiguous().to(bf16) for n in active_names}
    b0_t_bf16 = {n: b0_map[n].T.contiguous().to(bf16) for n in active_names}
    hook_state: dict[str, Any] = {
        "mode": 0,
        "p_idx": 0,
        "sign": 1.0,
        "da_t": {n: da_map[n].T.contiguous().to(bf16) for n in active_names},
        "db_t": {n: db_map[n].T.contiguous().to(bf16) for n in active_names},
        "ea_t": {},
        "eb_t": {},
        "a_cat_t": {},
        "b_cat_t": {},
    }
    handles: list[Any] = []

    def _make_hook(lname: str, scale_mult: float) -> Any:
        a0_t = a0_t_bf16[lname]
        b0_t = b0_t_bf16[lname]

        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            mode = hook_state["mode"]
            if mode == 0:
                return out
            x = inp[0]
            if mode == 1:
                p_i = hook_state["p_idx"]
                sc = hook_state["sign"] * sigma_eval * scale_mult
                da_p = hook_state["da_t"][lname].add(hook_state["ea_t"][lname][p_i], alpha=sc)
                db_p = hook_state["db_t"][lname].add(hook_state["eb_t"][lname][p_i], alpha=sc)
                x_da = x @ da_p
                delta = ((x @ a0_t) + x_da) @ db_p + (x_da @ b0_t)
                return out.add_(delta, alpha=s175d.LORA_SCALE)
            delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
            return out.add_(delta, alpha=s175d.LORA_SCALE)

        return _hook

    for n, mult in zip(active_names, active_mults):
        handles.append(mod_map[n].register_forward_hook(_make_hook(n, mult)))

    def _set_current(da_m: dict[str, Any], db_m: dict[str, Any]) -> None:
        hook_state["da_t"] = {n: da_m[n].T.contiguous().to(bf16) for n in active_names}
        hook_state["db_t"] = {n: db_m[n].T.contiguous().to(bf16) for n in active_names}

    rng = random.Random(seed * 1009 + 7)
    inv_sq_p = 1.0 / math.sqrt(float(n_pairs))
    eval_count = 0
    accepted_full = 0
    accepted_half = 0
    rejected = 0
    iter_fitness: list[float] = []
    commit_log: list[dict[str, Any]] = []
    torch.cuda.synchronize(device)
    t_s = time.perf_counter()
    try:
        if has_init:
            hook_state["mode"] = 2
            hook_state["a_cat_t"], hook_state["b_cat_t"] = s175d._build_fused_ab_bf16(active_names, a0_map, b0_map, da_map, db_map)
        else:
            hook_state["mode"] = 0
        cur_fit, cur_nll, cur_pkl = s175d.eval_fused_maxrl_fitness_torch(model, fpack)
        eval_count += 1
        init_fit = cur_fit
        init_pkl = cur_pkl
        iter_fitness.append(cur_fit)
        for _it in range(n_iters):
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = s175d._generate_lora_es_noise(
                lora_names, active_idx, shapes_map, iter_seed=iter_seed, n_pairs=n_pairs, rank=r_k, device=device
            )
            hook_state["ea_t"] = {n: ea_map[n].transpose(1, 2).contiguous().to(bf16) for n in active_names}
            hook_state["eb_t"] = {n: eb_map[n].transpose(1, 2).contiguous().to(bf16) for n in active_names}
            s_pos: list[float] = []
            s_neg: list[float] = []
            hook_state["mode"] = 1
            for p_idx in range(n_pairs):
                hook_state["p_idx"] = p_idx
                for sign_val, bucket in ((1.0, s_pos), (-1.0, s_neg)):
                    hook_state["sign"] = sign_val
                    fv, _g, _k = s175d.eval_fused_maxrl_fitness_torch(model, fpack)
                    eval_count += 1
                    bucket.append(fv)
            hook_state["ea_t"] = {}
            hook_state["eb_t"] = {}
            diffs = [a - b for a, b in zip(s_pos, s_neg)]
            rms_d = math.sqrt(sum(d * d for d in diffs) / float(len(diffs)))
            accepted_now = False
            if rms_d > 1e-12:
                pair_w = [d / (rms_d + 1e-8) for d in diffs]
                w_vec = torch.tensor(pair_w, device=device, dtype=torch.float32).view(n_pairs, 1, 1)
                dir_a: dict[str, Any] = {}
                dir_b: dict[str, Any] = {}
                for n, mult in zip(active_names, active_mults):
                    step_sc = eta_step * mult * inv_sq_p
                    dir_a[n] = (ea_map[n] * (w_vec * step_sc)).sum(dim=0)
                    dir_b[n] = (eb_map[n] * (w_vec * step_sc)).sum(dim=0)
                hook_state["mode"] = 2
                cand_da = {n: da_map[n] + dir_a[n] for n in active_names}
                cand_db = {n: db_map[n] + dir_b[n] for n in active_names}
                hook_state["a_cat_t"], hook_state["b_cat_t"] = s175d._build_fused_ab_bf16(active_names, a0_map, b0_map, cand_da, cand_db)
                f_full, g_full, k_full = s175d.eval_fused_maxrl_fitness_torch(model, fpack)
                eval_count += 1
                if f_full > cur_fit and k_full <= s175d.PROMPT_KL_TRUST_CAP:
                    da_map, db_map = cand_da, cand_db
                    _set_current(da_map, db_map)
                    cur_fit, cur_nll, cur_pkl = f_full, g_full, k_full
                    accepted_full += 1
                    accepted_now = True
                else:
                    cand_da = {n: da_map[n] + 0.5 * dir_a[n] for n in active_names}
                    cand_db = {n: db_map[n] + 0.5 * dir_b[n] for n in active_names}
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = s175d._build_fused_ab_bf16(active_names, a0_map, b0_map, cand_da, cand_db)
                    f_half, g_half, k_half = s175d.eval_fused_maxrl_fitness_torch(model, fpack)
                    eval_count += 1
                    if f_half > cur_fit and k_half <= s175d.PROMPT_KL_TRUST_CAP:
                        da_map, db_map = cand_da, cand_db
                        _set_current(da_map, db_map)
                        cur_fit, cur_nll, cur_pkl = f_half, g_half, k_half
                        accepted_half += 1
                        accepted_now = True
                    else:
                        rejected += 1
                del dir_a, dir_b
            else:
                rejected += 1
            if accepted_now and commit_fn is not None:
                crec = commit_fn(active_names, a0_map, b0_map, da_map, db_map)
                da_map = {n: torch.zeros_like(a0_map[n]) for n in active_names}
                db_map = {n: torch.zeros_like(b0_map[n]) for n in active_names}
                _set_current(da_map, db_map)
                hook_state["mode"] = 0
                pre_fit = cur_fit
                cur_fit, cur_nll, cur_pkl = s175d.eval_fused_maxrl_fitness_torch(model, fpack)
                eval_count += 1
                crec["fitness_continuous_accepted"] = pre_fit
                crec["fitness_after_snap"] = cur_fit
                commit_log.append(crec)
            iter_fitness.append(cur_fit)
            del ea_map, eb_map
    finally:
        hook_state["mode"] = 0
        for key in ("da_t", "db_t", "ea_t", "eb_t", "a_cat_t", "b_cat_t"):
            hook_state[key] = {}
        for h in handles:
            h.remove()
    del a0_t_bf16, b0_t_bf16
    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t_s
    _require(eval_count <= s175d.MAX_EVALS_PER_SEED, "EVAL_BUDGET", f"eval_count={eval_count}")
    d_params = sum(int(da_map[n].numel() + db_map[n].numel()) for n in active_names)
    sq_sum = 0.0
    ents = 0
    with torch.no_grad():
        for n in active_names:
            dw = s175d.LORA_SCALE * (db_map[n] @ (a0_map[n] + da_map[n]) + b0_map[n] @ da_map[n])
            sq_sum += float((dw * dw).sum().item())
            ents += int(dw.numel())
            del dw
    stats = {
        "eval_count": eval_count,
        "accepted_full_steps": accepted_full,
        "accepted_half_steps": accepted_half,
        "accepted_total_steps": accepted_full + accepted_half,
        "rejected_steps": rejected,
        "d_lora_params": d_params,
        "delta_w_rms": math.sqrt(sq_sum / float(max(ents, 1))),
        "init_fitness": init_fit,
        "init_prompt_kl_to_b0": init_pkl,
        "post_train_fitness": cur_fit,
        "post_train_gt_nll": cur_nll,
        "post_prompt_kl_to_b0": cur_pkl,
        "iter_fitness_curve": iter_fitness,
        "commit_log": commit_log,
        "wall_train_s": wall,
    }
    bundle = {"active_names": active_names, "a0_map": a0_map, "b0_map": b0_map, "da_map": da_map, "db_map": db_map}
    return stats, bundle


def attach_static_lowrank_hooks(mod_map: dict[str, Any], comps: dict[str, tuple[Any, Any]]) -> list[Any]:
    handles: list[Any] = []

    def _mk(a_t: Any, b_t: Any) -> Any:
        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            return out.add_((inp[0] @ a_t) @ b_t)

        return _hook

    for n, (a_t, b_t) in comps.items():
        handles.append(mod_map[n].register_forward_hook(_mk(a_t, b_t)))
    return handles


# =============================================================================
# Phase context, evaluation, and arm execution
# =============================================================================


class Ctx:
    """Mutable per-phase GPU context."""

    def __init__(self) -> None:
        self.device: Any = None
        self.model: Any = None
        self.tokenizer: Any = None
        self.mod_map: dict[str, Any] = {}
        self.lora_names: list[str] = []
        self.shapes_map: dict[str, tuple[int, int]] = {}
        self.data: dict[str, Any] = {}
        self.packs: dict[int, dict[str, Any]] = {}
        self.provider: Any = None
        self.svd: dict[str, dict[str, Any]] = {}
        self.smi_peak = 0
        self.notes: list[str] = []


def _build_data(ctx: Ctx) -> None:
    tok = s175d.AutoTokenizer.from_pretrained(str(SILIQUANT_DIR), trust_remote_code=True, local_files_only=True)
    tok.padding_side = "left"
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    ctx.tokenizer = tok
    dev = ctx.device
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = s175d.build_countdown_split_with_gt(s175d.N_TRAIN_COUNTDOWN, s175d.TRAIN_SPLIT_SEED, demo_keys)
    train_keys = {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = s175d.build_countdown_split_with_gt(s175d.N_TEST_COUNTDOWN, s175d.TEST_SPLIT_SEED, demo_keys | train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    _require(len(train_keys & test_keys) == 0, "SPLIT_OVERLAP", "train/test overlap")
    hdr = s175d.COUNTDOWN_HEADER
    train_prompts = [hdr + f"Numbers: {n}, Target: {t} ->" for n, t, _ in train_ds]
    test_prompts = [hdr + f"Numbers: {n}, Target: {t} ->" for n, t, _ in test_ds]
    ctx.data = {
        "train_ds": train_ds,
        "test_ds": test_ds,
        "train_prompt_ids_list": [tok.encode(p, add_special_tokens=False) for p in train_prompts],
        "enc_train": tok(train_prompts, return_tensors="pt", padding=True).to(dev),
        "enc_test": tok(test_prompts, return_tensors="pt", padding=True).to(dev),
        "train_gt_pack": s175d.build_countdown_gt_nll_tensors(tok, train_ds, dev),
        "test_gt_pack": s175d.build_countdown_gt_nll_tensors(tok, test_ds, dev),
        "wt2_ids": s175d.load_wikitext2_heldout_chunks(tok, dev),
    }


def _discover(ctx: Ctx) -> None:
    ctx.mod_map = dict(ctx.model.named_modules())
    linear_names = [n for n, m in ctx.mod_map.items() if n.startswith("model.layers.") and s175d._is_block_linear_module(m)]
    _require(len(linear_names) == 196, "BAD_ARCH", f"expected 196 linears, got {len(linear_names)}")
    ctx.lora_names = [n for n in linear_names if s175d._is_lora_target_name(n)]
    _require(tuple(ctx.lora_names) == LORA_NAMES_CANON, "LORA_ORDER", "lora target order differs from canonical")
    ctx.shapes_map = {n: s175d._module_out_in_shape(ctx.mod_map[n]) for n in linear_names}
    ctx.linear_names = linear_names  # type: ignore[attr-defined]


def _build_packs(ctx: Ctx) -> None:
    d = ctx.data
    ctx.packs = {
        sd: s175d._build_fused_train_eval_pack(
            ctx.model, ctx.tokenizer, d["train_ds"], d["train_prompt_ids_list"], d["enc_train"], d["train_gt_pack"], sd, ctx.device
        )
        for sd in SEEDS
    }


def _eval_model(ctx: Ctx) -> dict[str, Any]:
    d = ctx.data
    t0 = time.perf_counter()
    rew, pas, rews, passes = s175d.eval_countdown_greedy_items(ctx.model, ctx.tokenizer, d["enc_test"], d["test_ds"], max_new_tokens=12)
    gt, gts = s175d.eval_countdown_gt_nll_items(ctx.model, d["test_gt_pack"], batch_size=16)
    wt2, ppl, _ = s175d.eval_wikitext2_nll_chunks(ctx.model, d["wt2_ids"], batch_size=1)
    return {
        "test_exact_pass_rate": pas,
        "test_verifier_reward": rew,
        "test_verified_gt_nll": gt,
        "wt2_test_nll": wt2,
        "wt2_test_ppl": ppl,
        "test_item_passes": passes,
        "test_item_gt_nlls": gts,
        "eval_wall_s": time.perf_counter() - t0,
    }


def _track_vram(ctx: Ctx) -> None:
    used = _gpu_mem_used_mib()
    if used > ctx.smi_peak:
        ctx.smi_peak = used


def _svd_for(ctx: Ctx, names: Sequence[str], kind: str = "a16") -> None:
    for n in names:
        key = f"{kind}:{n}"
        if key in ctx.svd:
            continue
        e = ctx.provider.e_a16(n) if kind == "a16" else ctx.provider.e_rtn45(n)
        ctx.svd[key] = svd4_of(e)
        del e


def _tomography(ctx: Ctx, dw_fn: Callable[[str], Any], names: Sequence[str], kind: str, with_svd: bool) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    with torch.no_grad():
        for n in names:
            e = ctx.provider.e_a16(n) if kind == "a16" else ctx.provider.e_rtn45(n)
            dw = dw_fn(n)
            svd = ctx.svd.get(f"{kind}:{n}") if with_svd else None
            rec = tomography_matrix(dw, e, LORA_NAMES_CANON.index(n), svd, ctx.device)
            rec["name"] = n
            rec["layer"] = int(n.split(".")[2])
            out.append(rec)
            del e, dw
    return out


def _strip_svd(rec: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in rec.items() if k not in ("u4", "s4", "v4")}


def _exec_arm_seed(
    ctx: Ctx,
    arm: str,
    seed: int,
    act_idx: Sequence[int],
    mults: Sequence[float],
    tomo_specs: Sequence[tuple[str, str, Sequence[str], bool]],
    *,
    init_override: dict[str, tuple[Any, Any, Any]] | None = None,
    piwl: PiwlState | None = None,
) -> dict[str, Any]:
    torch.cuda.synchronize(ctx.device)
    t0 = time.perf_counter()
    stats, bundle = run_lora_es_seed(
        model=ctx.model,
        mod_map=ctx.mod_map,
        lora_names=ctx.lora_names,
        active_idx=act_idx,
        mults=mults,
        shapes_map=ctx.shapes_map,
        seed=seed,
        fpack=ctx.packs[seed],
        device=ctx.device,
        init_override=init_override,
        commit_fn=piwl.commit if piwl is not None else None,
    )
    if piwl is None:
        hs = s175d._attach_learned_lora_hooks(ctx.mod_map, bundle)
    else:
        hs = []
    try:
        ev = _eval_model(ctx)
    finally:
        for h in hs:
            h.remove()
    tomo: dict[str, Any] = {}
    if piwl is None:
        dw_fn = lambda n: lora_dw(bundle, n)  # noqa: E731
    else:
        dw_fn = piwl.effective_dw
    for out_key, kind, names, with_svd in tomo_specs:
        tomo[out_key] = _tomography(ctx, dw_fn, names, kind, with_svd)
    extra: dict[str, Any] = {}
    if init_override:
        es_only = []
        with torch.no_grad():
            for n in init_override.keys():
                svd = ctx.svd[f"a16:{n}"]
                e4 = (svd["u4"] * svd["s4"].unsqueeze(0)) @ svd["v4"].T
                dw_es = lora_dw(bundle, n) - e4
                e = ctx.provider.e_a16(n)
                r = tomography_matrix(dw_es, e, LORA_NAMES_CANON.index(n), svd, ctx.device)
                r["name"] = n
                es_only.append(r)
                del e4, dw_es, e
        extra["needle_es_increment_tomography"] = es_only
    if piwl is not None:
        extra["piwl_final_int_flip_frac"] = piwl.final_flip_frac()
    del bundle
    torch.cuda.synchronize(ctx.device)
    _track_vram(ctx)
    rec = {
        "arm": arm,
        "seed": seed,
        "eta_used": ETA_LOCKED,
        **{k: v for k, v in stats.items()},
        **ev,
        "tomography": tomo,
        **extra,
        "peak_vram_allocated_mib": torch.cuda.max_memory_allocated(ctx.device) / 1048576.0,
        "peak_vram_reserved_mib": torch.cuda.max_memory_reserved(ctx.device) / 1048576.0,
        "wall_s": time.perf_counter() - t0,
    }
    print(
        f"  [{arm} s={seed}] pass={100*ev['test_exact_pass_rate']:.2f}% gt={ev['test_verified_gt_nll']:.4f} "
        f"wt2={ev['wt2_test_nll']:.4f} pKL={stats['post_prompt_kl_to_b0']:.4f} acc={stats['accepted_total_steps']}/4 "
        f"evals={stats['eval_count']} ({rec['wall_s']:.1f}s)",
        flush=True,
    )
    return rec


def _load_a16(ctx: Ctx) -> dict[str, Any]:
    sha = s175d.sha256_large_file_nofollow(SILIQUANT_DIR / "model.safetensors", "a16_safetensors")
    _require(sha == s175d.MODEL_SAFETENSORS_SHA256, "A16_SHA", sha)
    s175d._cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(ctx.device)
    ctx.model = (
        s175d.AutoModelForCausalLM.from_pretrained(
            str(SILIQUANT_DIR), trust_remote_code=True, local_files_only=True, dtype=torch.bfloat16
        )
        .to(ctx.device)
        .eval()
    )
    for p in ctx.model.parameters():
        p.requires_grad_(False)
    pre = ctx.model.verify_all_syndromes()
    _require(int(pre["quantized_layers"]) == 196 and int(pre["total_a16_blocks"]) == s175d.N_A16_BLOCKS_15B, "A16_ARCH", str(pre))
    _require(int(pre["total_syndrome_errors"]) == 0, "PRE_SECDED", str(pre))
    mm = dict(ctx.model.named_modules())
    for idx_m, (name, mod) in enumerate(mm.items()):
        if name.startswith("model.layers.") and type(mod).__name__ == "SiliquantLinear" and getattr(mod, "cache_dequantized", False):
            with torch.no_grad():
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                mod._cached_key = (ctx.device, torch.bfloat16)
            if (idx_m + 1) % 28 == 0:
                torch.cuda.empty_cache()
    torch.cuda.empty_cache()
    _discover(ctx)
    return {"model_safetensors_sha256": sha, "pre_syndromes": pre}


def _phase_begin() -> tuple[Ctx, dict[str, Any], float, contextlib.ExitStack]:
    _require_torch()
    _require(torch.cuda.is_available(), "CUDA_REQUIRED", "CUDA GPU required")
    t0 = time.perf_counter()
    locked = verify_locked_inputs()
    ctx = Ctx()
    ctx.device = torch.device("cuda:0")
    stack = contextlib.ExitStack()
    hdr = {
        "run_started_utc": _utc_now(),
        "gpu_pre_run": s175d._query_gpu_vram(),
        "prereg_sha256": locked["prereg_sha256"],
        "amend1_sha256": locked["amend_sha256"],
        "amend1_registered_utc": locked["amend_registered_utc"],
        "anchors_verified": locked["anchors_verified"],
        "script_sha256": s175d.sha256_file_nofollow(Path(__file__).resolve(), "s179_script"),
        "torch_version": str(torch.__version__),
    }
    _require(hdr["run_started_utc"] > locked["amend_registered_utc"], "PLAN_AFTER_DATA", "amendment must predate run")
    _require(int(hdr["gpu_pre_run"]["memory_used_mib"]) < 1024, "GPU_BUSY", str(hdr["gpu_pre_run"]))
    hdr["_locked"] = locked
    return ctx, hdr, t0, stack


def _phase_finish(ctx: Ctx, hdr: dict[str, Any], t0: float, stack: contextlib.ExitStack, phase: str, body: dict[str, Any]) -> dict[str, Any]:
    peak_alloc = torch.cuda.max_memory_allocated(ctx.device) / 1048576.0
    peak_resv = torch.cuda.max_memory_reserved(ctx.device) / 1048576.0
    post_syn = None
    if hasattr(ctx.model, "verify_all_syndromes"):
        post_syn = ctx.model.verify_all_syndromes()
        _require(int(post_syn["total_syndrome_errors"]) == 0, "POST_SECDED", str(post_syn))
    prov_syn = ctx.provider.syn_errors if ctx.provider is not None else 0
    ctx.model = None
    ctx.mod_map = {}
    ctx.packs = {}
    ctx.data = {}
    ctx.svd = {}
    ctx.provider = None
    stack.close()
    s175d._cleanup_gpu()
    post_alloc = torch.cuda.memory_allocated(ctx.device) / 1048576.0
    wall = time.perf_counter() - t0
    locked = hdr.pop("_locked")
    doc = {
        "schema": SCHEMA_PHASE,
        "track_id": TRACK_ID,
        "phase": phase,
        **hdr,
        **body,
        "post_syndromes": post_syn,
        "residual_provider_syndrome_errors": prov_syn,
        "peak_vram_mib": {
            "torch_peak_allocated": peak_alloc,
            "torch_peak_reserved": peak_resv,
            "nvidia_smi_peak_used_sampled": ctx.smi_peak,
            "overall_peak": max(peak_alloc, peak_resv),
            "cap": VRAM_CAP_MIB,
        },
        "gpu_post_cleanup_torch_allocated_mib": post_alloc,
        "total_wall_clock_s": wall,
        "within_12min_budget": wall <= WALL_CAP_S,
        "zero_backprop_activations": True,
        "weights_inside_expedition": 0,
        "energy_power_status": ENERGY_CLAIM,
        "notes": ctx.notes,
        "run_finished_utc": _utc_now(),
    }
    _require(doc["prereg_sha256"] == locked["prereg_sha256"], "PREREG_DRIFT", "prereg changed mid-run")
    doc["payload_sha256"] = hashlib.sha256(s175d.canonical_json_bytes(doc)).hexdigest()
    s175d.atomic_write_bytes_nofollow(PHASE_FILES[phase], s175d.pretty_json_bytes(doc), f"phase_{phase}")
    print(
        f"[S179 {phase}] DONE wall={wall:.1f}s peak={max(peak_alloc, peak_resv):.0f}MiB smi_peak={ctx.smi_peak}MiB",
        flush=True,
    )
    return doc


def run_phase_p1() -> dict[str, Any]:
    ctx, hdr, t0, stack = _phase_begin()
    mask = b4_mask_from_prereg(hdr["_locked"]["prereg"])
    _build_data(ctx)
    load = _load_a16(ctx)
    ctx.provider = ResidualProvider(ctx.device, stack)
    _track_vram(ctx)
    lid = [int(n.split(".")[2]) for n in ctx.lora_names]
    mid_names = [n for n, l in zip(ctx.lora_names, lid) if l in MID_LAYERS]
    edge_names = [n for n, l in zip(ctx.lora_names, lid) if l not in MID_LAYERS]
    _svd_for(ctx, mid_names, "a16")
    _svd_for(ctx, edge_names, "a16")
    b0 = _eval_model(ctx)
    print(f"  [B0_A16] pass={100*b0['test_exact_pass_rate']:.2f}% gt={b0['test_verified_gt_nll']:.4f} wt2={b0['wt2_test_nll']:.4f}", flush=True)
    _build_packs(ctx)
    specs = {
        "B2_A16_MidStack": ([i for i, l in enumerate(lid) if l in MID_LAYERS], [1.0 if l in MID_LAYERS else 0.0 for l in lid],
                            [("a16", "a16", mid_names, True)]),
        "B3_A16_EdgeOnly_14L": ([i for i, l in enumerate(lid) if l in EDGE_LAYERS], [1.0 if l in EDGE_LAYERS else 0.0 for l in lid],
                                [("a16_edge", "a16", edge_names, True)]),
        "B4_A16_InvCurvature_28L": (list(range(len(lid))), [mask[l] for l in lid],
                                    [("a16", "a16", mid_names, True), ("a16_edge", "a16", edge_names, True)]),
    }
    orders = (
        ("B2_A16_MidStack", "B3_A16_EdgeOnly_14L", "B4_A16_InvCurvature_28L"),
        ("B3_A16_EdgeOnly_14L", "B4_A16_InvCurvature_28L", "B2_A16_MidStack"),
        ("B4_A16_InvCurvature_28L", "B2_A16_MidStack", "B3_A16_EdgeOnly_14L"),
    )
    runs: dict[str, dict[str, Any]] = {k: {} for k in specs}
    for s_idx, seed in enumerate(SEEDS):
        for arm in orders[s_idx]:
            act, mults, tspec = specs[arm]
            rec = _exec_arm_seed(ctx, arm, seed, act, mults, tspec)
            runs[arm][str(seed)] = rec
    svd_parity = {n: {"cos_max_r4": ctx.svd[f"a16:{n}"]["cos_max_r4"], "sigma4": ctx.svd[f"a16:{n}"]["sigma4"]} for n in mid_names}
    body = {"model_load": load, "b0_a16": b0, "arm_runs": runs, "svd_mid56": svd_parity, "b4_mask": mask}
    return _phase_finish(ctx, hdr, t0, stack, "p1", body)


def run_phase_p2() -> dict[str, Any]:
    ctx, hdr, t0, stack = _phase_begin()
    _build_data(ctx)
    load = _load_a16(ctx)
    ctx.provider = ResidualProvider(ctx.device, stack)
    tools = _a16_lattice_tools(ctx.device)
    _track_vram(ctx)
    lid = [int(n.split(".")[2]) for n in ctx.lora_names]
    mid_idx = [i for i, l in enumerate(lid) if l in MID_LAYERS]
    mid_mults = [1.0 if l in MID_LAYERS else 0.0 for l in lid]
    mid_names = [ctx.lora_names[i] for i in mid_idx]
    needle_names = [f"model.layers.{l}.self_attn.{p}" for l, p in NEEDLES_22]
    needle_mid = [n for n in needle_names if int(n.split(".")[2]) in MID_LAYERS]
    _require(len(needle_mid) == 13, "NEEDLE_MID", str(len(needle_mid)))
    _svd_for(ctx, sorted(set(mid_names) | set(needle_names), key=LORA_NAMES_CANON.index), "a16")
    for n in needle_names:
        _require(ctx.svd[f"a16:{n}"]["cos_max_r4"] >= NEEDLE_COS_THRESHOLD - COS_MAX_PARITY_TOL, "NEEDLE_LIVE", n)

    # Lattice exactness validation on all 56 mid-stack targets (decode(shipped) == shipped, dequant parity)
    t_lat = time.perf_counter()
    lat_mism = 0
    deq_maxdiff = 0.0
    n_blocks = 0
    with torch.no_grad():
        for n in mid_names:
            mod = ctx.mod_map[n]
            meta = _lat_meta(mod)
            y0 = _module_y_int(mod, tools["sq"])
            w_ref = mod.dequantize(dtype=torch.float32, verify_syndrome=False)
            w_rep = y_to_w(y0, meta, tools["h4"])
            deq_maxdiff = max(deq_maxdiff, float((w_ref - w_rep).abs().max().item()))
            y_dec = a16_nearest_torch(w_to_x(w_ref, meta, tools["h4"]).reshape(-1, 16), tools).reshape(y0.shape)
            lat_mism += int((y_dec != y0).sum().item())
            n_blocks += int(y0.numel()) // 16
            del y0, w_ref, w_rep, y_dec
    lattice_validation = {
        "n_matrices": len(mid_names),
        "n_blocks": n_blocks,
        "decode_shipped_mismatch_entries": lat_mism,
        "y_to_w_vs_module_dequant_max_abs_diff": deq_maxdiff,
        "wall_s": time.perf_counter() - t_lat,
    }
    _require(lat_mism == 0 and deq_maxdiff == 0.0, "LATTICE_EXACTNESS", str(lattice_validation))
    print(f"  [Lattice] {lattice_validation}", flush=True)

    b0 = _eval_model(ctx)
    print(f"  [B0_A16 parity] gt={b0['test_verified_gt_nll']:.4f} wt2={b0['wt2_test_nll']:.4f}", flush=True)

    def _static_comps(names: Sequence[str]) -> dict[str, tuple[Any, Any]]:
        out: dict[str, tuple[Any, Any]] = {}
        for n in names:
            svd = ctx.svd[f"a16:{n}"]
            out[n] = ((svd["v4"] * svd["s4"].unsqueeze(0)).to(torch.bfloat16).contiguous(), svd["u4"].T.to(torch.bfloat16).contiguous())
        return out

    zs: dict[str, Any] = {}
    for tag, names in (("D0a_ZS_SVD4_Mid13", needle_mid), ("D0b_ZS_SVD4_All22", needle_names)):
        hs = attach_static_lowrank_hooks(ctx.mod_map, _static_comps(names))
        try:
            zs[tag] = _eval_model(ctx)
        finally:
            for h in hs:
                h.remove()
        print(f"  [{tag}] gt={zs[tag]['test_verified_gt_nll']:.4f} wt2={zs[tag]['wt2_test_nll']:.4f}", flush=True)
        _track_vram(ctx)

    _build_packs(ctx)
    s_lora = s175d.LORA_SCALE
    init_override: dict[str, tuple[Any, Any, Any]] = {}
    for n in needle_mid:
        svd = ctx.svd[f"a16:{n}"]
        m_r, k_c = ctx.shapes_map[n]
        a0 = (svd["v4"].T * math.sqrt(float(k_c))).contiguous()
        b0m = (svd["u4"] * math.sqrt(float(m_r))).contiguous()
        da0 = ((svd["s4"].unsqueeze(1) * svd["v4"].T) / (s_lora * math.sqrt(float(m_r)))).contiguous()
        init_override[n] = (a0, b0m, da0)

    runs: dict[str, dict[str, Any]] = {"C1_A16_InLoop_PIWL_14L": {}, "D1_SVDInit_MidStack_ES": {}}
    orders = (
        ("C1_A16_InLoop_PIWL_14L", "D1_SVDInit_MidStack_ES"),
        ("D1_SVDInit_MidStack_ES", "C1_A16_InLoop_PIWL_14L"),
        ("C1_A16_InLoop_PIWL_14L", "D1_SVDInit_MidStack_ES"),
    )
    tspec = [("a16", "a16", mid_names, True)]
    for s_idx, seed in enumerate(SEEDS):
        for arm in orders[s_idx]:
            if arm == "C1_A16_InLoop_PIWL_14L":
                piwl = PiwlState(ctx.mod_map, mid_names, tools, ctx.device)
                try:
                    rec = _exec_arm_seed(ctx, arm, seed, mid_idx, mid_mults, tspec, piwl=piwl)
                finally:
                    piwl.restore()
                    del piwl
                    torch.cuda.empty_cache()
            else:
                rec = _exec_arm_seed(ctx, arm, seed, mid_idx, mid_mults, tspec, init_override=init_override)
            runs[arm][str(seed)] = rec
    # Post-run: cached weights restored exactly to shipped dequant
    restore_ok = True
    with torch.no_grad():
        for n in mid_names:
            mod = ctx.mod_map[n]
            if not torch.equal(mod._cached_weight, mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)):
                restore_ok = False
    _require(restore_ok, "PIWL_RESTORE", "cached weights not restored")
    body = {
        "model_load": load,
        "b0_a16_parity": b0,
        "lattice_validation": lattice_validation,
        "zero_shot_svd_heal": zs,
        "arm_runs": runs,
        "needles": {n: {"cos_max_r4": ctx.svd[f"a16:{n}"]["cos_max_r4"], "sigma4": ctx.svd[f"a16:{n}"]["sigma4"]} for n in needle_names},
        "svd_mid56": {n: {"cos_max_r4": ctx.svd[f"a16:{n}"]["cos_max_r4"]} for n in mid_names},
        "piwl_cache_restored_exactly": restore_ok,
    }
    return _phase_finish(ctx, hdr, t0, stack, "p2", body)


def _sha256_hf_snapshot_file(path_obj: Path, expected_cache_root: Path, label: str) -> str:
    """Resolve an external HF Hub cache snapshot symlink strictly inside HF_HUB_CACHE and hash nofollow."""
    cache_root = expected_cache_root.resolve()
    resolved = path_obj.resolve()
    try:
        resolved.relative_to(cache_root)
    except ValueError as exc:
        raise S179Error("HF_BLOB_ESCAPE", f"{label}: resolved {resolved} outside {cache_root}") from exc
    return s175d.sha256_large_file_nofollow(resolved, label)


def run_phase_p3() -> dict[str, Any]:
    ctx, hdr, t0, stack = _phase_begin()
    sha = _sha256_hf_snapshot_file(DENSE_DIR / "model.safetensors", HF_HUB_CACHE, "dense_safetensors")
    _require(sha == DENSE_SAFETENSORS_SHA256, "DENSE_SHA", sha)
    tok_eq = _sha256_hf_snapshot_file(DENSE_DIR / "tokenizer.json", HF_HUB_CACHE, "dense_tok") == s175d.sha256_large_file_nofollow(
        SILIQUANT_DIR / "tokenizer.json", "sq_tok"
    )
    _build_data(ctx)
    s175d._cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(ctx.device)
    ctx.model = (
        s175d.AutoModelForCausalLM.from_pretrained(str(DENSE_DIR), local_files_only=True, dtype=torch.bfloat16)
        .to(ctx.device)
        .eval()
    )
    for p in ctx.model.parameters():
        p.requires_grad_(False)
    _discover(ctx)
    ctx.provider = ResidualProvider(ctx.device, stack)
    _track_vram(ctx)
    lid = [int(n.split(".")[2]) for n in ctx.lora_names]
    mid_idx = [i for i, l in enumerate(lid) if l in MID_LAYERS]
    mid_mults = [1.0 if l in MID_LAYERS else 0.0 for l in lid]
    mid_names = [ctx.lora_names[i] for i in mid_idx]
    _svd_for(ctx, mid_names, "a16")

    b0_dense = _eval_model(ctx)
    print(f"  [B0_Dense] pass={100*b0_dense['test_exact_pass_rate']:.2f}% gt={b0_dense['test_verified_gt_nll']:.4f} wt2={b0_dense['wt2_test_nll']:.4f}", flush=True)
    _build_packs(ctx)
    runs: dict[str, dict[str, Any]] = {"A1_Dense_MidStack": {}, "C2_RTN45_Unrot_MidStack": {}}
    for seed in SEEDS:
        runs["A1_Dense_MidStack"][str(seed)] = _exec_arm_seed(
            ctx, "A1_Dense_MidStack", seed, mid_idx, mid_mults, [("a16", "a16", mid_names, True)]
        )

    # In-place un-rotated group-128 RTN qmax=11 on all 196 linears (BF16 storage, like the A16 cache)
    t_q = time.perf_counter()
    rtn_rel2 = 0.0
    w2 = 0.0
    with torch.no_grad():
        for n in ctx.linear_names:  # type: ignore[attr-defined]
            mod = ctx.mod_map[n]
            w = mod.weight.data.to(torch.float32)
            wq = _quantize_rtn_symmetric_torch(w, qmax=11, group_size=128)
            rtn_rel2 += float(((w - wq) ** 2).sum().item())
            w2 += float((w * w).sum().item())
            mod.weight.data.copy_(wq.to(torch.bfloat16))
            del w, wq
    rtn_info = {"n_linears": len(ctx.linear_names), "global_rel_err": math.sqrt(rtn_rel2 / max(w2, 1e-30)), "wall_s": time.perf_counter() - t_q}  # type: ignore[attr-defined]
    _svd_for(ctx, mid_names, "rtn")
    b0_rtn = _eval_model(ctx)
    print(f"  [B0_RTN45] pass={100*b0_rtn['test_exact_pass_rate']:.2f}% gt={b0_rtn['test_verified_gt_nll']:.4f} wt2={b0_rtn['wt2_test_nll']:.4f}", flush=True)
    _build_packs(ctx)
    for seed in SEEDS:
        runs["C2_RTN45_Unrot_MidStack"][str(seed)] = _exec_arm_seed(
            ctx, "C2_RTN45_Unrot_MidStack", seed, mid_idx, mid_mults, [("a16", "a16", mid_names, True), ("rtn", "rtn", mid_names, True)]
        )
    body = {
        "dense_model_safetensors_sha256": sha,
        "tokenizer_json_identical_to_siliquant": tok_eq,
        "b0_dense": b0_dense,
        "rtn45_quantization": rtn_info,
        "b0_rtn45": b0_rtn,
        "arm_runs": runs,
        "svd_mid56_rtn": {n: {"cos_max_r4": ctx.svd[f"rtn:{n}"]["cos_max_r4"]} for n in mid_names},
    }
    return _phase_finish(ctx, hdr, t0, stack, "p3", body)


# =============================================================================
# Aggregation & Law-4 verdict (pure Python)
# =============================================================================


def _load_phase(phase: str, amend_utc: str, prereg_sha: str) -> dict[str, Any]:
    doc, _ = _read_json(PHASE_FILES[phase], f"phase_{phase}")
    _require(doc.get("schema") == SCHEMA_PHASE and doc.get("phase") == phase, "PHASE_SCHEMA", phase)
    rec = doc.get("payload_sha256")
    body = {k: v for k, v in doc.items() if k != "payload_sha256"}
    _require(hashlib.sha256(s175d.canonical_json_bytes(body)).hexdigest() == rec, "PHASE_TAMPER", phase)
    _require(doc["prereg_sha256"] == prereg_sha, "PHASE_PREREG", phase)
    _require(doc["run_started_utc"] > amend_utc, "PHASE_BEFORE_AMEND", phase)
    return doc


def _arm_summary(runs: dict[str, Any], base: dict[str, Any]) -> dict[str, Any]:
    rr = [runs[str(s)] for s in SEEDS]
    gts = [float(r["test_verified_gt_nll"]) for r in rr]
    out = {
        "seed_gt_nll": gts,
        "mean_gt_nll": _mean(gts),
        "gain_vs_own_base": float(base["test_verified_gt_nll"]) - _mean(gts),
        "mean_pass": _mean([float(r["test_exact_pass_rate"]) for r in rr]),
        "mean_reward": _mean([float(r["test_verifier_reward"]) for r in rr]),
        "mean_wt2": _mean([float(r["wt2_test_nll"]) for r in rr]),
        "wt2_drift_vs_own_base": _mean([float(r["wt2_test_nll"]) for r in rr]) - float(base["wt2_test_nll"]),
        "mean_prompt_kl": _mean([float(r["post_prompt_kl_to_b0"]) for r in rr]),
        "mean_accepted_steps": _mean([float(r["accepted_total_steps"]) for r in rr]),
        "max_eval_count": max(int(r["eval_count"]) for r in rr),
        "mean_delta_w_rms": _mean([float(r["delta_w_rms"]) for r in rr]),
        "seeds_beating_base": sum(1 for g in gts if g < float(base["test_verified_gt_nll"])),
        "seed_sign_flip_p_1sided_vs_base": s175d.exact_paired_sign_flip_p_1sided([float(base["test_verified_gt_nll"]) - g for g in gts]),
        "total_wall_s": sum(float(r["wall_s"]) for r in rr),
    }
    return out


def _item_mean(runs: dict[str, Any], field: str) -> list[float]:
    rr = [runs[str(s)][field] for s in SEEDS]
    n_items = len(rr[0])
    return [_mean([r[i] for r in rr]) for i in range(n_items)]


def _tomo_stats(runs: dict[str, Any], kind: str = "a16") -> dict[str, Any]:
    per_seed = [runs[str(s)]["tomography"][kind] for s in SEEDS]
    names = [r["name"] for r in per_seed[0]]
    for ps in per_seed:
        _require([r["name"] for r in ps] == names, "TOMO_ORDER", kind)
    n_m = len(names)
    cos_m = [_mean([ps[i]["cos_dw_e"] for ps in per_seed]) for i in range(n_m)]
    null_m = [_mean([ps[i]["cos_dw_null"] for ps in per_seed]) for i in range(n_m)]
    heal_m = [_mean([ps[i]["residual_healing_frac"] for ps in per_seed]) for i in range(n_m)]
    out: dict[str, Any] = {
        "n_matrices": n_m,
        "mean_cos_dw_e": _mean(cos_m),
        "mean_cos_null": _mean(null_m),
        "mean_abs_cos_null": _mean([abs(v) for v in null_m]),
        "p_perm_1sided_cos_gt_null": mc_signflip_p_1sided([a - b for a, b in zip(cos_m, null_m)]),
        "mean_residual_healing_frac": _mean(heal_m),
        "per_seed_mean_cos": [_mean([r["cos_dw_e"] for r in ps]) for ps in per_seed],
        "n_zero_dw_entries": sum(1 for ps in per_seed for r in ps if r["zero_dw"]),
    }
    if all("cos_max_r4" in r for r in per_seed[0]):
        cmax = [per_seed[0][i]["cos_max_r4"] for i in range(n_m)]
        out["spearman_cos_vs_cos_max_r4"] = spearman_rho(cos_m, cmax)
        out["mean_proj4_frac"] = _mean([_mean([ps[i]["proj4_frac"] for ps in per_seed]) for i in range(n_m)])
        out["mean_proj16_two_sided_frac"] = _mean([_mean([ps[i]["proj16_two_sided_frac"] for ps in per_seed]) for i in range(n_m)])
        nd = [i for i, nm in enumerate(names) if (int(nm.split(".")[2]), nm.split(".")[-1]) in NEEDLES_22]
        if nd:
            out["needle_mean_cos_dw_e"] = _mean([cos_m[i] for i in nd])
            out["needle_mean_healing_frac"] = _mean([heal_m[i] for i in nd])
            out["n_needles"] = len(nd)
    out["per_matrix"] = [
        {"name": names[i], "cos_dw_e": cos_m[i], "cos_null": null_m[i], "healing_frac": heal_m[i]} for i in range(n_m)
    ]
    return out


def aggregate() -> dict[str, Any]:
    locked = verify_locked_inputs()
    amend_utc = locked["amend_registered_utc"]
    p1 = _load_phase("p1", amend_utc, locked["prereg_sha256"])
    p2 = _load_phase("p2", amend_utc, locked["prereg_sha256"])
    p3 = _load_phase("p3", amend_utc, locked["prereg_sha256"])
    ref = pinned_s175d_reference(locked["s175d_verdict"])
    prep, _ = _read_json(CPU_PREP_JSON, "cpu_prep")

    b0a = p1["b0_a16"]
    b0d = p3["b0_dense"]
    b0r = p3["b0_rtn45"]
    arms_runs = {**p1["arm_runs"], **p2["arm_runs"], **p3["arm_runs"]}
    base_of = {
        "B2_A16_MidStack": b0a, "B3_A16_EdgeOnly_14L": b0a, "B4_A16_InvCurvature_28L": b0a,
        "C1_A16_InLoop_PIWL_14L": b0a, "D1_SVDInit_MidStack_ES": b0a,
        "A1_Dense_MidStack": b0d, "C2_RTN45_Unrot_MidStack": b0r,
    }
    summ = {a: _arm_summary(arms_runs[a], base_of[a]) for a in base_of}
    tomo = {
        "B2_A16_MidStack": _tomo_stats(arms_runs["B2_A16_MidStack"]),
        "A1_Dense_MidStack_vs_E_A16_control": _tomo_stats(arms_runs["A1_Dense_MidStack"]),
        "B3_A16_EdgeOnly_14L_edge": _tomo_stats(arms_runs["B3_A16_EdgeOnly_14L"], "a16_edge"),
        "B4_A16_InvCurvature_28L_mid": _tomo_stats(arms_runs["B4_A16_InvCurvature_28L"]),
        "B4_A16_InvCurvature_28L_edge": _tomo_stats(arms_runs["B4_A16_InvCurvature_28L"], "a16_edge"),
        "C1_A16_InLoop_PIWL_14L_effective": _tomo_stats(arms_runs["C1_A16_InLoop_PIWL_14L"]),
        "D1_SVDInit_MidStack_ES_total": _tomo_stats(arms_runs["D1_SVDInit_MidStack_ES"]),
        "C2_RTN45_vs_E_RTN45_own": _tomo_stats(arms_runs["C2_RTN45_Unrot_MidStack"], "rtn"),
        "C2_RTN45_vs_E_A16": _tomo_stats(arms_runs["C2_RTN45_Unrot_MidStack"]),
    }

    # cos_max_r4 live-vs-pinned parity
    pl = prep["siliquant_a16_residual_tomography"]["per_layer_attn"]
    parity_max = 0.0
    for n, v in p1["svd_mid56"].items():
        l_id = int(n.split(".")[2])
        pr = n.split(".")[-1]
        parity_max = max(parity_max, abs(float(v["cos_max_r4"]) - float(pl[l_id]["projs"][pr]["cos_max_r4"])))
    cos_parity_ok = parity_max < COS_MAX_PARITY_TOL

    def _boot(diffs: list[float], off: int) -> dict[str, Any]:
        return s175d.paired_bootstrap_and_perm_items(diffs, seed=s175d.BOOTSTRAP_SEED + 1790 + off)

    it = {a: _item_mean(arms_runs[a], "test_item_gt_nlls") for a in base_of}
    item_tests = {
        "B2_minus_A1_gain_excess": _boot(
            [(x - y) - (u - v) for x, y, u, v in zip(b0a["test_item_gt_nlls"], it["B2_A16_MidStack"], b0d["test_item_gt_nlls"], it["A1_Dense_MidStack"])], 1
        ),
        "B3_minus_B2_gt": _boot([a - b for a, b in zip(it["B3_A16_EdgeOnly_14L"], it["B2_A16_MidStack"])], 2),
        "B2_minus_C1_gt": _boot([a - b for a, b in zip(it["C1_A16_InLoop_PIWL_14L"], it["B2_A16_MidStack"])], 3),
        "C2_minus_B2_gt": _boot([a - b for a, b in zip(it["C2_RTN45_Unrot_MidStack"], it["B2_A16_MidStack"])], 4),
        "B2_minus_D1_gt": _boot([a - b for a, b in zip(it["B2_A16_MidStack"], it["D1_SVDInit_MidStack_ES"])], 5),
        "B0_minus_D0a_gt": _boot([a - b for a, b in zip(b0a["test_item_gt_nlls"], p2["zero_shot_svd_heal"]["D0a_ZS_SVD4_Mid13"]["test_item_gt_nlls"])], 6),
    }

    g_a = gate_q73a({
        "gain_b2": summ["B2_A16_MidStack"]["gain_vs_own_base"],
        "gain_a1": summ["A1_Dense_MidStack"]["gain_vs_own_base"],
        "gt_b0_a16": b0a["test_verified_gt_nll"],
        "gt_b0_dense": b0d["test_verified_gt_nll"],
        "cos_mean_b2": tomo["B2_A16_MidStack"]["mean_cos_dw_e"],
        "p_perm_b2": tomo["B2_A16_MidStack"]["p_perm_1sided_cos_gt_null"],
        "rho_b2": tomo["B2_A16_MidStack"]["spearman_cos_vs_cos_max_r4"],
    })
    s2, s3, s4 = summ["B2_A16_MidStack"], summ["B3_A16_EdgeOnly_14L"], summ["B4_A16_InvCurvature_28L"]
    g_b = gate_q73b({
        "seed_gt_b2": s2["seed_gt_nll"], "seed_gt_b3": s3["seed_gt_nll"],
        "gt_b2": s2["mean_gt_nll"], "gt_b3": s3["mean_gt_nll"], "pass_b2": s2["mean_pass"], "pass_b3": s3["mean_pass"],
        "wt2_b2": s2["mean_wt2"], "wt2_b3": s3["mean_wt2"], "drift_b2": s2["wt2_drift_vs_own_base"], "drift_b3": s3["wt2_drift_vs_own_base"],
        "gain_b2": s2["gain_vs_own_base"], "gain_b3": s3["gain_vs_own_base"], "gain_b4": s4["gain_vs_own_base"],
        "drift_b4": s4["wt2_drift_vs_own_base"],
        "b1_primary_gain": ref["b1"]["gt_gain"], "b1_primary_drift": ref["b1"]["wt2_drift"],
        "b1_sensitivity_gain": B1_SENSITIVITY_STATED["gt_gain"], "b1_sensitivity_drift": B1_SENSITIVITY_STATED["wt2_drift"],
    })
    c1r = arms_runs["C1_A16_InLoop_PIWL_14L"]
    flip_c1 = _mean([float(c1r[str(s)]["piwl_final_int_flip_frac"]) for s in SEEDS])
    s_c1, s_c2 = summ["C1_A16_InLoop_PIWL_14L"], summ["C2_RTN45_Unrot_MidStack"]
    g_c = gate_q73c({
        "gain_b2": s2["gain_vs_own_base"], "gain_c1": s_c1["gain_vs_own_base"], "flip_frac_c1": flip_c1,
        "pass_c1": s_c1["mean_pass"], "pass_b2": s2["mean_pass"],
        "wt2_b0_a16": b0a["wt2_test_nll"], "wt2_b0_rtn": b0r["wt2_test_nll"],
        "gt_b0_a16": b0a["test_verified_gt_nll"], "gt_b0_rtn": b0r["test_verified_gt_nll"],
        "gt_b2": s2["mean_gt_nll"], "gt_c2": s_c2["mean_gt_nll"], "pass_c2": s_c2["mean_pass"],
        "wt2_b2": s2["mean_wt2"], "wt2_c2": s_c2["mean_wt2"],
    })
    zs = p2["zero_shot_svd_heal"]
    s_d1 = summ["D1_SVDInit_MidStack_ES"]
    g_d = gate_q73d({
        "d0a_wt2_delta": zs["D0a_ZS_SVD4_Mid13"]["wt2_test_nll"] - b0a["wt2_test_nll"],
        "d0a_gt_delta": zs["D0a_ZS_SVD4_Mid13"]["test_verified_gt_nll"] - b0a["test_verified_gt_nll"],
        "d0b_wt2_delta": zs["D0b_ZS_SVD4_All22"]["wt2_test_nll"] - b0a["wt2_test_nll"],
        "d0b_gt_delta": zs["D0b_ZS_SVD4_All22"]["test_verified_gt_nll"] - b0a["test_verified_gt_nll"],
        "seed_gt_d1": s_d1["seed_gt_nll"], "seed_gt_b2": s2["seed_gt_nll"],
        "wt2_d1": s_d1["mean_wt2"], "wt2_b2": s2["mean_wt2"],
    })
    gap_wt2 = b0a["wt2_test_nll"] - b0d["wt2_test_nll"]
    gap_gt = b0a["test_verified_gt_nll"] - b0d["test_verified_gt_nll"]
    for tag in ("D0a_ZS_SVD4_Mid13", "D0b_ZS_SVD4_All22"):
        g_d[f"diag_{tag}_wt2_gap_heal_frac"] = ((b0a["wt2_test_nll"] - zs[tag]["wt2_test_nll"]) / gap_wt2) if gap_wt2 > 0 else None
        g_d[f"diag_{tag}_gt_gap_heal_frac"] = ((b0a["test_verified_gt_nll"] - zs[tag]["test_verified_gt_nll"]) / gap_gt) if gap_gt > 0 else None

    mech = decision_matrix(g_a["verdict"], g_b["verdict"], g_c["voronoi_verdict"])
    repl = {str(s): s2["seed_gt_nll"][i] - ref["b2"]["seed_gt_nll"][str(s)] for i, s in enumerate(SEEDS)}
    repl_ok = all(abs(v) <= REPLICATION_TOL for v in repl.values())
    parity = p2["b0_a16_parity"]["test_verified_gt_nll"] - b0a["test_verified_gt_nll"]
    phases = {"p1": p1, "p2": p2, "p3": p3}
    gov = {
        k: {
            "total_wall_clock_s": v["total_wall_clock_s"],
            "within_12min_budget": v["within_12min_budget"],
            "overall_peak_vram_mib": v["peak_vram_mib"]["overall_peak"],
            "nvidia_smi_peak_used_sampled_mib": v["peak_vram_mib"]["nvidia_smi_peak_used_sampled"],
            "vram_under_cap": v["peak_vram_mib"]["overall_peak"] < VRAM_CAP_MIB,
            "post_syndromes": v["post_syndromes"],
            "residual_provider_syndrome_errors": v["residual_provider_syndrome_errors"],
            "run_started_utc": v["run_started_utc"],
        }
        for k, v in phases.items()
    }
    c1_commits = [c for s in SEEDS for c in c1r[str(s)]["commit_log"]]
    tot_syn = sum(
        int((v["post_syndromes"] or {}).get("total_syndrome_errors", 0)) + int(v["residual_provider_syndrome_errors"]) for v in phases.values()
    ) + sum(int(c["committed_syndrome_errors"]) for c in c1_commits) + int(p1["model_load"]["pre_syndromes"]["total_syndrome_errors"]) + int(
        p2["model_load"]["pre_syndromes"]["total_syndrome_errors"]
    )
    governance_ok = (
        all(g["within_12min_budget"] and g["vram_under_cap"] for g in gov.values())
        and tot_syn == 0
        and p2["lattice_validation"]["decode_shipped_mismatch_entries"] == 0
    )
    doc: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "prereg_id": PREREG_ID,
        "amendment_id": AMEND_ID,
        "prereg_sha256": locked["prereg_sha256"],
        "amend1_sha256": locked["amend_sha256"],
        "amend1_registered_utc": amend_utc,
        "mechanism_prep_sha256": locked["mechanism_prep_sha256"],
        "pinned_anchors_sha256": locked["anchors_verified"],
        "anchor_errata_disclosed": locked["anchor_errata_disclosed"],
        "phase_payload_sha256": {k: v["payload_sha256"] for k, v in phases.items()},
        "script_sha256_at_run": {k: v["script_sha256"] for k, v in phases.items()},
        "energy_power_status": ENERGY_CLAIM,
        "weights_inside_expedition": 0,
        "zero_backprop_activations": True,
        "governance": {
            "per_phase": gov,
            "total_gpu_wall_s": sum(float(v["total_wall_clock_s"]) for v in phases.values()),
            "total_secded_syndromes": tot_syn,
            "lattice_validation": p2["lattice_validation"],
            "piwl_cache_restored_exactly": p2["piwl_cache_restored_exactly"],
            "governance_pass": governance_ok,
        },
        "bases": {
            "B0_A16": {k: b0a[k] for k in ("test_exact_pass_rate", "test_verifier_reward", "test_verified_gt_nll", "wt2_test_nll")},
            "B0_A16_p2_parity": {k: p2["b0_a16_parity"][k] for k in ("test_exact_pass_rate", "test_verified_gt_nll", "wt2_test_nll")},
            "B0_Dense": {k: b0d[k] for k in ("test_exact_pass_rate", "test_verifier_reward", "test_verified_gt_nll", "wt2_test_nll")},
            "B0_RTN45": {k: b0r[k] for k in ("test_exact_pass_rate", "test_verifier_reward", "test_verified_gt_nll", "wt2_test_nll")},
            "D0a_ZS_SVD4_Mid13": {k: zs["D0a_ZS_SVD4_Mid13"][k] for k in ("test_exact_pass_rate", "test_verified_gt_nll", "wt2_test_nll")},
            "D0b_ZS_SVD4_All22": {k: zs["D0b_ZS_SVD4_All22"][k] for k in ("test_exact_pass_rate", "test_verified_gt_nll", "wt2_test_nll")},
            "rtn45_quantization": p3["rtn45_quantization"],
        },
        "s175d_pinned_reference": ref,
        "arm_summaries": summ,
        "tomography": tomo,
        "c1_piwl": {
            "mean_final_int_flip_frac_L10_23": flip_c1,
            "per_seed_final_flip_frac": [c1r[str(s)]["piwl_final_int_flip_frac"] for s in SEEDS],
            "n_commits": len(c1_commits),
            "commits": c1_commits,
        },
        "item_level_tests": item_tests,
        "cos_max_r4_live_vs_pinned_max_abs_diff": parity_max,
        "cos_max_r4_parity_ok": cos_parity_ok,
        "replication_anchor": {"per_seed_b2_minus_s175d": repl, "tol": REPLICATION_TOL, "pass": repl_ok,
                               "flag": None if repl_ok else "REPLICATION_FAIL"},
        "cross_invocation_parity": {"b0_a16_gt_p2_minus_p1": parity, "tol": PARITY_B0_TOL,
                                    "flag": None if abs(parity) <= PARITY_B0_TOL else "PARITY_DRIFT"},
        "kill_gates": {"EXP-Q73a": g_a, "EXP-Q73b": g_b, "EXP-Q73c": g_c, "EXP-Q73d_AMEND1": g_d},
        "gate_verdicts": {
            "KG-Q73a": g_a["verdict"],
            "KG-Q73b": g_b["verdict"] + (" [READING_SENSITIVE]" if g_b["reading_sensitive"] else ""),
            "KG-Q73c-VORONOI": g_c["voronoi_verdict"],
            "KG-Q73c-BLOCKH4": g_c["blockh4_verdict"],
            "KG-Q73d-ZS-HEAL": g_d["zs_heal_verdict_d0a"],
            "KG-Q73d-ES": g_d["es_verdict"],
        },
        "mechanism_attribution": mech,
        "overall_stage1_verdict": ("GOVERNANCE_FAIL" if not governance_ok else mech),
        "aggregated_utc": _utc_now(),
    }
    doc["payload_sha256"] = hashlib.sha256(s175d.canonical_json_bytes(doc)).hexdigest()
    doc["verdict_sha256"] = hashlib.sha256(s175d.pretty_json_bytes(doc)).hexdigest()
    s175d.atomic_write_bytes_nofollow(VERDICT_PATH, s175d.pretty_json_bytes(doc), "STAGE1_VERDICT.json")
    s175d.atomic_write_bytes_nofollow(REPORT_PATH, render_report(doc).encode("utf-8"), "STAGE1_REPORT.md")
    return doc


def check_verdict_file(path_obj: Path) -> dict[str, Any]:
    doc, _ = _read_json(path_obj, "verdict")
    _require(doc.get("schema") == SCHEMA_VERDICT and doc.get("track_id") == TRACK_ID, "BAD_SCHEMA", "schema/track")
    _require(doc.get("energy_power_status") == ENERGY_CLAIM and doc.get("weights_inside_expedition") == 0, "BAD_GOV", "gov")
    _require(doc.get("zero_backprop_activations") is True, "BAD_BWD", "bwd flag")
    locked = verify_locked_inputs()
    _require(doc.get("prereg_sha256") == locked["prereg_sha256"] and doc.get("amend1_sha256") == locked["amend_sha256"], "PIN", "pins")
    vsha = doc.get("verdict_sha256")
    psha = doc.get("payload_sha256")
    no_v = {k: v for k, v in doc.items() if k != "verdict_sha256"}
    _require(hashlib.sha256(s175d.pretty_json_bytes(no_v)).hexdigest() == vsha, "VERDICT_SHA", "tampered verdict")
    no_p = {k: v for k, v in no_v.items() if k != "payload_sha256"}
    _require(hashlib.sha256(s175d.canonical_json_bytes(no_p)).hexdigest() == psha, "PAYLOAD_SHA", "tampered payload")
    g = doc["kill_gates"]
    mech = decision_matrix(g["EXP-Q73a"]["verdict"], g["EXP-Q73b"]["verdict"], g["EXP-Q73c"]["voronoi_verdict"])
    _require(mech == doc["mechanism_attribution"], "MECH_MISMATCH", "recomputed attribution differs")
    for ph, p_sha in doc["phase_payload_sha256"].items():
        pdoc, _ = _read_json(PHASE_FILES[ph], f"phase_{ph}")
        _require(pdoc.get("payload_sha256") == p_sha, "PHASE_PIN", ph)
    return {"status": "OK", "overall_stage1_verdict": doc["overall_stage1_verdict"], "payload_sha256": psha, "verdict_sha256": vsha}


def _f(v: Any, nd: int = 4) -> str:
    if v is None:
        return "n/a"
    if isinstance(v, bool):
        return "yes" if v else "no"
    if isinstance(v, (int, float)):
        return f"{float(v):+.{nd}f}" if nd >= 0 else str(v)
    return str(v)


def render_report(doc: dict[str, Any]) -> str:
    s = doc["arm_summaries"]
    b = doc["bases"]
    t = doc["tomography"]
    g = doc["kill_gates"]
    gv = doc["governance"]
    L: list[str] = []
    L.append("# Track S179 Stage-1 Report — `EXP-Q73a/b/c` + Amendment-1 `EXP-Q73d` (Live RTX 3080)")
    L.append("")
    L.append(f"- **Parent prereg (unmutated):** `PREREG_W22_LORA_A16_TOMOGRAPHY.json` `{doc['prereg_sha256'][:16]}...`")
    L.append(f"- **Amendment-1:** `PREREG_W22_LORA_A16_AMEND1.json` `{doc['amend1_sha256'][:16]}...` registered `{doc['amend1_registered_utc']}` (before all GPU phases: "
             + ", ".join(f"{k} `{v['run_started_utc']}`" for k, v in gv["per_phase"].items()) + ")")
    L.append(f"- **Verdict payload:** `{doc['payload_sha256'][:16]}...`; energy `{doc['energy_power_status']}`; `WEIGHTS=0` in expedition; `0 B` backprop.")
    L.append(f"- **Mechanism attribution (programmatic decision matrix):** **`{doc['mechanism_attribution']}`**; overall: **`{doc['overall_stage1_verdict']}`**")
    L.append("")
    L.append("## 1. Gate verdicts (Law-4, strictly programmatic)")
    L.append("")
    L.append("| Gate | Verdict |")
    L.append("|---|---|")
    for k, v in doc["gate_verdicts"].items():
        L.append(f"| `{k}` | **`{v}`** |")
    L.append("")
    L.append("## 2. Bases (zero-shot)")
    L.append("")
    L.append("| Base | Pass@1 | GT NLL | WT2 NLL |")
    L.append("|---|---:|---:|---:|")
    for k in ("B0_A16", "B0_A16_p2_parity", "B0_Dense", "B0_RTN45", "D0a_ZS_SVD4_Mid13", "D0b_ZS_SVD4_All22"):
        v = b[k]
        L.append(f"| `{k}` | {100*v['test_exact_pass_rate']:.2f}% | {v['test_verified_gt_nll']:.4f} | {v['wt2_test_nll']:.4f} |")
    L.append("")
    L.append("## 3. Trained arms (3 seeds 1751-1753, identical S175d ES protocol, eta=0.002)")
    L.append("")
    L.append("| Arm | seed GT NLL | mean GT | gain vs own base | Pass@1 | WT2 | WT2 drift | pKL | acc | evals<= |")
    L.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for k, v in s.items():
        seeds = "/".join(f"{x:.4f}" for x in v["seed_gt_nll"])
        L.append(
            f"| `{k}` | {seeds} | {v['mean_gt_nll']:.4f} | {v['gain_vs_own_base']:+.4f} | {100*v['mean_pass']:.2f}% | "
            f"{v['mean_wt2']:.4f} | {v['wt2_drift_vs_own_base']:+.4f} | {v['mean_prompt_kl']:.4f} | {v['mean_accepted_steps']:.2f} | {v['max_eval_count']} |"
        )
    ref = doc["s175d_pinned_reference"]
    L.append(f"| `B1_Uniform_28L` (pinned S175d, primary) | " + "/".join(f"{x:.4f}" for x in ref["b1"]["seed_gt_nll"].values())
             + f" | {ref['b1']['mean_gt_nll']:.4f} | {ref['b1']['gt_gain']:+.4f} | {100*ref['b1']['mean_pass']:.2f}% | n/a | {ref['b1']['wt2_drift']:+.4f} | {ref['b1']['prompt_kl']:.4f} | n/a | n/a |")
    L.append("")
    L.append("## 4. Residual tomography `cos(dW_l, E_l)`, `E_l = W_BF16 - W_A16` (FP32, exact)")
    L.append("")
    L.append("| Arm / matrix set | n | mean cos(dW,E) | mean cos null | p_perm (1-sided) | Spearman vs cos_max_r4 | proj4 frac | healing frac | needle cos |")
    L.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for k, v in t.items():
        L.append(
            f"| `{k}` | {v['n_matrices']} | {v['mean_cos_dw_e']:+.5f} | {v['mean_cos_null']:+.5f} | {v['p_perm_1sided_cos_gt_null']:.4g} | "
            f"{_f(v.get('spearman_cos_vs_cos_max_r4'), 3)} | {_f(v.get('mean_proj4_frac'), 4)} | {v['mean_residual_healing_frac']:+.6f} | {_f(v.get('needle_mean_cos_dw_e'), 4)} |"
        )
    L.append("")
    L.append(f"- cos_max_r4 live-vs-pinned CPU prep parity: max |Δ| = {doc['cos_max_r4_live_vs_pinned_max_abs_diff']:.2e} (ok={doc['cos_max_r4_parity_ok']}).")
    L.append("")
    L.append("## 5. Per-gate evidence")
    L.append("")
    a = g["EXP-Q73a"]
    L.append(f"- **`EXP-Q73a` (H-QERR) -> `{a['verdict']}`**: excess gain B2-A1 = {a['excess_gain_b2_minus_a1']:+.4f} (need >= +0.015: {_f(a['cond_excess_ge_0p015'])}); "
             f"B0 GT gap A16-Dense = {a['gt_gap_b0_a16_minus_b0_dense_clamped']:.4f}, closure frac = {_f(a['closure_frac'], 3)} (>= 50%: {_f(a['cond_closure_ge_50pct'])}); "
             f"cos >= 0.05: {_f(a['cond_cos_ge_0p05'])}; p < 0.01: {_f(a['cond_p_perm_lt_0p01'])}; rho >= 0.30: {_f(a['cond_rho_ge_0p30'])}. "
             f"Falsifier: A1 >= 85% of B2 (or within 0.010): {_f(a['fals_a1_ge_85pct_or_within_0p010'])}; cos < 0.02: {_f(a['fals_cos_lt_0p02'])}.")
    bb = g["EXP-Q73b"]
    pb = bb["primary_b1_from_pinned_verdict"]
    sb = bb["sensitivity_b1_parent_stated"]
    L.append(f"- **`EXP-Q73b` (H-SNR-LAMINAR) -> `{bb['verdict']}`** (reading-sensitive: {_f(bb['reading_sensitive'])}; sensitivity reading -> `{sb['verdict']}`): "
             f"per-seed GT(B3)-GT(B2) = {', '.join(f'{x:+.4f}' for x in pb['per_seed_gt_b3_minus_b2'])} (strict 3/3 >= 0.015: {_f(pb['snr_b2_beats_b3_3of3_ge_0p015_strict'])}); "
             f"WT2(B3) > WT2(B2)+0.015: {_f(pb['snr_wt2_b3_gt_wt2_b2_plus_0p015'])}; B4 drift <= 0.055: {_f(pb['snr_b4_wt2_drift_le_0p055'])}; B4 gain > B1 ({pb['b1_gain_used']:.4f}): {_f(pb['snr_b4_gain_gt_b1'])}; "
             f"PURE-DP: {_f(pb['kg_pure_dp'])}; falsifier B3>=B2: {_f(pb['fals_b3_ge_b2_gt_and_pass_with_le_drift'])}; falsifier B4<B1: {_f(pb['fals_b4_worse_gt_and_higher_drift_than_b1'])}.")
    c = g["EXP-Q73c"]
    L.append(f"- **`EXP-Q73c` (H-VORONOI-DECOUPLE) -> Voronoi `{c['voronoi_verdict']}`, Block-H4 `{c['blockh4_verdict']}`**: C1 retention of B2 gain = {_f(c['c1_retention_of_b2_gain'], 3)}; "
             f"final integer flip frac (L10..23) = {doc['c1_piwl']['mean_final_int_flip_frac_L10_23']:.3e} over {doc['c1_piwl']['n_commits']} commits; "
             f"B0_A16 beats B0_RTN45 (WT2 & GT): {_f(c['bh4_b0_a16_beats_b0_rtn45_wt2_and_gt'])}; B2 beats C2: {_f(c['bh4_b2_beats_c2'])}; C2 dominates B2: {_f(c['bh4_fals_c2_beats_b2_gt_pass_wt2'])}.")
    d = g["EXP-Q73d_AMEND1"]
    L.append(f"- **`EXP-Q73d` (Amendment-1 SVD residual init) -> zero-shot `{d['zs_heal_verdict_d0a']}` (D0b reported `{d['zs_heal_verdict_d0b_reported']}`), post-ES `{d['es_verdict']}`**: "
             f"mean GT(D1)-GT(B2) = {d['mean_gt_d1_minus_b2']:+.4f}, seeds D1 better = {d['seeds_d1_better']}/3, WT2(D1)-WT2(B2) = {d['wt2_d1_minus_b2']:+.4f}; "
             f"D0a heals {_f(d.get('diag_D0a_ZS_SVD4_Mid13_wt2_gap_heal_frac'), 3)} of the WT2 A16->Dense gap and {_f(d.get('diag_D0a_ZS_SVD4_Mid13_gt_gap_heal_frac'), 3)} of the GT gap; additivity ratio = {_f(d['diag_additivity_ratio'], 3)}.")
    L.append("")
    L.append("## 6. Item-level paired tests (128 test items, seed-mean, seeded bootstrap)")
    L.append("")
    L.append("| Contrast | mean diff | 95% CI | p_perm 2-sided |")
    L.append("|---|---:|---|---:|")
    for k, v in doc["item_level_tests"].items():
        L.append(f"| `{k}` | {v['mean_diff']:+.4f} | [{v['ci95_lo']:+.4f}, {v['ci95_hi']:+.4f}] | {v['p_perm_2sided']:.4f} |")
    L.append("")
    L.append("## 7. Governance, replication, parity")
    L.append("")
    for k, v in gv["per_phase"].items():
        L.append(f"- `{k}`: wall {v['total_wall_clock_s']:.1f} s (<= 720: {_f(v['within_12min_budget'])}), torch peak {v['overall_peak_vram_mib']:.0f} MiB, "
                 f"nvidia-smi sampled peak {v['nvidia_smi_peak_used_sampled_mib']} MiB (< 6656: {_f(v['vram_under_cap'])}).")
    L.append(f"- Total GPU wall across 3 invocations: {gv['total_gpu_wall_s']:.1f} s ({gv['total_gpu_wall_s']/60.0:.2f} min); the 12-min cap is per invocation (parent `max_wall_clock_min_per_run`, Amendment-1 B).")
    L.append(f"- SECDED: total {gv['total_secded_syndromes']} syndromes (shipped buffers pre/post, residual provider decodes, every C1 committed lattice point). Lattice decode of shipped weights: {gv['lattice_validation']['decode_shipped_mismatch_entries']} mismatches over {gv['lattice_validation']['n_blocks']:,} blocks; dequant replica max |Δ| = {gv['lattice_validation']['y_to_w_vs_module_dequant_max_abs_diff']}.")
    r = doc["replication_anchor"]
    L.append(f"- S175d B2 replication (per-seed |Δ| <= 0.005): " + ", ".join(f"{k}: {v:+.4f}" for k, v in r["per_seed_b2_minus_s175d"].items()) + f" -> pass={_f(r['pass'])}.")
    p = doc["cross_invocation_parity"]
    L.append(f"- B0_A16 cross-invocation parity GT(P2)-GT(P1) = {p['b0_a16_gt_p2_minus_p1']:+.6f} (tol 0.002, flag={p['flag']}).")
    L.append("- Disclosed pre-data errata (Amendment-1 A): S175d script sha one-char transcription in parent (verified actual = S175d self-recorded sha); receipt path root; B1 3-seed values recomputed from the pinned verdict (parent numbers used as sensitivity reading); 13 (not 12) mid-stack needles under the parent's cos >= 0.45 rule.")
    L.append("- Synthetic data: none. All arms run on the real cached Qwen2.5-1.5B BF16 snapshot, the shipped SiliQuant A16 release, and real un-rotated RTN-4.5 of the same BF16 weights.")
    L.append("")
    return "\n".join(L) + "\n"


# =============================================================================
# CLI
# =============================================================================


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="s179_gpu_tomography.py", description="Track S179 Stage-1 GPU tomography", allow_abbrev=False)
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true")
    grp.add_argument("--run-live-gpu", choices=("p1", "p2", "p3"), default=None)
    grp.add_argument("--aggregate", action="store_true")
    grp.add_argument("--check", type=str, default=None)
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2
    try:
        if args.cpu_selftest:
            sys.stdout.write(s175d.pretty_json_bytes(run_cpu_selftest()).decode("utf-8"))
            return 0
        if args.run_live_gpu is not None:
            fn = {"p1": run_phase_p1, "p2": run_phase_p2, "p3": run_phase_p3}[args.run_live_gpu]
            out = fn()
            sys.stdout.write(
                s175d.pretty_json_bytes(
                    {"phase": out["phase"], "wall_s": out["total_wall_clock_s"], "peak_vram_mib": out["peak_vram_mib"],
                     "payload_sha256": out["payload_sha256"]}
                ).decode("utf-8")
            )
            return 0
        if args.aggregate:
            out = aggregate()
            sys.stdout.write(
                s175d.pretty_json_bytes(
                    {"gate_verdicts": out["gate_verdicts"], "mechanism_attribution": out["mechanism_attribution"],
                     "overall_stage1_verdict": out["overall_stage1_verdict"], "payload_sha256": out["payload_sha256"]}
                ).decode("utf-8")
            )
            return 0
        if args.check is not None:
            sys.stdout.write(s175d.pretty_json_bytes(check_verdict_file(Path(args.check))).decode("utf-8"))
            return 0
        return 2
    except (S179Error, s175d.S175dError) as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
