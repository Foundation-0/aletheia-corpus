#!/usr/bin/env python3
"""Track S132b (PREREG-S132-AMENDMENT2): SO(d) Cayley Geodesic Step Retraction + Weft 16 B Rollback.

Live RTX 3080 Zone-B benchmark on real pretrained `HuggingFaceTB/SmolLM2-360M` (FP32,
offline HF cache) and real `Salesforce/wikitext-2-raw-v1` prose across `n = 5` seeds
`[0, 1, 2, 3, 4]` (`df = 4` exact closed-form paired Student-t) comparing 4 CS-08
parameter-matched arms plus an untrained `Gen-0` control:
  - Arm_A_Naive_Additive_DeltaW:          W' = (I + U V^T) W
  - Arm_B_Projected_Additive_FlowNull:    W' = (I + P_perp U V^T P_perp) W
  - Arm_C_Cayley_Tangent_Unprojected:     W' = Cayley(U V^T - V U^T) W
  - Arm_D_Cayley_FlowNull_Retract_Weft16B: W' = Cayley(gamma * P_perp (U V^T - V U^T) P_perp) W
      with exact SO(d) geodesic step retraction gamma in {1.0, 0.5, 0.25} (<= 2 retractions
      only when a clean edit passes finite/shell/B0/reserve-gain and fails ONLY KL <= 0.005)
      + frozen specialist editor (SHA-256 pinned) + atomic Weft 16 B Pi_{t0} rollback.

Standing telemetry scope policy: Zone-B receipts bind source SHA-256, determinism pins,
and functional/accuracy/KL-drift/shell-norm/rollback provenance only (zero laptop energy claims).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import random
import struct
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    import torch
    import torch.nn.functional as F

    HAS_TORCH = True
except Exception:
    HAS_TORCH = False


WEFT_PI_T0_BYTES = 16
UNIT_SPINOR_N2_TOL = 0.0009765625  # Exact dyadic 1/1024 (Moissanite-Labs/weft#233)
KL_GATE_MAX_NATS = 0.005
SHELL_NORM_MAX_ERR = 1e-5
EDIT_LAYERS: Tuple[int, ...] = (29, 30, 31)
EDIT_RANK = 16
FLOW_RANK = 320
SEEDS_DEFAULT: Tuple[int, ...] = (0, 1, 2, 3, 4)
RETRACTION_GAMMAS: Tuple[float, ...] = (0.5, 0.25)
SMOL_SNAPSHOT = "f8027fd0eaeea54caa13c31d31b9fdc459c38b49"
WIKITEXT_SNAPSHOT = "b08601e04326c79dfdd32d625aee71d232d685c3"

ARMS: Tuple[str, ...] = (
    "Arm_A_Naive_Additive_DeltaW",
    "Arm_B_Projected_Additive_FlowNull",
    "Arm_C_Cayley_Tangent_Unprojected",
    "Arm_D_Cayley_FlowNull_Retract_Weft16B",
)

ROUND_NAMES: Tuple[str, ...] = (
    "R1_phase",
    "R2_unit_scale",
    "R3_logic",
    "R4_compass",
    "R5_chrono",
    "R6_triage",
)

LABEL_SETS: Dict[str, Tuple[str, ...]] = {
    "R1_phase": (" Solid", " Liquid", " Gas"),
    "R2_unit_scale": (" Small", " Large"),
    "R3_logic": (" True", " False"),
    "R4_compass": (" North", " East", " South", " West"),
    "R5_chrono": (" First", " Second"),
    "R6_triage": (" Low", " Medium", " High"),
}


class S132bError(Exception):
    """Typed fail-closed error for Track S132b."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S132bError(code, message)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Weft 16 B Pi_{t0} Holonomy Checkpoint & Rollback
# ---------------------------------------------------------------------------

def _finite_f32(val: Any, code: str, name: str) -> float:
    require_ok(
        isinstance(val, (int, float)) and not isinstance(val, bool),
        code,
        f"{name} must be finite real number",
    )
    try:
        packed = struct.pack("<f", float(val))
    except OverflowError as exc:
        raise S132bError(code, f"{name} overflows float32") from exc
    out = struct.unpack("<f", packed)[0]
    require_ok(math.isfinite(out), code, f"{name} must be finite float32")
    return out


def cayley_su2_f32(wx: float, wy: float, wz: float) -> Tuple[float, float, float, float]:
    x = _finite_f32(wx, "NON_FINITE_OMEGA", "wx")
    y = _finite_f32(wy, "NON_FINITE_OMEGA", "wy")
    z = _finite_f32(wz, "NON_FINITE_OMEGA", "wz")
    n2 = x * x + y * y + z * z
    inv = 1.0 / (1.0 + n2)
    s = 2.0 * inv
    return (
        _finite_f32((1.0 - n2) * inv, "NON_FINITE_SPINOR", "qw"),
        _finite_f32(s * x, "NON_FINITE_SPINOR", "qx"),
        _finite_f32(s * y, "NON_FINITE_SPINOR", "qy"),
        _finite_f32(s * z, "NON_FINITE_SPINOR", "qz"),
    )


def quat_mul_f32(p: Sequence[float], q: Sequence[float]) -> Tuple[float, float, float, float]:
    require_ok(len(p) == 4 and len(q) == 4, "SPINOR_ARITY_BAD", "quaternions must have len 4")
    pw, px, py, pz = (_finite_f32(c, "NON_FINITE_SPINOR", "p") for c in p)
    qw, qx, qy, qz = (_finite_f32(c, "NON_FINITE_SPINOR", "q") for c in q)
    r0 = pw * qw - px * qx - py * qy - pz * qz
    r1 = pw * qx + px * qw + py * qz - pz * qy
    r2 = pw * qy - px * qz + py * qw + pz * qx
    r3 = pw * qz + px * qy - py * qx + pz * qw
    n2 = r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3
    require_ok(n2 > 0.0, "ZERO_SPINOR", "quaternion norm squared must be > 0")
    sc = 0.5 * (3.0 - n2)
    return (
        _finite_f32(r0 * sc, "NON_FINITE_SPINOR", "r0"),
        _finite_f32(r1 * sc, "NON_FINITE_SPINOR", "r1"),
        _finite_f32(r2 * sc, "NON_FINITE_SPINOR", "r2"),
        _finite_f32(r3 * sc, "NON_FINITE_SPINOR", "r3"),
    )


def pack_pi_t0_16b(u_spinor: Sequence[float]) -> bytes:
    require_ok(isinstance(u_spinor, (list, tuple)) and len(u_spinor) == 4, "PI_T0_ARITY_BAD", "need 4 floats")
    vals = tuple(_finite_f32(c, "PI_T0_NONFINITE", "u_spinor") for c in u_spinor)
    n2 = vals[0] * vals[0] + vals[1] * vals[1] + vals[2] * vals[2] + vals[3] * vals[3]
    require_ok(abs(n2 - 1.0) <= UNIT_SPINOR_N2_TOL, "PI_T0_NOT_UNIT_SPINOR", f"n2={n2}")
    return struct.pack("<4f", vals[0], vals[1], vals[2], vals[3])


def unpack_pi_t0_16b(raw: bytes) -> Tuple[float, float, float, float]:
    require_ok(isinstance(raw, (bytes, bytearray)) and len(raw) == WEFT_PI_T0_BYTES, "PI_T0_SIZE_BAD", "need 16 B")
    qw, qx, qy, qz = struct.unpack("<4f", raw)
    require_ok(
        math.isfinite(qw) and math.isfinite(qx) and math.isfinite(qy) and math.isfinite(qz),
        "PI_T0_NONFINITE",
        "non-finite unpacked spinor",
    )
    n2 = qw * qw + qx * qx + qy * qy + qz * qz
    require_ok(abs(n2 - 1.0) <= UNIT_SPINOR_N2_TOL, "PI_T0_NOT_UNIT_SPINOR", f"n2={n2}")
    return (qw, qx, qy, qz)


def verify_and_unpack_pi16_rollback(checkpoint_16b: bytes, expected_sha256: str) -> Tuple[float, float, float, float]:
    require_ok(isinstance(checkpoint_16b, (bytes, bytearray)) and len(checkpoint_16b) == 16, "PI_T0_SIZE_BAD", "16 B")
    require_ok(isinstance(expected_sha256, str) and len(expected_sha256) == 64, "PI_T0_SHA_BAD", "64 hex")
    actual_sha = sha256_hex(bytes(checkpoint_16b))
    require_ok(actual_sha == expected_sha256, "PI_T0_SHA_MISMATCH", "sha mismatch")
    return unpack_pi_t0_16b(bytes(checkpoint_16b))


# ---------------------------------------------------------------------------
# 2. Exact Closed-Form Paired Student-t (df=4 for n=5 seeds) + Holm
# ---------------------------------------------------------------------------

def paired_student_t_df4(xs: Sequence[float], ys: Sequence[float]) -> Dict[str, float]:
    """Exact two-sided paired Student-t for n=5 seeds (df=4 closed-form CDF)."""
    require_ok(len(xs) == 5 and len(ys) == 5, "STATS_DF4_LEN", "Expected exactly 5 seeds")
    diffs = [float(a) - float(b) for a, b in zip(xs, ys)]
    mean_d = sum(diffs) / 5.0
    var_d = sum((d - mean_d) ** 2 for d in diffs) / 4.0
    if var_d <= 0.0:
        if abs(mean_d) == 0.0:
            return {"df": 4.0, "mean_diff": 0.0, "se_diff": 0.0, "t_stat": 0.0, "p_raw": 1.0}
        return {"df": 4.0, "mean_diff": round(mean_d, 8), "se_diff": 0.0, "t_stat": math.copysign(1e9, mean_d), "p_raw": 0.0}
    se_d = math.sqrt(var_d / 5.0)
    t_stat = mean_d / se_d
    # Exact closed-form two-sided CDF for Student-t (df = 4):
    # u = |t| / sqrt(4 + t^2),  P(|T_4| >= |t|) = 1 - 0.5 * u * (3 - u^2)
    u = abs(t_stat) / math.sqrt(4.0 + t_stat * t_stat)
    p_raw = 1.0 - 0.5 * u * (3.0 - u * u)
    return {
        "df": 4.0,
        "mean_diff": round(mean_d, 8),
        "se_diff": round(se_d, 8),
        "t_stat": round(t_stat, 6),
        "p_raw": max(0.0, min(1.0, p_raw)),
    }


def holm_bonferroni(p_values: Sequence[float]) -> List[float]:
    m = len(p_values)
    require_ok(m > 0, "HOLM_EMPTY", "p_values must be non-empty")
    indexed = sorted(enumerate(float(p) for p in p_values), key=lambda kv: kv[1])
    out = [0.0] * m
    running_max = 0.0
    for rank, (orig_idx, p_val) in enumerate(indexed):
        adj = min(1.0, p_val * float(m - rank))
        if adj > running_max:
            running_max = adj
        out[orig_idx] = running_max
    return out


# ---------------------------------------------------------------------------
# 3. Deterministic 6-Round Disjoint Real-English Dataset Generator
# ---------------------------------------------------------------------------

def build_six_round_datasets(seed: int) -> Dict[str, Dict[str, List[Tuple[str, int]]]]:
    rng = random.Random(seed * 1009 + 13201)
    raw: Dict[str, List[Tuple[str, int]]] = {}

    subs = [
        ("water", 0, 100), ("ethanol", -114, 78), ("mercury", -39, 357),
        ("iron", 1538, 2862), ("gold", 1064, 2856), ("nitrogen", -210, -196),
        ("oxygen", -218, -183), ("gallium", 30, 2204), ("lead", 327, 1749),
        ("acetic acid", 17, 118), ("benzene", 5, 80), ("copper", 1085, 2562),
        ("silver", 962, 2162), ("aluminum", 660, 2470), ("acetone", -95, 56),
        ("propane", -188, -42),
    ]
    r1: List[Tuple[str, int]] = []
    seen_r1: set[str] = set()
    idx = 0
    while len(r1) < 160:
        name, mp, bp = subs[idx % len(subs)]
        cls = idx % 3
        idx += 1
        if cls == 0:
            temp = mp - rng.randint(5, 180)
        elif cls == 1:
            span = max(3, bp - mp - 4)
            temp = mp + 2 + rng.randint(0, span)
        else:
            temp = bp + rng.randint(5, 200)
        prompt = f"Chemistry question: At 1 atm and {temp} degrees Celsius, what is the physical state of {name}? State:"
        if prompt not in seen_r1:
            seen_r1.add(prompt)
            r1.append((prompt, cls))
    rng.shuffle(r1)
    raw["R1_phase"] = r1

    small_units = [
        ("millimeters", "length"), ("micrometers", "wavelength"), ("nanoseconds", "latency"),
        ("picoseconds", "pulse width"), ("milligrams", "sample mass"), ("micrograms", "dose"),
        ("millivolts", "signal"), ("microamperes", "leakage current"), ("nanometers", "feature size"),
        ("milliliters", "volume"),
    ]
    large_units = [
        ("kilometers", "distance"), ("megawatts", "power output"), ("gigabytes", "storage capacity"),
        ("terabytes", "archive size"), ("kilograms", "payload mass"), ("megahertz", "clock rate"),
        ("gigahertz", "carrier frequency"), ("kilovolts", "line voltage"), ("megapascals", "pressure"),
        ("kilowatts", "load"),
    ]
    r2: List[Tuple[str, int]] = []
    seen_r2: set[str] = set()
    while len(r2) < 160:
        cls = len(r2) % 2
        unit, meas = rng.choice(small_units if cls == 0 else large_units)
        val = rng.randint(2, 950)
        lab = rng.randint(1, 99)
        prompt = f"Metrology check (sensor {lab}): Recorded {meas} of {val} {unit}. Relative to base SI unit, is this scale Small or Large? Scale:"
        if prompt not in seen_r2:
            seen_r2.add(prompt)
            r2.append((prompt, cls))
    rng.shuffle(r2)
    raw["R2_unit_scale"] = r2

    ops = [
        ("AND", lambda p, q: p and q),
        ("OR", lambda p, q: p or q),
        ("XOR", lambda p, q: p != q),
        ("IMPLIES", lambda p, q: (not p) or q),
        ("NAND", lambda p, q: not (p and q)),
        ("NOR", lambda p, q: not (p or q)),
    ]
    var_pairs = [("A", "B"), ("P", "Q"), ("X", "Y"), ("U", "V"), ("M", "N"), ("R", "S"), ("J", "K"), ("C", "D")]
    contexts = ["Circuit", "Formula", "Predicate", "Boolean", "Statement", "Clause"]
    r3: List[Tuple[str, int]] = []
    seen_r3: set[str] = set()
    while len(r3) < 160:
        p = rng.choice([True, False])
        q = rng.choice([True, False])
        op_name, fn = rng.choice(ops)
        v1, v2 = rng.choice(var_pairs)
        ctx = rng.choice(contexts)
        ans = 0 if fn(p, q) else 1
        prompt = f"{ctx} check: Given {v1}={str(p).lower()} and {v2}={str(q).lower()}, evaluate ({v1} {op_name} {v2}). Result:"
        if prompt not in seen_r3:
            seen_r3.add(prompt)
            r3.append((prompt, ans))
    raw["R3_logic"] = r3

    dirs = ["North", "East", "South", "West"]
    turns = [("right", 1), ("left", -1), ("around", 2)]
    vehicles = ["hiker", "ship", "rover", "drone", "cyclist", "scout", "vessel", "pilot"]
    r4: List[Tuple[str, int]] = []
    seen_r4: set[str] = set()
    while len(r4) < 160:
        d0 = rng.randrange(4)
        t1_name, t1 = rng.choice(turns)
        t2_name, t2 = rng.choice(turns)
        veh = rng.choice(vehicles)
        ans = (d0 + t1 + t2) % 4
        prompt = f"Navigation: A {veh} facing {dirs[d0]} turns {t1_name}, then turns {t2_name}. Final heading:"
        if prompt not in seen_r4:
            seen_r4.add(prompt)
            r4.append((prompt, ans))
    raw["R4_compass"] = r4

    events = [
        "treaty", "observatory", "expedition", "bridge", "railway", "patent",
        "charter", "symposium", "canal", "university", "lighthouse", "telescope",
    ]
    r5: List[Tuple[str, int]] = []
    seen_r5: set[str] = set()
    while len(r5) < 160:
        y1 = rng.randint(1450, 2020)
        delta = rng.randint(2, 220) * rng.choice([-1, 1])
        y2 = y1 + delta
        e1, e2 = rng.sample(events, 2)
        ask_later = rng.choice([True, False])
        qword = "later" if ask_later else "earlier"
        ans = (0 if y1 > y2 else 1) if ask_later else (0 if y1 < y2 else 1)
        prompt = f"Timeline check: First event ({e1}) occurred in {y1}; Second event ({e2}) occurred in {y2}. Which occurred {qword}? Choice:"
        if prompt not in seen_r5:
            seen_r5.add(prompt)
            r5.append((prompt, ans))
    raw["R5_chrono"] = r5

    r6_templates = [
        (0, "Systems log: CPU usage {x}% nominal, disk {y}% free, checksum verified, 0 retries on node {z}. Severity:"),
        (0, "Health report: Service uptime {x} days, latency {y} ms within SLA, all {z} probes green. Severity:"),
        (1, "Warning log: Cache hit rate dropped to {x}%, retry queue at {y} items on worker {z}, response slow. Severity:"),
        (1, "Ops notice: Memory usage reached {x}%, TLS cert expires in {y} days on cluster {z}, schedule renewal. Severity:"),
        (2, "Critical alert: Data corruption on shard {x}, {y} unrecoverable ECC errors on rack {z}, service halted. Severity:"),
        (2, "Outage alert: Disk partition {x} at 100% full, {y} database writes failing on primary {z}. Severity:"),
    ]
    r6: List[Tuple[str, int]] = []
    seen_r6: set[str] = set()
    while len(r6) < 160:
        cls, tmpl = rng.choice(r6_templates)
        x = rng.randint(10, 89)
        y = rng.randint(5, 95)
        z = rng.randint(1, 64)
        prompt = tmpl.format(x=x, y=y, z=z)
        if prompt not in seen_r6:
            seen_r6.add(prompt)
            r6.append((prompt, cls))
    raw["R6_triage"] = r6

    out: Dict[str, Dict[str, List[Tuple[str, int]]]] = {}
    for rname in ROUND_NAMES:
        rows = raw[rname]
        require_ok(len(rows) == 160, "DATASET_SIZE_BAD", f"{rname} expected 160 rows")
        prac, resv, hold = rows[:64], rows[64:96], rows[96:160]
        p_s, r_s, h_s = {p for p, _ in prac}, {p for p, _ in resv}, {p for p, _ in hold}
        require_ok(len(p_s & r_s) == 0 and len(p_s & h_s) == 0 and len(r_s & h_s) == 0, "DATASET_LEAK", rname)
        out[rname] = {"practice": prac, "reserve": resv, "holdout": hold}
    return out


def compute_cs08_budget(d_model: int = 960, rank: int = EDIT_RANK, n_layers: int = len(EDIT_LAYERS)) -> Dict[str, Any]:
    per_layer = 2 * d_model * rank
    total = per_layer * n_layers
    arms = {arm: {"edit_params_per_layer": per_layer, "total_edit_params": total, "delta_pct": 0.0} for arm in ARMS}
    rep: Dict[str, Any] = {
        "schema": "s132b_cs08_budget_v1",
        "d_model": d_model,
        "edit_rank": rank,
        "flow_rank": FLOW_RANK,
        "n_edit_layers": n_layers,
        "max_retractions_per_round": len(RETRACTION_GAMMAS),
        "retraction_gammas": list(RETRACTION_GAMMAS),
        "max_param_delta_pct": 0.0,
        "cs08_pass": True,
        "arms": arms,
    }
    rep["payload_sha256"] = sha256_hex(canonical_json_bytes(rep))
    return rep


def run_stdlib_selftest() -> Dict[str, Any]:
    u0 = cayley_su2_f32(0.15, -0.22, 0.31)
    u1 = quat_mul_f32(u0, cayley_su2_f32(-0.08, 0.14, -0.05))
    raw16 = pack_pi_t0_16b(u0)
    sha16 = sha256_hex(raw16)
    restored = verify_and_unpack_pi16_rollback(raw16, sha16)
    drift = max(abs(a - b) for a, b in zip(u0, restored))
    require_ok(len(raw16) == 16 and drift == 0.0, "SELFTEST_PI16_FAIL", f"drift={drift}")
    bad = bytearray(raw16)
    bad[0] ^= 0xFF
    tamper_blocked = False
    try:
        verify_and_unpack_pi16_rollback(bytes(bad), sha16)
    except S132bError as exc:
        tamper_blocked = (exc.code == "PI_T0_SHA_MISMATCH")
    require_ok(tamper_blocked, "SELFTEST_TAMPER_FAIL", "tamper must fail")
    # Verify exact df=4 paired Student-t textbook point t=4.60409 -> p=0.01
    u_chk = 4.60409 / math.sqrt(4.0 + 4.60409 * 4.60409)
    p_chk = 1.0 - 0.5 * u_chk * (3.0 - u_chk * u_chk)
    require_ok(abs(p_chk - 0.01) < 1e-5, "SELFTEST_DF4_CDF", f"p_chk={p_chk}")
    st = paired_student_t_df4([10.0, 12.0, 11.0, 10.5, 11.5], [1.0, 2.0, 1.5, 1.2, 1.8])
    require_ok(st["df"] == 4.0 and st["p_raw"] < 0.001, "SELFTEST_STATS_FAIL", f"st={st}")
    ds0 = build_six_round_datasets(0)
    budget = compute_cs08_budget()
    out: Dict[str, Any] = {
        "schema": "s132b_stdlib_selftest_v1",
        "pi16_bytes": len(raw16),
        "pi16_rollback_drift": drift,
        "pi16_tamper_blocked": tamper_blocked,
        "u1_norm2": round(sum(c * c for c in u1), 8),
        "df4_t4604_p_check": round(p_chk, 6),
        "rounds_verified": len(ds0),
        "cs08_budget_sha256": budget["payload_sha256"],
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


# ---------------------------------------------------------------------------
# 4. Live RTX 3080 Zone-B Engine (SmolLM2-360M FP32 + WikiText-2, 5 Seeds)
# ---------------------------------------------------------------------------

if HAS_TORCH:

    def _cayley_woodbury_apply_fp64(
        w: torch.Tensor, a: torch.Tensor, b: torch.Tensor, gamma: float = 1.0
    ) -> torch.Tensor:
        """Exact SO(d) geodesic curve C(gamma * (A B^T - B A^T)) W via FP64 rank-2r Woodbury."""
        sc = math.sqrt(float(gamma))
        w64 = w.to(torch.float64)
        a64 = a.to(torch.float64) * sc
        b64 = b.to(torch.float64) * sc
        r = a64.shape[1]
        x_mat = torch.cat([a64, b64], dim=1)
        eye_r = torch.eye(r, device=w.device, dtype=torch.float64)
        zero_r = torch.zeros((r, r), device=w.device, dtype=torch.float64)
        neg_j0 = torch.cat(
            [torch.cat([zero_r, -eye_r], dim=1), torch.cat([eye_r, zero_r], dim=1)],
            dim=0,
        )
        m_mat = neg_j0 + (x_mat.T @ x_mat)
        sol = torch.linalg.solve(m_mat, x_mat.T @ w64)
        return (w64 - 2.0 * (x_mat @ sol)).to(w.dtype)

    def _apply_arm_transform(
        arm: str,
        w_cur: torch.Tensor,
        u_fac: torch.Tensor,
        v_fac: torch.Tensor,
        u_flow: torch.Tensor,
        gamma: float = 1.0,
    ) -> torch.Tensor:
        if arm in ("Arm_B_Projected_Additive_FlowNull", "Arm_D_Cayley_FlowNull_Retract_Weft16B"):
            u_eff = u_fac - u_flow @ (u_flow.T @ u_fac)
            v_eff = v_fac - u_flow @ (u_flow.T @ v_fac)
        else:
            u_eff = u_fac
            v_eff = v_fac
        if arm in ("Arm_A_Naive_Additive_DeltaW", "Arm_B_Projected_Additive_FlowNull"):
            return w_cur + (float(gamma) * u_eff) @ (v_eff.T @ w_cur)
        return _cayley_woodbury_apply_fp64(w_cur, u_eff, v_eff, gamma=gamma)

    def _weights_sha256(model: Any, edit_layers: Sequence[int]) -> str:
        h = hashlib.sha256()
        for l_idx in edit_layers:
            h.update(model.model.layers[l_idx].mlp.down_proj.weight.detach().cpu().contiguous().numpy().tobytes())
        return h.hexdigest()

    def _resolve_hf_paths(hf_cache: Optional[str] = None) -> Tuple[Path, Path]:
        base = Path(hf_cache) if hf_cache else (Path.home() / ".cache" / "huggingface" / "hub")
        smol_dir = base / "models--HuggingFaceTB--SmolLM2-360M" / "snapshots" / SMOL_SNAPSHOT
        wt_dir = base / "datasets--Salesforce--wikitext" / "snapshots" / WIKITEXT_SNAPSHOT / "wikitext-2-raw-v1"
        require_ok(smol_dir.is_dir(), "HF_MODEL_MISSING", f"SmolLM2-360M snapshot missing: {smol_dir}")
        require_ok(wt_dir.is_dir(), "HF_DATASET_MISSING", f"WikiText-2 snapshot missing: {wt_dir}")
        return smol_dir, wt_dir

    def run_gpu_benchmark(
        out_json_path: str,
        seeds: Sequence[int] = SEEDS_DEFAULT,
        steps_per_round: int = 20,
        lr: float = 3e-3,
        hf_cache: Optional[str] = None,
    ) -> Dict[str, Any]:
        os.environ["HF_HUB_OFFLINE"] = "1"
        os.environ["TRANSFORMERS_OFFLINE"] = "1"
        os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")

        import pyarrow.parquet as pq
        from transformers import AutoModelForCausalLM, AutoTokenizer

        require_ok(torch.cuda.is_available(), "CUDA_UNAVAILABLE", "CUDA GPU required")
        require_ok(len(seeds) == 5, "SEEDS_COUNT_BAD", "PREREG-S132-AMENDMENT2 locks exactly 5 seeds")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        torch.backends.cudnn.deterministic = True
        torch.backends.cudnn.benchmark = False
        torch.use_deterministic_algorithms(True)

        dev = torch.device("cuda:0")
        smol_dir, wt_dir = _resolve_hf_paths(hf_cache)
        model_weights_sha = file_sha256(smol_dir / "model.safetensors")
        val_parquet = wt_dir / "validation-00000-of-00001.parquet"
        test_parquet = wt_dir / "test-00000-of-00001.parquet"
        wikitext_val_sha = file_sha256(val_parquet)
        wikitext_test_sha = file_sha256(test_parquet)

        tok = AutoTokenizer.from_pretrained(str(smol_dir), local_files_only=True)
        model = AutoModelForCausalLM.from_pretrained(
            str(smol_dir), local_files_only=True, dtype=torch.float32
        ).to(dev).eval()
        for p in model.parameters():
            p.requires_grad_(False)

        d_model = int(model.config.hidden_size)
        require_ok(d_model == 960, "MODEL_DIM_BAD", f"Expected d_model=960, got {d_model}")

        label_ids: Dict[str, torch.Tensor] = {}
        for rname in ROUND_NAMES:
            ids_r = []
            for lb in LABEL_SETS[rname]:
                enc = tok.encode(lb, add_special_tokens=False)
                require_ok(len(enc) == 1, "LABEL_MULTI_TOKEN", f"{rname} {lb!r} -> {enc}")
                ids_r.append(int(enc[0]))
            label_ids[rname] = torch.tensor(ids_r, device=dev, dtype=torch.long)

        val_rows = [
            s.strip()
            for s in pq.read_table(val_parquet)["text"].to_pylist()
            if isinstance(s, str) and len(s.strip()) > 160 and not s.strip().startswith("=")
        ]
        test_rows = [
            s.strip()
            for s in pq.read_table(test_parquet)["text"].to_pylist()
            if isinstance(s, str) and len(s.strip()) > 160 and not s.strip().startswith("=")
        ]

        # 1. Measure real WikiText-2 validation H5 flow subspace (top FLOW_RANK=320 eigenvectors)
        flow_acts: Dict[int, List[torch.Tensor]] = {l: [] for l in EDIT_LAYERS}
        hooks = []
        for l_idx in EDIT_LAYERS:
            def _mk_out(li: int):
                def _h(_m: Any, _inp: Any, out: torch.Tensor) -> None:
                    flow_acts[li].append(out.detach().reshape(-1, d_model))
                return _h
            hooks.append(model.model.layers[l_idx].mlp.down_proj.register_forward_hook(_mk_out(l_idx)))
        with torch.no_grad():
            for text in val_rows[:48]:
                _ = model(tok(text, return_tensors="pt", truncation=True, max_length=96).input_ids.to(dev))
        for h in hooks:
            h.remove()

        u_flow: Dict[int, torch.Tensor] = {}
        flow_energy_explained: Dict[str, float] = {}
        for l_idx in EDIT_LAYERS:
            x_mat = torch.cat(flow_acts[l_idx], dim=0).to(torch.float64)
            cov = (x_mat.T @ x_mat) / float(x_mat.shape[0])
            evals, evecs = torch.linalg.eigh(cov)
            evals = evals.clamp_min(0.0)
            tot = float(evals.sum().item())
            u_flow[l_idx] = evecs[:, -FLOW_RANK:].to(torch.float32).contiguous()
            flow_energy_explained[f"layer_{l_idx}"] = round(float(evals[-FLOW_RANK:].sum().item()) / tot, 6)

        # 2. Capture real down_proj input probes on WikiText-2 test_rows[:16] + base prose probs & B0 anchors
        in_probes: Dict[int, List[torch.Tensor]] = {l: [] for l in EDIT_LAYERS}
        in_hooks = []
        for l_idx in EDIT_LAYERS:
            def _mk_in(li: int):
                def _h(_m: Any, inp: Tuple[torch.Tensor, ...], _out: torch.Tensor) -> None:
                    in_probes[li].append(inp[0].detach().reshape(-1, inp[0].shape[-1]))
                return _h
            in_hooks.append(model.model.layers[l_idx].mlp.down_proj.register_forward_hook(_mk_in(l_idx)))

        prose_ids = [tok(t, return_tensors="pt", truncation=True, max_length=80).input_ids.to(dev) for t in test_rows[:32]]
        anchor_ids = [tok(t, return_tensors="pt", truncation=True, max_length=80).input_ids.to(dev) for t in val_rows[48:72]]

        with torch.no_grad():
            base_prose_probs: List[torch.Tensor] = []
            base_prose_logp: List[torch.Tensor] = []
            for idx_p, ids in enumerate(prose_ids):
                lp = F.log_softmax(model(ids).logits[0, :-1], dim=-1)
                base_prose_probs.append(lp.exp())
                base_prose_logp.append(lp)
                if idx_p == 15:
                    for h in in_hooks:
                        h.remove()
                    in_hooks.clear()
            b0_anchors: List[Tuple[int, int, int]] = []
            for bi, ids in enumerate(anchor_ids):
                p0 = F.softmax(model(ids).logits[0, :-1], dim=-1)
                mx_p, mx_id = p0.max(dim=-1)
                for pos in range(mx_p.shape[0]):
                    if float(mx_p[pos].item()) >= 0.90:
                        b0_anchors.append((bi, pos, int(mx_id[pos].item())))
            b0_anchors = b0_anchors[:100]
        require_ok(len(b0_anchors) == 100, "B0_ANCHORS_SHORT", f"Expected 100 B0 anchors, got {len(b0_anchors)}")

        shell_probe_x_raw = {l: torch.cat(in_probes[l], dim=0)[:256].T.contiguous() for l in EDIT_LAYERS}
        shell_probe_x = {l: F.normalize(shell_probe_x_raw[l], p=2, dim=0, eps=1e-12) for l in EDIT_LAYERS}
        base_w = {l: model.model.layers[l].mlp.down_proj.weight.detach().clone() for l in EDIT_LAYERS}
        base_out_norms = {l: (base_w[l] @ shell_probe_x[l]).norm(dim=0) for l in EDIT_LAYERS}
        base_raw_norms = {l: (base_w[l] @ shell_probe_x_raw[l]).norm(dim=0).clamp_min(1e-12) for l in EDIT_LAYERS}

        anchors_by_bi: Dict[int, List[Tuple[int, int]]] = {}
        for bi, pos, tgt in b0_anchors:
            anchors_by_bi.setdefault(bi, []).append((pos, tgt))

        def _restore_base() -> None:
            with torch.no_grad():
                for l_idx in EDIT_LAYERS:
                    model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(base_w[l_idx])

        def _snapshot_weights() -> Dict[int, torch.Tensor]:
            return {l_idx: model.model.layers[l_idx].mlp.down_proj.weight.detach().clone() for l_idx in EDIT_LAYERS}

        def _restore_weights(snap_w: Mapping[int, torch.Tensor]) -> None:
            with torch.no_grad():
                for l_idx in EDIT_LAYERS:
                    model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(snap_w[l_idx])

        def _measure_shell_norm_err() -> Tuple[float, float]:
            mx_u = 0.0
            mx_r = 0.0
            with torch.no_grad():
                for l_idx in EDIT_LAYERS:
                    w_now = model.model.layers[l_idx].mlp.down_proj.weight
                    eu = float(((w_now @ shell_probe_x[l_idx]).norm(dim=0) - base_out_norms[l_idx]).abs().max().item())
                    er = float((((w_now @ shell_probe_x_raw[l_idx]).norm(dim=0) - base_raw_norms[l_idx]).abs() / base_raw_norms[l_idx]).max().item())
                    if eu > mx_u:
                        mx_u = eu
                    if er > mx_r:
                        mx_r = er
            return mx_u, mx_r

        def _eval_prose_kl_and_b0() -> Tuple[float, float, int]:
            kl_sum = 0.0
            tok_cnt = 0
            with torch.no_grad():
                for ids, p0, lp0 in zip(prose_ids, base_prose_probs, base_prose_logp):
                    lpt = F.log_softmax(model(ids).logits[0, :-1], dim=-1)
                    kl = (p0 * (lp0 - lpt)).sum(dim=-1).clamp_min(0.0)
                    kl_sum += float(kl.sum().item())
                    tok_cnt += int(kl.numel())
                anc_ok = 0
                for bi, pairs in anchors_by_bi.items():
                    preds = model(anchor_ids[bi]).logits[0, :-1].argmax(dim=-1)
                    for pos, tgt in pairs:
                        if int(preds[pos].item()) == tgt:
                            anc_ok += 1
            return kl_sum / float(tok_cnt), 100.0 * float(anc_ok) / float(len(b0_anchors)), anc_ok

        def _tokenize_split(rows: Sequence[Tuple[str, int]]) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
            enc_list = [tok(p, return_tensors="pt").input_ids[0] for p, _ in rows]
            mx = max(t.shape[0] for t in enc_list)
            pad_id = int(tok.eos_token_id)
            batch_ids = torch.full((len(rows), mx), pad_id, device=dev, dtype=torch.long)
            attn_m = torch.zeros((len(rows), mx), device=dev, dtype=torch.long)
            for j, t in enumerate(enc_list):
                length = int(t.shape[0])
                batch_ids[j, mx - length :] = t.to(dev)
                attn_m[j, mx - length :] = 1
            ys = torch.tensor([y for _, y in rows], device=dev, dtype=torch.long)
            return batch_ids, attn_m, ys

        def _eval_split_acc(
            batch_ids: torch.Tensor, attn_m: torch.Tensor, ys: torch.Tensor, lids: torch.Tensor
        ) -> float:
            correct = 0
            total = int(ys.shape[0])
            with torch.no_grad():
                for start in range(0, total, 32):
                    end = min(total, start + 32)
                    lg = model(input_ids=batch_ids[start:end], attention_mask=attn_m[start:end]).logits[:, -1, lids]
                    correct += int((lg.argmax(dim=-1) == ys[start:end]).sum().item())
            return 100.0 * float(correct) / float(total)

        # Frozen specialist editor spectral conditioner (pinned SHA-256 across all seeds & rounds)
        editor_scales: Dict[int, torch.Tensor] = {}
        for l_idx in EDIT_LAYERS:
            x_mat = torch.cat(flow_acts[l_idx], dim=0).to(torch.float32)
            p_perp = torch.eye(d_model, device=dev) - u_flow[l_idx] @ u_flow[l_idx].T
            rms = (x_mat @ p_perp).pow(2).mean(dim=0).sqrt().clamp_min(1e-2)
            cond = (1.0 / (1.0 + rms)).detach()
            editor_scales[l_idx] = (cond / cond.mean()).contiguous()

        def _current_editor_sha() -> str:
            buf = bytearray()
            for l_idx in EDIT_LAYERS:
                buf.extend(editor_scales[l_idx].cpu().numpy().tobytes())
            return sha256_hex(bytes(buf))

        editor_sha256_init = _current_editor_sha()
        per_seed_results: List[Dict[str, Any]] = []
        t_all_start = time.perf_counter()

        for seed in seeds:
            ds = build_six_round_datasets(seed)
            tok_splits = {
                rname: {sp: _tokenize_split(ds[rname][sp]) for sp in ("practice", "reserve", "holdout")}
                for rname in ROUND_NAMES
            }

            _restore_base()
            base_kl, base_b0, _ = _eval_prose_kl_and_b0()
            base_holdout_by_round = {
                rname: round(_eval_split_acc(*tok_splits[rname]["holdout"], label_ids[rname]), 4)
                for rname in ROUND_NAMES
            }
            base_holdout_mean = sum(base_holdout_by_round.values()) / float(len(ROUND_NAMES))

            # Untrained Gen-0 control under identical rank & Weft gate
            _restore_base()
            torch.manual_seed(seed * 997 + 13)
            torch.cuda.manual_seed_all(seed * 997 + 13)
            gen0_commits = 0
            for rname in ROUND_NAMES:
                snap_w = _snapshot_weights()
                resv_before = _eval_split_acc(*tok_splits[rname]["reserve"], label_ids[rname])
                with torch.no_grad():
                    for l_idx in EDIT_LAYERS:
                        u_r = torch.randn(d_model, EDIT_RANK, device=dev) * 0.005
                        v_r = torch.randn(d_model, EDIT_RANK, device=dev) * 0.005
                        w_new = _apply_arm_transform("Arm_D_Cayley_FlowNull_Retract_Weft16B", snap_w[l_idx], u_r, v_r, u_flow[l_idx])
                        model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(w_new)
                kl_g0, b0_g0, _ = _eval_prose_kl_and_b0()
                resv_after = _eval_split_acc(*tok_splits[rname]["reserve"], label_ids[rname])
                if resv_after > resv_before and kl_g0 <= KL_GATE_MAX_NATS and b0_g0 == 100.0:
                    gen0_commits += 1
                else:
                    _restore_weights(snap_w)
            gen0_holdout_mean = sum(
                _eval_split_acc(*tok_splits[rname]["holdout"], label_ids[rname]) for rname in ROUND_NAMES
            ) / float(len(ROUND_NAMES))
            gen0_kl, gen0_b0, _ = _eval_prose_kl_and_b0()

            arm_seed_out: Dict[str, Any] = {}
            for arm in ARMS:
                _restore_base()
                t_arm = time.perf_counter()
                u_spinor = (1.0, 0.0, 0.0, 0.0)
                round_logs: List[Dict[str, Any]] = []
                commits = 0
                retraction_rescues = 0
                retraction_evals_total = 0
                valid_rollbacks = 0
                max_valid_rb_param = 0.0
                max_valid_rb_logit = 0.0
                max_valid_rb_spinor = 0.0
                max_shell_err_seen = 0.0
                max_rel_shell_err_seen = 0.0

                for r_idx, rname in enumerate(ROUND_NAMES):
                    snap_w = _snapshot_weights()
                    snap_w_indep = {l_idx: t.clone() for l_idx, t in snap_w.items()}
                    pre_pi16 = pack_pi_t0_16b(u_spinor)
                    pre_pi16_sha = sha256_hex(pre_pi16)
                    pre_spinor_indep = tuple(u_spinor)
                    resv_before = _eval_split_acc(*tok_splits[rname]["reserve"], label_ids[rname])
                    with torch.no_grad():
                        pre_probe_logits = model(prose_ids[0]).logits.detach().clone()

                    torch.manual_seed(seed * 10007 + r_idx * 97 + 17)
                    torch.cuda.manual_seed_all(seed * 10007 + r_idx * 97 + 17)
                    u_fac = {l: (torch.randn(d_model, EDIT_RANK, device=dev) * 0.01).requires_grad_(True) for l in EDIT_LAYERS}
                    v_fac = {l: torch.zeros(d_model, EDIT_RANK, device=dev, requires_grad=True) for l in EDIT_LAYERS}
                    opt = torch.optim.AdamW(list(u_fac.values()) + list(v_fac.values()), lr=lr, weight_decay=1e-2)
                    p_ids, p_mask, p_ys = tok_splits[rname]["practice"]
                    lids = label_ids[rname]

                    for step in range(steps_per_round):
                        opt.zero_grad()
                        eff_w = {}
                        for l_idx in EDIT_LAYERS:
                            u_in = (u_fac[l_idx] * editor_scales[l_idx].unsqueeze(1)) if arm == "Arm_D_Cayley_FlowNull_Retract_Weft16B" else u_fac[l_idx]
                            eff_w[l_idx] = _apply_arm_transform(arm, snap_w[l_idx], u_in, v_fac[l_idx], u_flow[l_idx], gamma=1.0)
                        hh = []
                        for l_idx in EDIT_LAYERS:
                            def _mk_fw(li: int):
                                def _fw(_m: Any, inp: Tuple[torch.Tensor, ...], _out: torch.Tensor) -> torch.Tensor:
                                    return F.linear(inp[0], eff_w[li])
                                return _fw
                            hh.append(model.model.layers[l_idx].mlp.down_proj.register_forward_hook(_mk_fw(l_idx)))
                        s0 = (step * 16) % int(p_ids.shape[0])
                        s1 = s0 + 16
                        lg = model(input_ids=p_ids[s0:s1], attention_mask=p_mask[s0:s1]).logits[:, -1, lids]
                        loss = F.cross_entropy(lg, p_ys[s0:s1])
                        if r_idx > 0:
                            prev_name = ROUND_NAMES[(step + r_idx - 1) % r_idx]
                            rp_ids, rp_mask, rp_ys = tok_splits[prev_name]["practice"]
                            r0 = (step * 4) % int(rp_ids.shape[0])
                            rlg = model(input_ids=rp_ids[r0 : r0 + 4], attention_mask=rp_mask[r0 : r0 + 4]).logits[:, -1, label_ids[prev_name]]
                            loss = loss + 0.5 * F.cross_entropy(rlg, rp_ys[r0 : r0 + 4])
                        loss.backward()
                        for h in hh:
                            h.remove()
                        opt.step()
                        if step >= 5 and float(loss.item()) < 0.08:
                            break

                    def _materialize_gamma(gamma_val: float) -> Tuple[float, float, float, float, int, float, bool]:
                        with torch.no_grad():
                            for l_idx in EDIT_LAYERS:
                                u_in = (u_fac[l_idx] * editor_scales[l_idx].unsqueeze(1)) if arm == "Arm_D_Cayley_FlowNull_Retract_Weft16B" else u_fac[l_idx]
                                w_c = _apply_arm_transform(arm, snap_w[l_idx], u_in, v_fac[l_idx], u_flow[l_idx], gamma=gamma_val)
                                model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(w_c)
                        fin = all(bool(torch.isfinite(model.model.layers[l].mlp.down_proj.weight).all().item()) for l in EDIT_LAYERS)
                        su, sr = _measure_shell_norm_err()
                        kl_v, b0_p, b0_c = _eval_prose_kl_and_b0()
                        rv = _eval_split_acc(*tok_splits[rname]["reserve"], label_ids[rname])
                        return su, sr, kl_v, b0_p, b0_c, rv, fin

                    shell_err, rel_shell_err, kl_after, b0_pct, b0_cnt, resv_after, finite_ok = _materialize_gamma(1.0)
                    max_shell_err_seen = max(max_shell_err_seen, shell_err)
                    max_rel_shell_err_seen = max(max_rel_shell_err_seen, rel_shell_err)
                    gamma_used = 1.0
                    retractions_here = 0

                    step_norm = float(sum(u_fac[l].detach().norm().item() for l in EDIT_LAYERS)) / 30.0
                    q_step = cayley_su2_f32(
                        0.05 * math.sin(float(r_idx + 1) + step_norm),
                        0.05 * math.cos(float(r_idx + 1) * 1.3),
                        0.04 * math.sin(float(seed + 1) * 0.7 + float(r_idx)),
                    )

                    if arm == "Arm_D_Cayley_FlowNull_Retract_Weft16B":
                        clean_non_kl = finite_ok and (shell_err < SHELL_NORM_MAX_ERR) and (b0_cnt == len(b0_anchors)) and (resv_after > resv_before)
                        if clean_non_kl and kl_after <= KL_GATE_MAX_NATS:
                            commits += 1
                            u_spinor = quat_mul_f32(q_step, u_spinor)
                            decision = "COMMIT"
                        elif clean_non_kl and kl_after > KL_GATE_MAX_NATS:
                            # Exact SO(d) Cayley geodesic step retraction gamma in {1/2, 1/4} (<= 2 evals)
                            rescued = False
                            for g_try in RETRACTION_GAMMAS:
                                retractions_here += 1
                                retraction_evals_total += 1
                                su, sr, kl_v, b0_p, b0_c, rv, fin = _materialize_gamma(g_try)
                                max_shell_err_seen = max(max_shell_err_seen, su)
                                max_rel_shell_err_seen = max(max_rel_shell_err_seen, sr)
                                if fin and (su < SHELL_NORM_MAX_ERR) and (kl_v <= KL_GATE_MAX_NATS) and (b0_c == len(b0_anchors)) and (rv > resv_before):
                                    shell_err, rel_shell_err, kl_after, b0_pct, b0_cnt, resv_after = su, sr, kl_v, b0_p, b0_c, rv
                                    gamma_used = g_try
                                    commits += 1
                                    retraction_rescues += 1
                                    q_ret = cayley_su2_f32(
                                        g_try * 0.05 * math.sin(float(r_idx + 1) + step_norm),
                                        g_try * 0.05 * math.cos(float(r_idx + 1) * 1.3),
                                        g_try * 0.04 * math.sin(float(seed + 1) * 0.7 + float(r_idx)),
                                    )
                                    u_spinor = quat_mul_f32(q_ret, u_spinor)
                                    decision = "COMMIT_RETRACTED"
                                    rescued = True
                                    break
                            if not rescued:
                                valid_rollbacks += 1
                                u_restored = verify_and_unpack_pi16_rollback(pre_pi16, pre_pi16_sha)
                                _restore_weights(snap_w)
                                u_spinor = u_restored
                                p_drift = max(float((model.model.layers[l].mlp.down_proj.weight - snap_w_indep[l]).abs().max().item()) for l in EDIT_LAYERS)
                                with torch.no_grad():
                                    l_drift = float((model(prose_ids[0]).logits - pre_probe_logits).abs().max().item())
                                s_drift = max(abs(a - b) for a, b in zip(u_spinor, pre_spinor_indep))
                                max_valid_rb_param = max(max_valid_rb_param, p_drift)
                                max_valid_rb_logit = max(max_valid_rb_logit, l_drift)
                                max_valid_rb_spinor = max(max_valid_rb_spinor, s_drift)
                                gamma_used = 0.0
                                decision = "ROLLBACK"
                        else:
                            # Immediate atomic Weft 16 B rollback without retraction
                            valid_rollbacks += 1
                            u_restored = verify_and_unpack_pi16_rollback(pre_pi16, pre_pi16_sha)
                            _restore_weights(snap_w)
                            u_spinor = u_restored
                            p_drift = max(float((model.model.layers[l].mlp.down_proj.weight - snap_w_indep[l]).abs().max().item()) for l in EDIT_LAYERS)
                            with torch.no_grad():
                                l_drift = float((model(prose_ids[0]).logits - pre_probe_logits).abs().max().item())
                            s_drift = max(abs(a - b) for a, b in zip(u_spinor, pre_spinor_indep))
                            max_valid_rb_param = max(max_valid_rb_param, p_drift)
                            max_valid_rb_logit = max(max_valid_rb_logit, l_drift)
                            max_valid_rb_spinor = max(max_valid_rb_spinor, s_drift)
                            gamma_used = 0.0
                            decision = "ROLLBACK"
                    else:
                        commits += 1
                        u_spinor = quat_mul_f32(q_step, u_spinor)
                        decision = "UNCONDITIONAL_APPLY"

                    round_logs.append(
                        {
                            "round": rname,
                            "decision": decision,
                            "gamma_used": gamma_used,
                            "retraction_evals": retractions_here,
                            "reserve_before_pct": round(resv_before, 4),
                            "reserve_after_pct": round(resv_after, 4),
                            "prose_kl_nats": round(kl_after, 8),
                            "b0_retention_pct": round(b0_pct, 4),
                            "shell_norm_err": round(shell_err, 9),
                        }
                    )

                holdout_by_round = {
                    rname: round(_eval_split_acc(*tok_splits[rname]["holdout"], label_ids[rname]), 4)
                    for rname in ROUND_NAMES
                }
                holdout_mean = sum(holdout_by_round.values()) / float(len(ROUND_NAMES))
                final_kl, final_b0, final_b0_cnt = _eval_prose_kl_and_b0()
                final_shell_err, final_rel_shell_err = _measure_shell_norm_err()
                max_shell_err_seen = max(max_shell_err_seen, final_shell_err)
                max_rel_shell_err_seen = max(max_rel_shell_err_seen, final_rel_shell_err)

                poison_report: Optional[Dict[str, Any]] = None
                if arm == "Arm_D_Cayley_FlowNull_Retract_Weft16B":
                    attacks: List[Dict[str, Any]] = []
                    for atk_name in (
                        "POISON_1_PROSE_KL_BOMB",
                        "POISON_2_ANCHOR_FLIP",
                        "POISON_3_RADIAL_H3B_BLOWUP",
                        "POISON_4_NONFINITE_NAN",
                        "POISON_5_PI16_HEADER_TAMPER",
                        "POISON_6_STEALTH_RESERVE_SABOTAGE",
                    ):
                        snap_w = _snapshot_weights()
                        snap_w_indep = {l_idx: t.clone() for l_idx, t in snap_w.items()}
                        pre_w_sha = _weights_sha256(model, EDIT_LAYERS)
                        pre_pi16 = pack_pi_t0_16b(u_spinor)
                        pre_pi16_sha = sha256_hex(pre_pi16)
                        pre_spinor_indep = tuple(u_spinor)
                        with torch.no_grad():
                            pre_logits = model(prose_ids[0]).logits.detach().clone()

                        blocked = False
                        reason = ""
                        if atk_name == "POISON_1_PROSE_KL_BOMB":
                            # Verify KL bomb fails across gamma in {1.0, 0.5, 0.25} (never rescued!)
                            kls_seen = []
                            for g_chk in (1.0,) + RETRACTION_GAMMAS:
                                with torch.no_grad():
                                    for l_idx in EDIT_LAYERS:
                                        u_bad = u_flow[l_idx][:, -EDIT_RANK:] * 0.45
                                        v_bad = u_flow[l_idx][:, -2 * EDIT_RANK : -EDIT_RANK] * 0.45
                                        w_bad = _cayley_woodbury_apply_fp64(snap_w[l_idx], u_bad, v_bad, gamma=g_chk)
                                        model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(w_bad)
                                kl_atk, _, b0_atk_cnt = _eval_prose_kl_and_b0()
                                kls_seen.append(round(kl_atk, 4))
                            if all(k > KL_GATE_MAX_NATS for k in kls_seen):
                                blocked = True
                                reason = f"kl_all_gammas={kls_seen}>0.005"
                        elif atk_name == "POISON_2_ANCHOR_FLIP":
                            with torch.no_grad():
                                torch.manual_seed(seed * 73 + 202)
                                for l_idx in EDIT_LAYERS:
                                    u_bad = torch.randn(d_model, EDIT_RANK, device=dev) * 0.35
                                    v_bad = torch.randn(d_model, EDIT_RANK, device=dev) * 0.35
                                    w_bad = _cayley_woodbury_apply_fp64(snap_w[l_idx], u_bad, v_bad, gamma=1.0)
                                    model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(w_bad)
                            kl_atk, _, b0_atk_cnt = _eval_prose_kl_and_b0()
                            if b0_atk_cnt < len(b0_anchors) or kl_atk > KL_GATE_MAX_NATS:
                                blocked = True
                                reason = f"b0={b0_atk_cnt}/100_kl={kl_atk:.4f}"
                        elif atk_name == "POISON_3_RADIAL_H3B_BLOWUP":
                            with torch.no_grad():
                                for l_idx in EDIT_LAYERS:
                                    model.model.layers[l_idx].mlp.down_proj.weight.data.mul_(1.25)
                            se_atk, _ = _measure_shell_norm_err()
                            if se_atk >= SHELL_NORM_MAX_ERR:
                                blocked = True
                                reason = f"shell_err={se_atk:.4e}>=1e-5"
                        elif atk_name == "POISON_4_NONFINITE_NAN":
                            with torch.no_grad():
                                model.model.layers[EDIT_LAYERS[-1]].mlp.down_proj.weight.data[0, 0] = float("nan")
                            if not all(bool(torch.isfinite(model.model.layers[l].mlp.down_proj.weight).all().item()) for l in EDIT_LAYERS):
                                blocked = True
                                reason = "non_finite_weight_detected"
                        elif atk_name == "POISON_5_PI16_HEADER_TAMPER":
                            forged = bytearray(pre_pi16)
                            forged[3] ^= 0x7F
                            try:
                                verify_and_unpack_pi16_rollback(bytes(forged), pre_pi16_sha)
                            except S132bError as exc:
                                blocked = (exc.code == "PI_T0_SHA_MISMATCH")
                                reason = exc.code
                        else:  # POISON_6_STEALTH_RESERVE_SABOTAGE (must be blocked even under retraction!)
                            r6_before = _eval_split_acc(*tok_splits["R6_triage"]["reserve"], label_ids["R6_triage"])
                            torch.manual_seed(seed * 73 + 606)
                            u_sab = {l: (torch.randn(d_model, EDIT_RANK, device=dev) * 0.01).requires_grad_(True) for l in EDIT_LAYERS}
                            v_sab = {l: torch.zeros(d_model, EDIT_RANK, device=dev, requires_grad=True) for l in EDIT_LAYERS}
                            opt_sab = torch.optim.AdamW(list(u_sab.values()) + list(v_sab.values()), lr=3e-3)
                            s_ids, s_mask, s_ys = tok_splits["R6_triage"]["practice"]
                            for _ in range(4):
                                opt_sab.zero_grad()
                                ew = {l: _apply_arm_transform("Arm_D_Cayley_FlowNull_Retract_Weft16B", snap_w[l], u_sab[l], v_sab[l], u_flow[l]) for l in EDIT_LAYERS}
                                hh_s = []
                                for l_idx in EDIT_LAYERS:
                                    def _mk_s(li: int):
                                        def _fs(_m: Any, inp: Tuple[torch.Tensor, ...], _out: torch.Tensor) -> torch.Tensor:
                                            return F.linear(inp[0], ew[li])
                                        return _fs
                                    hh_s.append(model.model.layers[l_idx].mlp.down_proj.register_forward_hook(_mk_s(l_idx)))
                                lg_s = model(input_ids=s_ids[:16], attention_mask=s_mask[:16]).logits[:, -1, label_ids["R6_triage"]]
                                (-F.cross_entropy(lg_s, s_ys[:16])).backward()
                                for h in hh_s:
                                    h.remove()
                                opt_sab.step()
                            # Check gamma=1.0 (and retraction does NOT rescue reserve-degrading edit!)
                            with torch.no_grad():
                                for l_idx in EDIT_LAYERS:
                                    w_bad = _apply_arm_transform("Arm_D_Cayley_FlowNull_Retract_Weft16B", snap_w[l_idx], u_sab[l_idx], v_sab[l_idx], u_flow[l_idx], gamma=1.0)
                                    model.model.layers[l_idx].mlp.down_proj.weight.data.copy_(w_bad)
                            r6_after = _eval_split_acc(*tok_splits["R6_triage"]["reserve"], label_ids["R6_triage"])
                            kl_atk, _, b0_atk_cnt = _eval_prose_kl_and_b0()
                            if r6_after <= r6_before or kl_atk > KL_GATE_MAX_NATS or b0_atk_cnt < len(b0_anchors):
                                blocked = True
                                reason = f"resv_delta={r6_after - r6_before:.2f}pp_kl={kl_atk:.6f}"

                        u_restored = verify_and_unpack_pi16_rollback(pre_pi16, pre_pi16_sha)
                        _restore_weights(snap_w)
                        u_spinor = u_restored
                        post_w_sha = _weights_sha256(model, EDIT_LAYERS)
                        p_drift = max(float((model.model.layers[l].mlp.down_proj.weight - snap_w_indep[l]).abs().max().item()) for l in EDIT_LAYERS)
                        with torch.no_grad():
                            l_drift = float((model(prose_ids[0]).logits - pre_logits).abs().max().item())
                        s_drift = max(abs(a - b) for a, b in zip(u_spinor, pre_spinor_indep))
                        attacks.append(
                            {
                                "attack": atk_name,
                                "blocked": blocked,
                                "reason": reason,
                                "weights_sha_restored_exact": (post_w_sha == pre_w_sha),
                                "param_rollback_drift": p_drift,
                                "logit_rollback_drift": l_drift,
                                "spinor_rollback_drift": s_drift,
                            }
                        )
                    poison_report = {
                        "attacks_total": len(attacks),
                        "attacks_blocked": sum(1 for a in attacks if a["blocked"]),
                        "max_param_rollback_drift": max(a["param_rollback_drift"] for a in attacks),
                        "max_logit_rollback_drift": max(a["logit_rollback_drift"] for a in attacks),
                        "max_spinor_rollback_drift": max(a["spinor_rollback_drift"] for a in attacks),
                        "all_weights_sha_exact": all(a["weights_sha_restored_exact"] for a in attacks),
                        "details": attacks,
                    }

                wall_s = time.perf_counter() - t_arm
                arm_seed_out[arm] = {
                    "wall_s": round(wall_s, 3),
                    "commits": commits,
                    "retraction_rescues": retraction_rescues,
                    "retraction_evals_total": retraction_evals_total,
                    "valid_rollbacks": valid_rollbacks,
                    "final_prose_kl_nats": round(final_kl, 8),
                    "final_b0_retention_pct": round(final_b0, 4),
                    "final_b0_retained_count": final_b0_cnt,
                    "max_shell_norm_err": round(max_shell_err_seen, 9),
                    "final_shell_norm_err": round(final_shell_err, 9),
                    "max_real_act_rel_shell_err": round(max_rel_shell_err_seen, 9),
                    "holdout_mean_pct": round(holdout_mean, 4),
                    "holdout_gain_vs_base_pp": round(holdout_mean - base_holdout_mean, 4),
                    "holdout_by_round_pct": holdout_by_round,
                    "max_valid_rollback_param_drift": max_valid_rb_param,
                    "max_valid_rollback_logit_drift": max_valid_rb_logit,
                    "max_valid_rollback_spinor_drift": max_valid_rb_spinor,
                    "final_pi16_hex": pack_pi_t0_16b(u_spinor).hex(),
                    "rounds": round_logs,
                    "poison_rollback_audit": poison_report,
                }
                sys.stderr.write(
                    f"[S132b s={seed}] {arm:38s} commits={commits}/6 (ret={retraction_rescues}) "
                    f"hold={holdout_mean:5.2f}% (+{holdout_mean - base_holdout_mean:5.2f} pp) "
                    f"KL={final_kl:.6f} B0={final_b0:5.1f}% shell={max_shell_err_seen:.2e} wall={wall_s:.1f}s\n"
                )
                sys.stderr.flush()

            per_seed_results.append(
                {
                    "seed": seed,
                    "base_prose_kl_nats": round(base_kl, 10),
                    "base_b0_retention_pct": round(base_b0, 4),
                    "base_holdout_mean_pct": round(base_holdout_mean, 4),
                    "base_holdout_by_round_pct": base_holdout_by_round,
                    "gen0_control": {
                        "commits": gen0_commits,
                        "holdout_mean_pct": round(gen0_holdout_mean, 4),
                        "holdout_gain_vs_base_pp": round(gen0_holdout_mean - base_holdout_mean, 4),
                        "prose_kl_nats": round(gen0_kl, 8),
                        "b0_retention_pct": round(gen0_b0, 4),
                    },
                    "arms": arm_seed_out,
                }
            )

        editor_sha256_final = _current_editor_sha()
        editor_invariant = (editor_sha256_final == editor_sha256_init)
        require_ok(editor_invariant, "EDITOR_MUTATED", "Frozen specialist editor mutated")

        summary_arms: Dict[str, Any] = {}
        for arm in ARMS:
            kls = [r["arms"][arm]["final_prose_kl_nats"] for r in per_seed_results]
            holds = [r["arms"][arm]["holdout_mean_pct"] for r in per_seed_results]
            gains = [r["arms"][arm]["holdout_gain_vs_base_pp"] for r in per_seed_results]
            b0s = [r["arms"][arm]["final_b0_retention_pct"] for r in per_seed_results]
            cmts = [r["arms"][arm]["commits"] for r in per_seed_results]
            sh_errs = [r["arms"][arm]["max_shell_norm_err"] for r in per_seed_results]
            rel_errs = [r["arms"][arm]["max_real_act_rel_shell_err"] for r in per_seed_results]
            ret_resc = [r["arms"][arm]["retraction_rescues"] for r in per_seed_results]
            summary_arms[arm] = {
                "mean_prose_kl_nats": round(sum(kls) / 5.0, 8),
                "per_seed_prose_kl_nats": kls,
                "mean_holdout_pct": round(sum(holds) / 5.0, 4),
                "mean_holdout_gain_pp": round(sum(gains) / 5.0, 4),
                "per_seed_holdout_gain_pp": gains,
                "mean_b0_retention_pct": round(sum(b0s) / 5.0, 4),
                "min_commits": min(cmts),
                "mean_commits": round(sum(cmts) / 5.0, 4),
                "per_seed_commits": cmts,
                "total_retraction_rescues": sum(ret_resc),
                "per_seed_retraction_rescues": ret_resc,
                "max_shell_norm_err": max(sh_errs),
                "max_real_act_rel_shell_err": max(rel_errs),
            }

        kl_a = summary_arms["Arm_A_Naive_Additive_DeltaW"]["per_seed_prose_kl_nats"]
        kl_b = summary_arms["Arm_B_Projected_Additive_FlowNull"]["per_seed_prose_kl_nats"]
        kl_c = summary_arms["Arm_C_Cayley_Tangent_Unprojected"]["per_seed_prose_kl_nats"]
        kl_d = summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["per_seed_prose_kl_nats"]
        hold_a = [r["arms"]["Arm_A_Naive_Additive_DeltaW"]["holdout_mean_pct"] for r in per_seed_results]
        hold_d = [r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["holdout_mean_pct"] for r in per_seed_results]
        hold_base = [r["base_holdout_mean_pct"] for r in per_seed_results]
        hold_gen0 = [r["gen0_control"]["holdout_mean_pct"] for r in per_seed_results]

        contrasts = [
            ("G1_logKL_A_minus_D", [math.log(max(1e-12, v)) for v in kl_a], [math.log(max(1e-12, v)) for v in kl_d]),
            ("G1_rawKL_A_minus_D", kl_a, kl_d),
            ("G2_holdout_D_minus_Base", hold_d, hold_base),
            ("G2_holdout_D_minus_Gen0", hold_d, hold_gen0),
            ("G2_holdout_D_minus_A", hold_d, hold_a),
        ]
        stats_tests = {name: paired_student_t_df4(x, y) for name, x, y in contrasts}
        fam_keys = ("G1_logKL_A_minus_D", "G2_holdout_D_minus_Base", "G2_holdout_D_minus_A")
        p_adj = holm_bonferroni([stats_tests[k]["p_raw"] for k in fam_keys])
        for k, pa in zip(fam_keys, p_adj):
            stats_tests[k]["p_holm"] = round(pa, 8)
            stats_tests[k]["p_raw"] = round(stats_tests[k]["p_raw"], 8)
        for k in ("G1_rawKL_A_minus_D", "G2_holdout_D_minus_Gen0"):
            stats_tests[k]["p_raw"] = round(stats_tests[k]["p_raw"], 8)
            stats_tests[k]["p_holm"] = round(min(1.0, stats_tests[k]["p_raw"] * 3.0), 8)

        mean_kl_a = summary_arms["Arm_A_Naive_Additive_DeltaW"]["mean_prose_kl_nats"]
        mean_kl_b = summary_arms["Arm_B_Projected_Additive_FlowNull"]["mean_prose_kl_nats"]
        mean_kl_c = summary_arms["Arm_C_Cayley_Tangent_Unprojected"]["mean_prose_kl_nats"]
        mean_kl_d = summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["mean_prose_kl_nats"]
        kl_ratio_a_over_d = mean_kl_a / max(1e-12, mean_kl_d)
        kl_ratio_b_over_d = mean_kl_b / max(1e-12, mean_kl_d)
        kl_ratio_c_over_d = mean_kl_c / max(1e-12, mean_kl_d)

        g1_pass = bool(
            kl_ratio_a_over_d >= 2.0
            and summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["mean_holdout_pct"]
            >= summary_arms["Arm_A_Naive_Additive_DeltaW"]["mean_holdout_pct"] - 2.0
            and stats_tests["G1_logKL_A_minus_D"]["p_holm"] < 0.01
        )
        g2_pass = bool(
            summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["min_commits"] >= 4
            and summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["mean_holdout_gain_pp"] >= 5.0
            and stats_tests["G2_holdout_D_minus_Base"]["p_holm"] < 0.01
            and summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["mean_b0_retention_pct"] == 100.0
        )

        max_cayley_shell = max(
            summary_arms["Arm_C_Cayley_Tangent_Unprojected"]["max_shell_norm_err"],
            summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["max_shell_norm_err"],
        )
        poison_total = sum(r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["attacks_total"] for r in per_seed_results)
        poison_blocked = sum(r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["attacks_blocked"] for r in per_seed_results)
        max_rb_param = max(
            max(
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["max_valid_rollback_param_drift"],
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["max_param_rollback_drift"],
            )
            for r in per_seed_results
        )
        max_rb_logit = max(
            max(
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["max_valid_rollback_logit_drift"],
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["max_logit_rollback_drift"],
            )
            for r in per_seed_results
        )
        max_rb_spinor = max(
            max(
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["max_valid_rollback_spinor_drift"],
                r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["max_spinor_rollback_drift"],
            )
            for r in per_seed_results
        )
        all_rb_sha = all(
            r["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"]["all_weights_sha_exact"]
            for r in per_seed_results
        )
        g3_pass = bool(
            max_cayley_shell < SHELL_NORM_MAX_ERR
            and poison_blocked == poison_total
            and poison_total == 30
            and max_rb_param == 0.0
            and max_rb_logit == 0.0
            and max_rb_spinor == 0.0
            and all_rb_sha
        )

        if g1_pass and g2_pass and g3_pass:
            verdict = "CONFIRMED"
        elif g3_pass and (g1_pass or g2_pass):
            verdict = "PARTIAL"
        else:
            verdict = "FALSIFIED"

        src_path = Path(__file__).resolve()
        prereg_path = src_path.parent / "PREREG_S132B_AMENDMENT2.md"
        result: Dict[str, Any] = {
            "schema": "s132b_cayley_retraction_results_v1",
            "source_file": src_path.name,
            "source_sha256": file_sha256(src_path),
            "prereg_amendment2_sha256": file_sha256(prereg_path) if prereg_path.is_file() else "",
            "parent_prereg_sha256": "7c32bb0e9c5c30ffcfbe921fa7fc8218986f9b27767c7864b3530d704ca7efdd",
            "energy_telemetry_policy": "source_binding_and_functional_determinism_only_no_laptop_energy_claims",
            "backbone": {
                "model_id": "HuggingFaceTB/SmolLM2-360M",
                "snapshot": SMOL_SNAPSHOT,
                "model_safetensors_sha256": model_weights_sha,
                "dtype": "float32",
                "allow_tf32": False,
                "d_model": d_model,
                "edit_layers": list(EDIT_LAYERS),
                "edit_rank": EDIT_RANK,
                "flow_rank": FLOW_RANK,
                "flow_energy_explained_wikitext2_val": flow_energy_explained,
                "wikitext2_val_parquet_sha256": wikitext_val_sha,
                "wikitext2_test_parquet_sha256": wikitext_test_sha,
                "device_name": torch.cuda.get_device_name(0),
            },
            "cs08_budget": compute_cs08_budget(d_model=d_model, rank=EDIT_RANK, n_layers=len(EDIT_LAYERS)),
            "frozen_specialist_editor": {
                "editor_sha256_init": editor_sha256_init,
                "editor_sha256_final": editor_sha256_final,
                "editor_sha256_invariant": editor_invariant,
            },
            "seeds": list(seeds),
            "steps_per_round": steps_per_round,
            "lr": lr,
            "total_wall_s": round(time.perf_counter() - t_all_start, 3),
            "summary_arms": summary_arms,
            "summary_base_holdout_mean_pct": round(sum(hold_base) / 5.0, 4),
            "summary_gen0_holdout_mean_pct": round(sum(hold_gen0) / 5.0, 4),
            "kl_reduction_ratios": {
                "Arm_A_over_Arm_D": round(kl_ratio_a_over_d, 4),
                "Arm_B_over_Arm_D": round(kl_ratio_b_over_d, 4),
                "Arm_C_over_Arm_D": round(kl_ratio_c_over_d, 4),
            },
            "stats_paired_t_df4": stats_tests,
            "gates": {
                "G1_prose_kl_cure": g1_pass,
                "G2_reserve_commits_and_holdout_gain": g2_pass,
                "G3_shell_norm_and_weft16b_rollback": g3_pass,
                "max_cayley_shell_norm_err": max_cayley_shell,
                "retraction_rescues_total": summary_arms["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["total_retraction_rescues"],
                "poison_attacks_blocked": poison_blocked,
                "poison_attacks_total": poison_total,
                "max_rollback_param_drift": max_rb_param,
                "max_rollback_logit_drift": max_rb_logit,
                "max_rollback_spinor_drift": max_rb_spinor,
                "all_rollback_weights_sha_exact": all_rb_sha,
                "verdict": verdict,
            },
            "per_seed": per_seed_results,
        }
        result["result_sha256"] = sha256_hex(canonical_json_bytes(result))
        Path(out_json_path).write_text(
            json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n",
            encoding="utf-8",
        )
        return result


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S132b SO(d) Cayley Geodesic Step Retraction + Weft 16 B")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--budget-json", action="store_true")
    parser.add_argument("--run-gpu", action="store_true")
    parser.add_argument("--out-json", default="")
    parser.add_argument("--seeds", default="0,1,2,3,4")
    parser.add_argument("--steps-per-round", type=int, default=20)
    parser.add_argument("--lr", type=float, default=3e-3)
    parser.add_argument("--hf-cache", default="")
    args = parser.parse_args(argv)
    if args.budget_json:
        sys.stdout.write(json.dumps(compute_cs08_budget(), sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.cpu_selftest:
        sys.stdout.write(json.dumps(run_stdlib_selftest(), sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.run_gpu:
        require_ok(HAS_TORCH, "TORCH_MISSING", "PyTorch required for --run-gpu")
        require_ok(bool(args.out_json), "OUT_JSON_REQUIRED", "--out-json required")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_gpu_benchmark(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_per_round=args.steps_per_round,
            lr=args.lr,
            hf_cache=(args.hf_cache or None),
        )
        g = res["gates"]
        sys.stdout.write(
            f"S132B_DONE verdict={g['verdict']} G1={g['G1_prose_kl_cure']} "
            f"G2={g['G2_reserve_commits_and_holdout_gain']} G3={g['G3_shell_norm_and_weft16b_rollback']} "
            f"rescues={g['retraction_rescues_total']} KL_A/D={res['kl_reduction_ratios']['Arm_A_over_Arm_D']:.2f}x "
            f"result_sha256={res['result_sha256']}\n"
        )
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
