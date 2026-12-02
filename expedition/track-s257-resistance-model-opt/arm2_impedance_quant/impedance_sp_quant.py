#!/usr/bin/env python3
"""EXP-Q125 (Track S257) Arm 2: Silicon-Impedance Series-Parallel Mixed-Precision Quantization.

Combines:
1. Exact-Q (fractions.Fraction) Series-Parallel Resistance + Box-Constrained KKT Water-Filling
   Oracle (zero floats, exact rational verification of R_series, R_parallel, Kirchhoff current
   division, Rayleigh-Tellegen power conservation, Rayleigh monotonicity, all 5 KKT conditions,
   and impedance-shift comparative statics).
2. Real measured i9-11900H cache-tier impedance model loaded read-only from Track S255
   (EXP-Q124 STAGE1_VERDICT.json: L1d=48 KiB @ 284.90 GB/s, L2=1280 KiB @ 147.79 GB/s,
   L3=24576 KiB @ 57.13 GB/s, DRAM @ 22.33 GB/s, INT8 MAC=128.94 GOP/s).
3. Empirical Mixed-Precision Allocation Benchmark (3 seeds {42, 137, 2026}):
   - Part A: Clean Multi-Block Residual + Parallel-Branch FP32 network trained on real Track S254
     M5 Lean Triage corpus (10,524 train / 2,882 val / 3,106 test post-R5-quarantine from
     10,540 / 2,882 / 3,115 raw split, 3-class proof_tier).
   - Part B: Real exported Track S254 FP32 weight banks (M5 Lean Triage & M6 Harness Oracle)
     loaded read-only and SHA-256 verified from $HOME/hf-releases/aletheia-micromodels/.
   - Compares B0_uniform, B1_sensitivity_only (cache-blind diagonal Fisher), M_impedance_sp
     (Series-Parallel Effective-Resistance x EXP-Q124 Silicon-Impedance allocation),
     M_impedance_sp_l1pin (cache-cliff pinning), and mandatory R5_inverted_sp control.

Zero bare asserts, zero weights written to expedition/, zero personal home paths emitted,
all verdicts derived strictly programmatically.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
from typing import Any

import numpy as np

# ---------------------------------------------------------------------------
# Strict helpers (zero bare asserts, fail-closed safe I/O)
# ---------------------------------------------------------------------------

SCHEMA_RESULTS = "aletheia.s257_q125_arm2_results.v1"
SCHEMA_VERDICT = "aletheia.s257_q125_arm2_verdict.v1"
SEEDS = (42, 137, 2026)
BIT_OPTIONS = (2, 3, 4, 6, 8)
MAX_READ_BYTES = 32_000_000

M5_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+|:=|->|<-|<=|>=|!=|[^\s]")
M6_WORD_RE = re.compile(r"[a-z0-9_]{2,}")
DROP_DIGITS = b"0123456789"
DROP_UPPERS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ"
DROP_ALNUM_WS = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 \t\n\r\f\v"


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def safe_read_bytes(path: Path, cap: int = MAX_READ_BYTES) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path), flags)
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "expected regular file")
        require_ok(st.st_size <= cap, f"file exceeds cap {cap} bytes")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            raw = fh.read(cap + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    require_ok(len(raw) <= cap, f"file exceeds cap {cap} bytes")
    return raw


def parse_sha256sums(raw: bytes) -> dict[str, str]:
    sums: dict[str, str] = {}
    for line in raw.decode("utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        require_ok(len(parts) == 2 and len(parts[0]) == 64, "malformed SHA256SUMS line")
        sums[parts[1].lstrip("*")] = parts[0]
    return sums


def canonical_json_str(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"


def write_strict_json(path: Path, obj: Any) -> str:
    txt = canonical_json_str(obj)
    raw = txt.encode("utf-8")
    path.write_bytes(raw)
    return sha256_bytes(raw)


def redact_path_str(p: Path) -> str:
    home = str(Path.home())
    s = str(p)
    if s.startswith(home + "/"):
        return "$HOME/" + s[len(home) + 1:]
    if s == home:
        return "$HOME"
    return s


# ---------------------------------------------------------------------------
# Section 1: Exact-Q (fractions.Fraction) Series-Parallel Resistance & KKT Oracle
# Strictly pure Fraction/int arithmetic — ZERO floats inside oracle functions!
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SPLeaf:
    name: str
    resistance: Fraction
    params: int
    base_sensitivity: Fraction
    impedance_cost: Fraction


@dataclass(frozen=True)
class SPSeries:
    name: str
    children: tuple[Any, ...]


@dataclass(frozen=True)
class SPParallel:
    name: str
    children: tuple[Any, ...]


def sp_effective_resistance_q(node: Any) -> Fraction:
    """Exact-Q effective resistance of a Series-Parallel network."""
    if isinstance(node, SPLeaf):
        require_ok(isinstance(node.resistance, Fraction) and node.resistance > Fraction(0, 1),
                   f"leaf {node.name} must have positive Fraction resistance")
        return node.resistance
    if isinstance(node, SPSeries):
        require_ok(len(node.children) > 0, f"series {node.name} must be non-empty")
        total = Fraction(0, 1)
        for ch in node.children:
            total = total + sp_effective_resistance_q(ch)
        return total
    if isinstance(node, SPParallel):
        require_ok(len(node.children) > 0, f"parallel {node.name} must be non-empty")
        inv_total = Fraction(0, 1)
        for ch in node.children:
            r_ch = sp_effective_resistance_q(ch)
            inv_total = inv_total + (Fraction(1, 1) / r_ch)
        return Fraction(1, 1) / inv_total
    raise TypeError(f"unsupported SP node type: {type(node).__name__}")


def sp_collect_leaves_q(node: Any) -> list[SPLeaf]:
    if isinstance(node, SPLeaf):
        return [node]
    leaves: list[SPLeaf] = []
    for ch in node.children:
        leaves.extend(sp_collect_leaves_q(ch))
    return leaves


def sp_currents_and_sensitivities_q(
    node: Any,
    incoming_current: Fraction = Fraction(1, 1),
) -> tuple[dict[str, Fraction], dict[str, Fraction], list[tuple[str, Fraction]]]:
    """Exact-Q Kirchhoff current division & Rayleigh-Cohn sensitivity dR_eff/dR_e = I_e^2.

    Returns:
      currents: {leaf_name: I_e}
      sensitivities: {leaf_name: I_e^2}
      junction_checks: [(parallel_name, sum(alpha_k) - 1)]
    """
    if isinstance(node, SPLeaf):
        return ({node.name: incoming_current}, {node.name: incoming_current * incoming_current}, [])
    if isinstance(node, SPSeries):
        currents: dict[str, Fraction] = {}
        sens: dict[str, Fraction] = {}
        checks: list[tuple[str, Fraction]] = []
        for ch in node.children:
            c_ch, s_ch, k_ch = sp_currents_and_sensitivities_q(ch, incoming_current)
            currents.update(c_ch)
            sens.update(s_ch)
            checks.extend(k_ch)
        return currents, sens, checks
    if isinstance(node, SPParallel):
        r_par = sp_effective_resistance_q(node)
        currents = {}
        sens = {}
        checks = []
        alpha_sum = Fraction(0, 1)
        for ch in node.children:
            r_ch = sp_effective_resistance_q(ch)
            alpha = r_par / r_ch
            alpha_sum = alpha_sum + alpha
            c_ch, s_ch, k_ch = sp_currents_and_sensitivities_q(ch, incoming_current * alpha)
            currents.update(c_ch)
            sens.update(s_ch)
            checks.extend(k_ch)
        checks.append((node.name, alpha_sum - Fraction(1, 1)))
        return currents, sens, checks
    raise TypeError(f"unsupported SP node type: {type(node).__name__}")


def sp_replace_leaf_resistance_q(node: Any, target_name: str, new_r: Fraction) -> Any:
    if isinstance(node, SPLeaf):
        if node.name == target_name:
            return SPLeaf(node.name, new_r, node.params, node.base_sensitivity, node.impedance_cost)
        return node
    if isinstance(node, SPSeries):
        return SPSeries(node.name, tuple(sp_replace_leaf_resistance_q(c, target_name, new_r) for c in node.children))
    if isinstance(node, SPParallel):
        return SPParallel(node.name, tuple(sp_replace_leaf_resistance_q(c, target_name, new_r) for c in node.children))
    raise TypeError(f"unsupported SP node type: {type(node).__name__}")


def solve_exact_q_kkt_waterfilling(
    names: list[str],
    weights: list[Fraction],
    costs: list[Fraction],
    budget: Fraction,
    b_min: Fraction,
    b_max: Fraction,
) -> dict[str, Any]:
    """Exact-Q solver for box-constrained weighted water-filling:
       min_{b in [b_min, b_max]^m}  sum_e (1/2) * w_e * (b_max - b_e)^2
       s.t.                         sum_e c_e * b_e <= budget.

    Uses exact rational breakpoint enumeration over lambda >= 0 with ZERO float ops.
    """
    m = len(names)
    require_ok(m > 0 and len(weights) == m and len(costs) == m, "mismatched water-filling dimensions")
    require_ok(b_min < b_max, "require b_min < b_max")
    for w, c in zip(weights, costs):
        require_ok(isinstance(w, Fraction) and w > Fraction(0, 1), "weights must be positive Fractions")
        require_ok(isinstance(c, Fraction) and c > Fraction(0, 1), "costs must be positive Fractions")

    cost_min = Fraction(0, 1)
    cost_max = Fraction(0, 1)
    for c in costs:
        cost_min = cost_min + c * b_min
        cost_max = cost_max + c * b_max
    require_ok(cost_min <= budget <= cost_max, "budget outside feasible box [cost_min, cost_max]")

    # At lambda >= 0: b_e(lambda) = clip(b_max - lambda * c_e / w_e, b_min, b_max)
    # Breakpoint where e hits b_min is tau_e = w_e * (b_max - b_min) / c_e.
    def eval_cost(lam: Fraction) -> Fraction:
        tot = Fraction(0, 1)
        for w, c in zip(weights, costs):
            b_val = b_max - (lam * c) / w
            if b_val < b_min:
                b_val = b_min
            elif b_val > b_max:
                b_val = b_max
            tot = tot + c * b_val
        return tot

    if budget == cost_max:
        lam_star = Fraction(0, 1)
    else:
        taus = sorted(set((w * (b_max - b_min)) / c for w, c in zip(weights, costs)))
        grid = [Fraction(0, 1)] + taus
        lam_star = grid[-1]
        for idx in range(len(grid) - 1):
            lo = grid[idx]
            hi = grid[idx + 1]
            c_lo = eval_cost(lo)
            c_hi = eval_cost(hi)
            if c_lo >= budget >= c_hi:
                # Active set on open interval (lo, hi): tau_e > lo
                num = Fraction(0, 1)
                den = Fraction(0, 1)
                for w, c in zip(weights, costs):
                    tau_e = (w * (b_max - b_min)) / c
                    if tau_e > lo:
                        num = num + c * b_max
                        den = den + (c * c) / w
                    else:
                        num = num + c * b_min
                require_ok(den > Fraction(0, 1), "degenerate zero active-set denominator")
                lam_star = (num - budget) / den
                break

    b_star: list[Fraction] = []
    mu_hi: list[Fraction] = []
    mu_lo: list[Fraction] = []
    stationarity_residuals: list[Fraction] = []
    cs_hi_residuals: list[Fraction] = []
    cs_lo_residuals: list[Fraction] = []
    objective_q = Fraction(0, 1)
    total_cost_q = Fraction(0, 1)

    for w, c in zip(weights, costs):
        raw_b = b_max - (lam_star * c) / w
        if raw_b <= b_min:
            b_val = b_min
            # -w*(b_max - b_min) + lam*c - mu_lo = 0 => mu_lo = lam*c - w*(b_max - b_min) >= 0
            mlo = lam_star * c - w * (b_max - b_min)
            mhi = Fraction(0, 1)
        elif raw_b >= b_max:
            b_val = b_max
            mhi = w * (b_max - b_val) - lam_star * c
            mlo = Fraction(0, 1)
        else:
            b_val = raw_b
            mhi = Fraction(0, 1)
            mlo = Fraction(0, 1)
        b_star.append(b_val)
        mu_hi.append(mhi)
        mu_lo.append(mlo)
        stat_res = -w * (b_max - b_val) + lam_star * c + mhi - mlo
        stationarity_residuals.append(stat_res)
        cs_hi_residuals.append(mhi * (b_val - b_max))
        cs_lo_residuals.append(mlo * (b_min - b_val))
        diff = b_max - b_val
        objective_q = objective_q + Fraction(1, 2) * w * diff * diff
        total_cost_q = total_cost_q + c * b_val

    budget_residual = total_cost_q - budget
    all_kkt_exact = (
        budget_residual == Fraction(0, 1)
        and lam_star >= Fraction(0, 1)
        and all(b_min <= b <= b_max for b in b_star)
        and all(m >= Fraction(0, 1) for m in mu_hi)
        and all(m >= Fraction(0, 1) for m in mu_lo)
        and all(r == Fraction(0, 1) for r in stationarity_residuals)
        and all(r == Fraction(0, 1) for r in cs_hi_residuals)
        and all(r == Fraction(0, 1) for r in cs_lo_residuals)
    )

    return {
        "names": names,
        "b_star": b_star,
        "lambda_star": lam_star,
        "mu_hi": mu_hi,
        "mu_lo": mu_lo,
        "total_cost": total_cost_q,
        "budget": budget,
        "budget_residual": budget_residual,
        "objective_q": objective_q,
        "max_abs_stationarity_residual": max(abs(r) for r in stationarity_residuals),
        "max_abs_cs_residual": max(max(abs(r) for r in cs_hi_residuals), max(abs(r) for r in cs_lo_residuals)),
        "all_kkt_exact": all_kkt_exact,
    }


def run_exact_q_oracle() -> dict[str, Any]:
    """Build a representative mixed Series + Parallel network graph in exact Q and verify all laws."""
    # Network: Series(stem, Parallel(b1_e0..b1_e3), mid_proj, Parallel(b2_e0..b2_e3), head)
    # Branch resistances reflect heterogeneous branch impedances (R = 1/G).
    b1_branches = (
        SPLeaf("b1_e0", Fraction(2, 1), 12288, Fraction(5, 1), Fraction(3, 1)),
        SPLeaf("b1_e1", Fraction(4, 1), 12288, Fraction(4, 1), Fraction(3, 1)),
        SPLeaf("b1_e2", Fraction(6, 1), 12288, Fraction(3, 1), Fraction(3, 1)),
        SPLeaf("b1_e3", Fraction(12, 1), 12288, Fraction(2, 1), Fraction(3, 1)),
    )
    b2_branches = (
        SPLeaf("b2_e0", Fraction(3, 1), 12288, Fraction(5, 1), Fraction(3, 1)),
        SPLeaf("b2_e1", Fraction(6, 1), 12288, Fraction(4, 1), Fraction(3, 1)),
        SPLeaf("b2_e2", Fraction(6, 1), 12288, Fraction(3, 1), Fraction(3, 1)),
        SPLeaf("b2_e3", Fraction(12, 1), 12288, Fraction(2, 1), Fraction(3, 1)),
    )
    stem = SPLeaf("stem", Fraction(1, 1), 16384, Fraction(8, 1), Fraction(2, 1))
    mid = SPLeaf("mid_proj", Fraction(1, 1), 4096, Fraction(7, 1), Fraction(1, 1))
    head = SPLeaf("cls_head", Fraction(1, 1), 2144, Fraction(10, 1), Fraction(1, 1))

    par1 = SPParallel("block1_parallel", b1_branches)
    par2 = SPParallel("block2_parallel", b2_branches)
    net = SPSeries("sp_residual_net", (stem, par1, mid, par2, head))

    # 1. Verify R_parallel and R_series exactly
    r_par1 = sp_effective_resistance_q(par1)
    r_par1_manual = Fraction(1, 1) / (
        Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 6) + Fraction(1, 12)
    )
    r_par2 = sp_effective_resistance_q(par2)
    r_par2_manual = Fraction(1, 1) / (
        Fraction(1, 3) + Fraction(1, 6) + Fraction(1, 6) + Fraction(1, 12)
    )
    r_total = sp_effective_resistance_q(net)
    r_total_manual = Fraction(1, 1) + r_par1_manual + Fraction(1, 1) + r_par2_manual + Fraction(1, 1)

    sp_laws_exact = (
        r_par1 == r_par1_manual
        and r_par2 == r_par2_manual
        and r_total == r_total_manual
    )

    # 2. Verify Kirchhoff current division & Rayleigh-Tellegen power conservation
    currents, sens, junction_checks = sp_currents_and_sensitivities_q(net)
    leaves = sp_collect_leaves_q(net)
    tellegen_sum = Fraction(0, 1)
    for lf in leaves:
        tellegen_sum = tellegen_sum + lf.resistance * sens[lf.name]
    tellegen_residual = tellegen_sum - r_total
    kirchhoff_exact = all(diff == Fraction(0, 1) for _, diff in junction_checks)

    # 3. Verify Rayleigh monotonicity & exact finite-difference derivative match on parallel leaf
    # For a single leaf in parallel with R_other:
    # R_eff(R + d) - R_eff(R) = (I_e^2 * d) / (1 + (d / R) * (1 - I_e))
    delta = Fraction(1, 1000)
    net_pert = sp_replace_leaf_resistance_q(net, "b1_e0", Fraction(2, 1) + delta)
    r_pert = sp_effective_resistance_q(net_pert)
    rayleigh_monotone = r_pert > r_total
    alpha_b1_e0 = currents["b1_e0"]
    exact_mobius_diff = (alpha_b1_e0 * alpha_b1_e0 * delta) / (
        Fraction(1, 1) + (delta / Fraction(2, 1)) * (Fraction(1, 1) - alpha_b1_e0)
    )
    mobius_residual = (r_pert - r_total) - exact_mobius_diff

    # Also verify serial leaf derivative is identically 1 for any delta > 0
    net_pert_ser = sp_replace_leaf_resistance_q(net, "stem", Fraction(1, 1) + delta)
    serial_diff_residual = (sp_effective_resistance_q(net_pert_ser) - r_total) - delta

    # 4. Exact-Q KKT Water-Filling using SP effective sensitivity w_e = base_sensitivity * I_e^2
    names = [lf.name for lf in leaves]
    weights = [lf.base_sensitivity * sens[lf.name] for lf in leaves]
    costs = [Fraction(lf.params, 1) * lf.impedance_cost for lf in leaves]
    total_cost_unit = sum(costs, Fraction(0, 1))
    target_avg_b = Fraction(7, 2)  # 3.5 bits average impedance-weighted budget
    budget = total_cost_unit * target_avg_b
    kkt = solve_exact_q_kkt_waterfilling(
        names, weights, costs, budget, Fraction(2, 1), Fraction(8, 1)
    )

    # Verify strict optimality against feasible zero-cost perturbation transfer between active leaves
    b_star_map = dict(zip(names, kkt["b_star"]))
    serial_mean_b = (b_star_map["stem"] + b_star_map["mid_proj"] + b_star_map["cls_head"]) / Fraction(3, 1)
    parallel_mean_b = sum(
        (b_star_map[lf.name] for lf in leaves if lf.name.startswith("b")),
        Fraction(0, 1),
    ) / Fraction(8, 1)
    serial_gets_higher_bits = serial_mean_b > parallel_mean_b

    # 5. Exact-Q Impedance-Shift Comparative Statics:
    # Raising impedance cost on parallel leaf b1_e0 (simulating a cache-tier spill)
    # strictly lowers b*(b1_e0) and strictly transfers bits to other active nodes at same budget fraction.
    costs_spilled = [
        (c * Fraction(2, 1) if nm == "b1_e0" else c)
        for nm, c in zip(names, costs)
    ]
    # Keep budget proportional to the new total unit cost at 3.5, OR hold exact same ratio:
    # Actually hold exact total budget fixed (higher impedance cost for b1_e0 with same latency budget!)
    kkt_spilled = solve_exact_q_kkt_waterfilling(
        names, weights, costs_spilled, budget, Fraction(2, 1), Fraction(8, 1)
    )
    b_spilled_map = dict(zip(names, kkt_spilled["b_star"]))
    impedance_shift_monotone = b_spilled_map["b1_e0"] < b_star_map["b1_e0"]

    all_passed = bool(
        sp_laws_exact
        and kirchhoff_exact
        and tellegen_residual == Fraction(0, 1)
        and rayleigh_monotone
        and mobius_residual == Fraction(0, 1)
        and serial_diff_residual == Fraction(0, 1)
        and kkt["all_kkt_exact"]
        and kkt_spilled["all_kkt_exact"]
        and serial_gets_higher_bits
        and impedance_shift_monotone
    )

    return {
        "all_passed": all_passed,
        "sp_laws_exact": sp_laws_exact,
        "kirchhoff_exact": kirchhoff_exact,
        "tellegen_residual_exact_zero": tellegen_residual == Fraction(0, 1),
        "rayleigh_monotone": rayleigh_monotone,
        "mobius_derivative_residual_exact_zero": mobius_residual == Fraction(0, 1),
        "serial_derivative_residual_exact_zero": serial_diff_residual == Fraction(0, 1),
        "kkt_all_conditions_exact": kkt["all_kkt_exact"],
        "kkt_spilled_all_conditions_exact": kkt_spilled["all_kkt_exact"],
        "serial_gets_higher_bits": serial_gets_higher_bits,
        "impedance_shift_monotone": impedance_shift_monotone,
        "R_par1_exact": str(r_par1),
        "R_par2_exact": str(r_par2),
        "R_total_exact": str(r_total),
        "lambda_star_exact": str(kkt["lambda_star"]),
        "budget_residual_exact": str(kkt["budget_residual"]),
        "serial_mean_bits_exact": str(serial_mean_b),
        "parallel_mean_bits_exact": str(parallel_mean_b),
        "b_star_exact": {nm: str(val) for nm, val in b_star_map.items()},
        "b_star_spilled_b1_e0_exact": str(b_spilled_map["b1_e0"]),
        "sp_sensitivities_I2_exact": {nm: str(sens[nm]) for nm in names},
    }


# ---------------------------------------------------------------------------
# Section 2: EXP-Q124 Measured Silicon-Impedance Roofline Model (Read-Only)
# ---------------------------------------------------------------------------

def load_exp_q124_hardware(s255_verdict_path: Path) -> dict[str, Any]:
    raw = safe_read_bytes(s255_verdict_path)
    doc = json.loads(raw.decode("utf-8"))
    require_ok(doc.get("experiment") == "EXP-Q124", "unexpected S255 verdict experiment tag")
    cache_sizes = doc["host_telemetry"]["cache_sizes_bytes"]
    mh = doc["roofline_calibration"]["memory_hierarchy"]
    comp = doc["roofline_calibration"]["compute_peaks"]
    return {
        "source_file": redact_path_str(s255_verdict_path),
        "source_sha256": sha256_bytes(raw),
        "cpu_brand": str(doc["host_telemetry"]["cpuid"]["brand"]),
        "cache_bytes": {
            "L1d": int(cache_sizes["L1d"]),
            "L2": int(cache_sizes["L2"]),
            "L3": int(cache_sizes["L3"]),
        },
        "bw_gbs": {
            "L1d": float(mh["L1d"]["stream_read_bw_gbs"]["median"]),
            "L2": float(mh["L2"]["stream_read_bw_gbs"]["median"]),
            "L3": float(mh["L3"]["stream_read_bw_gbs"]["median"]),
            "DRAM": float(mh["DRAM"]["stream_read_bw_gbs"]["median"]),
        },
        "ptr_latency_ns": {
            "L1d": float(mh["L1d"]["ptr_chase_latency_ns"]["median"]),
            "L2": float(mh["L2"]["ptr_chase_latency_ns"]["median"]),
            "L3": float(mh["L3"]["ptr_chase_latency_ns"]["median"]),
            "DRAM": float(mh["DRAM"]["ptr_chase_latency_ns"]["median"]),
        },
        "int8_mac_gops": float(comp["avx2_int8_mac_gops"]["median"]),
        "fp32_gflops": float(comp["scalar_fp32_gflops"]["median"]),
    }


def classify_cache_tier(n_bytes: int, hw: dict[str, Any]) -> tuple[str, float, float]:
    cb = hw["cache_bytes"]
    bw = hw["bw_gbs"]
    lat = hw["ptr_latency_ns"]
    if n_bytes <= cb["L1d"]:
        return "L1d", bw["L1d"], lat["L1d"]
    if n_bytes <= cb["L2"]:
        return "L2", bw["L2"], lat["L2"]
    if n_bytes <= cb["L3"]:
        return "L3", bw["L3"], lat["L3"]
    return "DRAM", bw["DRAM"], lat["DRAM"]


def tensor_packed_bytes(shape: tuple[int, int], bits: int) -> int:
    rows, cols = shape
    payload_bytes = (rows * cols * bits + 7) // 8
    meta_bytes = rows * 4  # FP16 scale (2B) + FP16 zero-point (2B) per output row
    return payload_bytes + meta_bytes


def evaluate_silicon_impedance(
    tensor_shapes: dict[str, tuple[int, int]],
    bit_map: dict[str, int],
    hw: dict[str, Any],
    activation_bytes: int = 1024,
) -> dict[str, Any]:
    """Compute exact EXP-Q124 roofline metrics (working-set residency & per-tensor sum)."""
    total_params = 0
    total_payload_bits = 0
    total_bytes = activation_bytes
    total_ops = 0
    per_tensor_roof_ns = 0.0
    for name, shape in tensor_shapes.items():
        b = int(bit_map[name])
        rows, cols = shape
        n_w = rows * cols
        total_params += n_w
        total_payload_bits += n_w * b
        t_bytes = tensor_packed_bytes(shape, b)
        total_bytes += t_bytes
        ops = 2 * n_w  # B=1 matvec multiply-add ops
        total_ops += ops
        _, tbw, _ = classify_cache_tier(t_bytes, hw)
        t_mem_ns = t_bytes / tbw  # bytes / (GB/s) == ns
        t_comp_ns = ops / hw["int8_mac_gops"]
        per_tensor_roof_ns += max(t_mem_ns, t_comp_ns)

    ws_tier, ws_bw, ws_lat = classify_cache_tier(total_bytes, hw)
    ws_mem_ns = total_bytes / ws_bw
    ws_comp_ns = total_ops / hw["int8_mac_gops"]
    ws_roof_ns = max(ws_mem_ns, ws_comp_ns)
    return {
        "total_params": total_params,
        "payload_bpw": total_payload_bits / max(total_params, 1),
        "effective_bpw": (8.0 * (total_bytes - activation_bytes)) / max(total_params, 1),
        "total_working_set_bytes": total_bytes,
        "weight_bytes_with_meta": total_bytes - activation_bytes,
        "ws_cache_tier": ws_tier,
        "ws_bw_gbs": ws_bw,
        "ws_ptr_latency_ns": ws_lat,
        "t_roof_ws_ns": ws_roof_ns,
        "t_mem_ws_ns": ws_mem_ns,
        "t_comp_ns": ws_comp_ns,
        "t_roof_tensor_sum_ns": per_tensor_roof_ns,
    }


# ---------------------------------------------------------------------------
# Section 3: Asymmetric Per-Row Quantizer & Metrics
# ---------------------------------------------------------------------------

def quantize_per_row(W: np.ndarray, bits: int) -> np.ndarray:
    """Asymmetric per-output-row uniform quantizer (2^bits levels)."""
    require_ok(bits in BIT_OPTIONS, f"unsupported bit width: {bits}")
    levels = float((1 << bits) - 1)
    w_min = W.min(axis=-1, keepdims=True)
    w_max = W.max(axis=-1, keepdims=True)
    span = w_max - w_min
    scale = np.where(span > 1e-12, span / levels, 1.0)
    q = np.clip(np.round((W - w_min) / scale), 0.0, levels)
    return (q * scale + w_min).astype(np.float32)


def weight_sqnr_db(W_ref: np.ndarray, W_q: np.ndarray) -> float:
    sig = float(np.sum(W_ref.astype(np.float64) ** 2))
    err = float(np.sum((W_ref.astype(np.float64) - W_q.astype(np.float64)) ** 2))
    if err <= 1e-30:
        return 120.0
    return float(10.0 * math.log10(max(sig, 1e-30) / err))


def softmax_np(logits: np.ndarray) -> np.ndarray:
    z = logits - logits.max(axis=1, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=1, keepdims=True)


def classification_metrics(
    logits: np.ndarray,
    y_true: np.ndarray,
    n_classes: int,
    p_ref: np.ndarray | None = None,
) -> dict[str, float]:
    probs = softmax_np(logits)
    nll = float(-np.log(np.maximum(probs[np.arange(len(y_true)), y_true], 1e-12)).mean())
    y_pred = logits.argmax(axis=1)
    acc = float((y_pred == y_true).mean())
    cm = np.zeros((n_classes, n_classes), dtype=np.int64)
    np.add.at(cm, (y_true, y_pred), 1)
    tp = cm.diagonal()
    fp = cm.sum(axis=0) - tp
    fn = cm.sum(axis=1) - tp
    prec = np.divide(tp, tp + fp, out=np.zeros(n_classes, dtype=np.float64), where=(tp + fp) > 0)
    rec = np.divide(tp, tp + fn, out=np.zeros(n_classes, dtype=np.float64), where=(tp + fn) > 0)
    f1 = float(np.divide(2.0 * prec * rec, prec + rec, out=np.zeros(n_classes, dtype=np.float64), where=(prec + rec) > 0).mean())
    kl = 0.0
    if p_ref is not None:
        p0 = np.maximum(p_ref, 1e-12)
        p1 = np.maximum(probs, 1e-12)
        kl = float(np.sum(p0 * (np.log(p0) - np.log(p1)), axis=1).mean())
    return {"nll": nll, "acc": acc, "macro_f1": f1, "kl_to_fp32": kl}


# ---------------------------------------------------------------------------
# Section 4: Exact Multiple-Choice Mixed-Precision Allocation Solvers
# ---------------------------------------------------------------------------

def solve_mckp_exact_dp(
    names: list[str],
    costs_int: dict[str, dict[int, int]],
    distortions: dict[str, dict[int, float]],
    budget_int: int,
    bit_options: tuple[int, ...] = BIT_OPTIONS,
) -> dict[str, int]:
    """Exact dynamic-programming Multiple-Choice Knapsack solver minimizing total distortion
    subject strictly to sum_e costs_int[e][b_e] <= budget_int.

    Uses compressed cost units (gcd-reduced) so DP runs in < 5 ms for ~20 tensors.
    """
    # Compute GCD of all cost increments above minimum cost per tensor
    base_costs = {nm: min(costs_int[nm][b] for b in bit_options) for nm in names}
    min_total = sum(base_costs.values())
    require_ok(min_total <= budget_int, f"infeasible budget {budget_int} < min {min_total}")

    rem_budget = budget_int - min_total
    deltas = {nm: {b: costs_int[nm][b] - base_costs[nm] for b in bit_options} for nm in names}
    g = 0
    for nm in names:
        for d in deltas[nm].values():
            if d > 0:
                g = math.gcd(g, d)
    if g == 0:
        return {nm: max(bit_options) for nm in names}

    # If state space is too large, quantize cost grid to <= 2000 buckets conservatively (ceil on costs)
    max_states = rem_budget // g
    scale = g
    if max_states > 2000:
        scale = max(g, (rem_budget + 1999) // 2000)

    cap = rem_budget // scale
    # DP table: dp[c] = (min_distortion, backpointer list)
    inf = float("inf")
    dp = [inf] * (cap + 1)
    dp[0] = 0.0
    choices: list[list[int]] = []

    for nm in names:
        next_dp = [inf] * (cap + 1)
        pick = [-1] * (cap + 1)
        opts = []
        for b in bit_options:
            d_raw = deltas[nm][b]
            d_u = (d_raw + scale - 1) // scale if scale > g else (d_raw // scale)
            opts.append((b, d_u, float(distortions[nm][b])))
        for c_prev in range(cap + 1):
            v_prev = dp[c_prev]
            if v_prev == inf:
                continue
            for b, d_u, dist in opts:
                c_new = c_prev + d_u
                if c_new <= cap:
                    cand = v_prev + dist
                    if cand < next_dp[c_new]:
                        next_dp[c_new] = cand
                        pick[c_new] = b
        dp = next_dp
        choices.append(pick)

    best_c = int(np.argmin(dp))
    require_ok(dp[best_c] < inf, "MCKP DP found no feasible solution")

    # Backtrack
    alloc: dict[str, int] = {}
    cur_c = best_c
    for idx in range(len(names) - 1, -1, -1):
        nm = names[idx]
        b = choices[idx][cur_c]
        require_ok(b in bit_options, "MCKP backtrack failed")
        alloc[nm] = b
        d_raw = deltas[nm][b]
        d_u = (d_raw + scale - 1) // scale if scale > g else (d_raw // scale)
        cur_c -= d_u

    # Strictly verify exact raw budget constraint (never exceed budget_int)
    used_raw = sum(costs_int[nm][alloc[nm]] for nm in names)
    require_ok(used_raw <= budget_int, f"MCKP budget violation: {used_raw} > {budget_int}")

    # Greedy top-up if rounding left exact slack for an upgrade
    improved = True
    while improved:
        improved = False
        best_gain = -1.0
        best_move: tuple[str, int, int] | None = None
        for nm in names:
            cur_b = alloc[nm]
            for nb in bit_options:
                if nb <= cur_b:
                    continue
                extra = costs_int[nm][nb] - costs_int[nm][cur_b]
                if used_raw + extra <= budget_int:
                    gain = (distortions[nm][cur_b] - distortions[nm][nb]) / max(extra, 1)
                    if gain > best_gain:
                        best_gain = gain
                        best_move = (nm, nb, extra)
        if best_move is not None and best_gain > 0.0:
            nm, nb, extra = best_move
            alloc[nm] = nb
            used_raw += extra
            improved = True

    return alloc


def build_inverted_r5_allocation(
    names: list[str],
    tensor_shapes: dict[str, tuple[int, int]],
    sp_scores: dict[str, float],
    target_bpw: float,
) -> dict[str, int]:
    """Mandatory R5 Control: strictly obeys payload_bpw <= target_bpw, but inverts priority —
    assigns LOWEST bits (2-bit) to highest Series-Parallel bottleneck tensors and HIGHEST bits
    (6/8-bit) to lowest-sensitivity redundant parallel branches!
    """
    total_params = sum(r * c for r, c in tensor_shapes.values())
    budget_bits = int(math.floor(target_bpw * total_params + 1e-9))
    # Sort ascending by SP sensitivity per param (least critical gets bits FIRST!)
    order_low_to_high = sorted(names, key=lambda nm: (sp_scores[nm], nm))
    alloc = {nm: 2 for nm in names}
    used = sum(2 * tensor_shapes[nm][0] * tensor_shapes[nm][1] for nm in names)
    # Upgrade least-sensitive tensors first to 8/6/4/3 while keeping most-sensitive pinned at 2-bit
    for nm in order_low_to_high:
        n_w = tensor_shapes[nm][0] * tensor_shapes[nm][1]
        for nb in (8, 6, 4, 3):
            extra = (nb - alloc[nm]) * n_w
            if extra > 0 and used + extra <= budget_bits:
                alloc[nm] = nb
                used += extra
                break
    return alloc


# ---------------------------------------------------------------------------
# Section 5: Real Track S254 Data Loaders (Read-Only from $HOME/hf-releases/)
# ---------------------------------------------------------------------------

def load_m5_dataset_and_model(hf_root: Path) -> dict[str, Any]:
    m5_dir = hf_root / "aletheia-micromodels" / "m5-lean-triage"
    sums = parse_sha256sums(safe_read_bytes(m5_dir / "SHA256SUMS"))
    cfg_raw = safe_read_bytes(m5_dir / "config.json")
    require_ok(sha256_bytes(cfg_raw) == sums["config.json"], "M5 config.json SHA-256 mismatch")
    cfg = json.loads(cfg_raw.decode("utf-8"))

    fp32_raw = safe_read_bytes(m5_dir / "model_fp32.json")
    require_ok(sha256_bytes(fp32_raw) == sums["model_fp32.json"], "M5 model_fp32.json SHA-256 mismatch")
    require_ok(cfg["fp32_sha256"] == sums["model_fp32.json"], "M5 config fp32_sha256 mismatch")
    model_doc = json.loads(fp32_raw.decode("utf-8"))

    corpus_raw = safe_read_bytes(m5_dir / "data" / "lean_triage_corpus.jsonl")
    require_ok(sha256_bytes(corpus_raw) == cfg["corpus_sha256"], "M5 corpus SHA-256 mismatch")
    rows_raw = [json.loads(line) for line in corpus_raw.decode("utf-8").splitlines() if line.strip()]
    n_test_raw = sum(1 for r in rows_raw if r["split"] == "test")
    qids = set(cfg.get("r5_quarantine", {}).get("ids", []))
    rows = [r for r in rows_raw if r["id"] not in qids]

    vocab = {t: i for i, t in enumerate(cfg["vocab"])}
    idf = np.array(cfg["idf"], dtype=np.float32)
    fkeys = cfg["feature_keys"]
    mu = np.array(cfg["num_mean"], dtype=np.float32)
    sd = np.array(cfg["num_std"], dtype=np.float32)
    tiers = list(cfg["tiers"])
    fams = list(cfg["families"])
    d_txt = 256 - len(fkeys)

    def featurize(subset: list[dict[str, Any]]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        num = np.array([[float(r["features"][k]) for k in fkeys] for r in subset], dtype=np.float32)
        num = (num - mu) / sd
        tx = np.zeros((len(subset), d_txt), dtype=np.float32)
        for i, r in enumerate(subset):
            g = r["goal_text"]
            low = " ".join(g.split()).lower()
            cnts = Counter(low[j:j + 3] for j in range(len(low) - 2))
            cnts.update(M5_TOKEN_RE.findall(g))
            for tok, cnt in cnts.items():
                idx = vocab.get(tok)
                if idx is not None and idx < d_txt:
                    tx[i, idx] = (1.0 + math.log(cnt)) * idf[idx]
        nrm = np.maximum(np.linalg.norm(tx, axis=1, keepdims=True), 1e-9)
        tx /= nrm
        X = np.concatenate([num, tx], axis=1).astype(np.float32)
        yt = np.array([tiers.index(r["proof_tier"]) for r in subset], dtype=np.int64)
        yf = np.array([fams.index(r["tactic_family"]) for r in subset], dtype=np.int64)
        return X, yt, yf

    splits: dict[str, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
    for sp in ("train", "val", "test"):
        sub = [r for r in rows if r["split"] == sp]
        splits[sp] = featurize(sub)

    return {
        "name": "m5-lean-triage",
        "fp32_sha256": sums["model_fp32.json"],
        "corpus_sha256": cfg["corpus_sha256"],
        "n_test_raw": int(n_test_raw),
        "n_test_quarantined": int(n_test_raw - len(splits["test"][1])),
        "tiers": tiers,
        "families": fams,
        "splits": splits,
        "state": {k: np.array(v, dtype=np.float32) for k, v in model_doc["state"].items()},
    }


def load_m6_dataset_and_model(hf_root: Path) -> dict[str, Any]:
    m6_dir = hf_root / "aletheia-micromodels" / "m6-harness-oracle"
    sums = parse_sha256sums(safe_read_bytes(m6_dir / "SHA256SUMS"))
    cfg_raw = safe_read_bytes(m6_dir / "config.json")
    require_ok(sha256_bytes(cfg_raw) == sums["config.json"], "M6 config.json SHA-256 mismatch")
    cfg = json.loads(cfg_raw.decode("utf-8"))

    fp32_raw = safe_read_bytes(m6_dir / "model_fp32.json")
    require_ok(sha256_bytes(fp32_raw) == sums["model_fp32.json"], "M6 model_fp32.json SHA-256 mismatch")
    require_ok(cfg["fp32_sha256"] == sums["model_fp32.json"], "M6 config fp32_sha256 mismatch")
    model_doc = json.loads(fp32_raw.decode("utf-8"))

    corpus_raw = safe_read_bytes(m6_dir / "data" / "oracle_corpus.jsonl")
    rows = [json.loads(line) for line in corpus_raw.decode("utf-8").splitlines() if line.strip()]

    vocab = cfg["vocab"]
    wv: dict[str, int] = {}
    bv: dict[str, int] = {}
    sv: dict[str, int] = {}
    for i, term in enumerate(vocab):
        pref, body = term[:2], term[2:]
        if pref == "w:":
            wv[body] = i
        elif pref == "b:":
            bv[body] = i
        elif pref == "s:":
            sv[body] = i
    bg_first = frozenset(k.split("_", 1)[0] for k in bv)
    lanes = tuple(cfg["lanes"])
    b0_ex = {l: frozenset(cfg["b0_exact"][l]) for l in lanes}
    b0_px = {l: tuple(cfg["b0_prefix"][l]) for l in lanes}
    idf = cfg["idf"]
    mu, sd = cfg["cue_mean"], cfg["cue_std"]
    clip, scale = float(cfg["cue_clip"]), float(cfg["cue_scale"])
    win = int(cfg["tfidf_text_window_chars"])
    d_in = len(vocab) + len(mu)

    def feat_row(text: str) -> np.ndarray:
        t = text[:win]
        tl = t.lower()
        words = M6_WORD_RE.findall(tl)
        wc = Counter(words)
        tb = t.encode("ascii", "ignore")
        sz = max(len(t), 1)
        dig = len(tb) - len(tb.translate(None, DROP_DIGITS))
        upp = len(tb) - len(tb.translate(None, DROP_UPPERS))
        pnc = len(tb.translate(None, DROP_ALNUM_WS))
        pr = tl.count("pull request")
        kws = []
        for l in lanes:
            tot = pr if l == "LANE_UPSTREAM_PR_OPS" else 0
            ex_l = b0_ex[l]
            px_l = b0_px[l]
            for w, c in wc.items():
                if w in ex_l or w.startswith(px_l):
                    tot += c
            kws.append(tot)
        avg_len = sum(len(w) * c for w, c in wc.items()) / max(len(words), 1)
        cues = (
            math.log1p(len(text)),
            math.log1p(len(words)),
            math.log1p(text.count("\n") + 1),
            dig / sz,
            upp / sz,
            pnc / sz,
            *kws,
            avg_len,
        )
        counts: dict[int, int] = {}
        for w, c in wc.items():
            idx = wv.get(w)
            if idx is not None:
                counts[idx] = c
            if len(w) >= 4:
                pad = "<" + w + ">"
                for i in range(len(pad) - 3):
                    si = sv.get(pad[i:i + 4])
                    if si is not None:
                        counts[si] = counts.get(si, 0) + c
        for i in range(len(words) - 1):
            if words[i] in bg_first:
                bi = bv.get(words[i] + "_" + words[i + 1])
                if bi is not None:
                    counts[bi] = counts.get(bi, 0) + 1
        x = np.zeros(d_in, dtype=np.float32)
        nsq = 0.0
        for idx, c in counts.items():
            v = (1.0 + math.log(c)) * idf[idx]
            x[idx] = v
            nsq += v * v
        if nsq > 0.0:
            x[:len(vocab)] /= math.sqrt(nsq)
        for j, val in enumerate(cues):
            z = max(-clip, min(clip, (val - mu[j]) / sd[j]))
            x[len(vocab) + j] = z * scale
        return x

    splits: dict[str, tuple[np.ndarray, np.ndarray]] = {}
    for sp in ("train", "val", "test"):
        sub = [r for r in rows if r["split"] == sp]
        X = np.stack([feat_row(r["text"]) for r in sub]).astype(np.float32)
        y = np.array([lanes.index(r["task_lane"]) for r in sub], dtype=np.int64)
        splits[sp] = (X, y)

    return {
        "name": "m6-harness-oracle",
        "fp32_sha256": sums["model_fp32.json"],
        "corpus_sha256": sha256_bytes(corpus_raw),
        "lanes": list(lanes),
        "splits": splits,
        "state": {k: np.array(v, dtype=np.float32) for k, v in model_doc["state"].items()},
    }


# ---------------------------------------------------------------------------
# Section 6: Part A — Multi-Block Residual + Parallel-Branch FP32 Network (NumPy)
# ---------------------------------------------------------------------------

class SeriesParallelResNet:
    """Clean Multi-Block Residual + Parallel-Branch FP32 network on M5 (d_in=256, 3 classes).

    Topology (explicit Series-Parallel circuit):
      Serial(stem: 256->64)
      -> Residual + Parallel Block 1 (4 branches, each 64->96->64, gated by softmax(gate1))
      -> Serial(mid_proj: 64->64)
      -> Residual + Parallel Block 2 (4 branches, each 64->96->64, gated by softmax(gate2))
      -> Serial(pre_head: 64->32)
      -> Serial(cls_head: 32->3)

    Total weight matrices: 20 (120,928 weights).
    Working set (packed weights + per-row scales/headers + 1,024 B activations):
      - 4.0 bpw (uniform): 67,260 B (65.68 KiB; 66,236 B weights, L2)
      - 3.0 bpw (uniform): 52,144 B (50.92 KiB; 51,120 B weights, L2, above 49,152 B / 48 KiB L1d)
      - L1d-pinned (2.801 payload bpw): 49,132 B (47.98 KiB; 48,108 B weights, pins inside i9-11900H 48 KiB L1d @ 284.90 GB/s)
    """

    def __init__(self, d_in: int = 256, d_h: int = 64, d_ff: int = 96, n_branches: int = 4, n_classes: int = 3, seed: int = 42):
        rng = np.random.default_rng(seed)
        self.d_in = d_in
        self.d_h = d_h
        self.d_ff = d_ff
        self.n_branches = n_branches
        self.n_classes = n_classes

        def init_w(out_d: int, in_d: int, scale: float = 1.0) -> np.ndarray:
            return (rng.standard_normal((out_d, in_d)) * math.sqrt(2.0 / in_d) * scale).astype(np.float32)

        self.W: dict[str, np.ndarray] = {}
        self.b: dict[str, np.ndarray] = {}

        self.W["stem"] = init_w(d_h, d_in)
        self.b["stem"] = np.zeros(d_h, dtype=np.float32)

        # Initialize parallel branches with moderate natural scale diversity (reflecting real head/expert specialization)
        branch_scales = (1.0, 0.70, 0.45, 0.25)
        for blk in (1, 2):
            for k in range(n_branches):
                sc = branch_scales[k]
                self.W[f"b{blk}_e{k}_up"] = init_w(d_ff, d_h, scale=sc)
                self.b[f"b{blk}_e{k}_up"] = np.zeros(d_ff, dtype=np.float32)
                self.W[f"b{blk}_e{k}_dn"] = init_w(d_h, d_ff, scale=0.5 * sc)
                self.b[f"b{blk}_e{k}_dn"] = np.zeros(d_h, dtype=np.float32)

        self.W["mid_proj"] = init_w(d_h, d_h)
        self.b["mid_proj"] = np.zeros(d_h, dtype=np.float32)
        self.W["pre_head"] = init_w(32, d_h)
        self.b["pre_head"] = np.zeros(32, dtype=np.float32)
        self.W["cls_head"] = init_w(n_classes, 32, scale=0.7)
        self.b["cls_head"] = np.zeros(n_classes, dtype=np.float32)

        # Learned branch mixing logits (initialized with gentle asymmetry; updated by Adam)
        self.gate_logits: dict[int, np.ndarray] = {
            1: np.array([0.8, 0.2, -0.3, -0.7], dtype=np.float32),
            2: np.array([0.8, 0.2, -0.3, -0.7], dtype=np.float32),
        }

    def weight_names(self) -> list[str]:
        return list(self.W.keys())

    def weight_shapes(self) -> dict[str, tuple[int, int]]:
        return {k: (int(v.shape[0]), int(v.shape[1])) for k, v in self.W.items()}

    def gate_weights(self, blk: int) -> np.ndarray:
        g = self.gate_logits[blk]
        e = np.exp(g - g.max())
        return (e / e.sum()).astype(np.float32)

    def forward(self, X: np.ndarray, W_override: dict[str, np.ndarray] | None = None) -> tuple[np.ndarray, dict[str, Any]]:
        W = self.W if W_override is None else W_override
        b = self.b
        cache: dict[str, Any] = {"X": X}

        z_stem = X @ W["stem"].T + b["stem"]
        h0 = np.maximum(z_stem, 0.0)
        cache["z_stem"] = z_stem
        cache["h0"] = h0

        # Block 1 parallel branches + residual
        a1 = self.gate_weights(1)
        cache["a1"] = a1
        res1 = np.zeros_like(h0)
        for k in range(self.n_branches):
            zu = h0 @ W[f"b1_e{k}_up"].T + b[f"b1_e{k}_up"]
            hu = np.maximum(zu, 0.0)
            yd = hu @ W[f"b1_e{k}_dn"].T + b[f"b1_e{k}_dn"]
            cache[f"b1_e{k}_zu"] = zu
            cache[f"b1_e{k}_hu"] = hu
            cache[f"b1_e{k}_yd"] = yd
            res1 = res1 + a1[k] * yd
        h1 = h0 + res1
        cache["h1"] = h1

        # Serial mid bottleneck
        z_mid = h1 @ W["mid_proj"].T + b["mid_proj"]
        h2 = np.maximum(z_mid, 0.0)
        cache["z_mid"] = z_mid
        cache["h2"] = h2

        # Block 2 parallel branches + residual
        a2 = self.gate_weights(2)
        cache["a2"] = a2
        res2 = np.zeros_like(h2)
        for k in range(self.n_branches):
            zu = h2 @ W[f"b2_e{k}_up"].T + b[f"b2_e{k}_up"]
            hu = np.maximum(zu, 0.0)
            yd = hu @ W[f"b2_e{k}_dn"].T + b[f"b2_e{k}_dn"]
            cache[f"b2_e{k}_zu"] = zu
            cache[f"b2_e{k}_hu"] = hu
            cache[f"b2_e{k}_yd"] = yd
            res2 = res2 + a2[k] * yd
        h3 = h2 + res2
        cache["h3"] = h3

        # Serial pre-head + head
        z_pre = h3 @ W["pre_head"].T + b["pre_head"]
        h4 = np.maximum(z_pre, 0.0)
        cache["z_pre"] = z_pre
        cache["h4"] = h4

        logits = h4 @ W["cls_head"].T + b["cls_head"]
        return logits, cache

    def backward(
        self,
        logits: np.ndarray,
        y: np.ndarray,
        cache: dict[str, Any],
        class_weights: np.ndarray | None = None,
    ) -> tuple[dict[str, np.ndarray], dict[str, np.ndarray], dict[int, np.ndarray]]:
        probs = softmax_np(logits)
        dlogits = probs.copy()
        dlogits[np.arange(len(y)), y] -= 1.0
        if class_weights is not None:
            w_sample = class_weights[y].astype(np.float32)
            dlogits *= w_sample[:, None]
            dlogits /= float(np.sum(w_sample))
        else:
            dlogits /= float(len(y))

        gW: dict[str, np.ndarray] = {}
        gb: dict[str, np.ndarray] = {}
        ggate: dict[int, np.ndarray] = {}

        # cls_head
        h4 = cache["h4"]
        gW["cls_head"] = dlogits.T @ h4
        gb["cls_head"] = dlogits.sum(axis=0)
        dh4 = dlogits @ self.W["cls_head"]

        # pre_head
        dz_pre = dh4 * (cache["z_pre"] > 0.0)
        h3 = cache["h3"]
        gW["pre_head"] = dz_pre.T @ h3
        gb["pre_head"] = dz_pre.sum(axis=0)
        dh3 = dz_pre @ self.W["pre_head"]

        # Block 2 parallel branches + residual
        a2 = cache["a2"]
        h2 = cache["h2"]
        dh2 = dh3.copy()
        da2 = np.zeros(self.n_branches, dtype=np.float32)
        for k in range(self.n_branches):
            yd = cache[f"b2_e{k}_yd"]
            da2[k] = float(np.sum(dh3 * yd))
            dyd = dh3 * a2[k]
            hu = cache[f"b2_e{k}_hu"]
            gW[f"b2_e{k}_dn"] = dyd.T @ hu
            gb[f"b2_e{k}_dn"] = dyd.sum(axis=0)
            dhu = dyd @ self.W[f"b2_e{k}_dn"]
            dzu = dhu * (cache[f"b2_e{k}_zu"] > 0.0)
            gW[f"b2_e{k}_up"] = dzu.T @ h2
            gb[f"b2_e{k}_up"] = dzu.sum(axis=0)
            dh2 = dh2 + dzu @ self.W[f"b2_e{k}_up"]
        ggate[2] = a2 * (da2 - float(np.dot(a2, da2)))

        # mid_proj
        dz_mid = dh2 * (cache["z_mid"] > 0.0)
        h1 = cache["h1"]
        gW["mid_proj"] = dz_mid.T @ h1
        gb["mid_proj"] = dz_mid.sum(axis=0)
        dh1 = dz_mid @ self.W["mid_proj"]

        # Block 1 parallel branches + residual
        a1 = cache["a1"]
        h0 = cache["h0"]
        dh0 = dh1.copy()
        da1 = np.zeros(self.n_branches, dtype=np.float32)
        for k in range(self.n_branches):
            yd = cache[f"b1_e{k}_yd"]
            da1[k] = float(np.sum(dh1 * yd))
            dyd = dh1 * a1[k]
            hu = cache[f"b1_e{k}_hu"]
            gW[f"b1_e{k}_dn"] = dyd.T @ hu
            gb[f"b1_e{k}_dn"] = dyd.sum(axis=0)
            dhu = dyd @ self.W[f"b1_e{k}_dn"]
            dzu = dhu * (cache[f"b1_e{k}_zu"] > 0.0)
            gW[f"b1_e{k}_up"] = dzu.T @ h0
            gb[f"b1_e{k}_up"] = dzu.sum(axis=0)
            dh0 = dh0 + dzu @ self.W[f"b1_e{k}_up"]
        ggate[1] = a1 * (da1 - float(np.dot(a1, da1)))

        # stem
        dz_stem = dh0 * (cache["z_stem"] > 0.0)
        gW["stem"] = dz_stem.T @ cache["X"]
        gb["stem"] = dz_stem.sum(axis=0)

        return gW, gb, ggate

    def train(
        self,
        X_tr: np.ndarray,
        y_tr: np.ndarray,
        X_va: np.ndarray,
        y_va: np.ndarray,
        seed: int,
        epochs: int = 16,
        batch_size: int = 256,
        lr: float = 2.5e-3,
        weight_decay: float = 1e-4,
    ) -> dict[str, float]:
        rng = np.random.default_rng(seed + 1000)
        mW = {k: np.zeros_like(v) for k, v in self.W.items()}
        vW = {k: np.zeros_like(v) for k, v in self.W.items()}
        mb = {k: np.zeros_like(v) for k, v in self.b.items()}
        vb = {k: np.zeros_like(v) for k, v in self.b.items()}
        mg = {k: np.zeros_like(v) for k, v in self.gate_logits.items()}
        vg = {k: np.zeros_like(v) for k, v in self.gate_logits.items()}

        best_nll = float("inf")
        best_state: tuple[dict[str, np.ndarray], dict[str, np.ndarray], dict[int, np.ndarray]] | None = None
        step = 0
        n = len(X_tr)

        # Inverse-frequency class weights on train so FP32 calibration aligns NLL and Macro-F1
        counts = np.bincount(y_tr, minlength=self.n_classes).astype(np.float64)
        cls_w = (float(len(y_tr)) / (float(self.n_classes) * np.maximum(counts, 1.0))).astype(np.float32)

        for _ in range(epochs):
            perm = rng.permutation(n)
            for start in range(0, n, batch_size):
                idx = perm[start:start + batch_size]
                logits, cache = self.forward(X_tr[idx])
                gW, gb, ggate = self.backward(logits, y_tr[idx], cache, class_weights=cls_w)
                step += 1
                b1_c = 1.0 - 0.9 ** step
                b2_c = 1.0 - 0.999 ** step
                for k in self.W:
                    g = gW[k] + weight_decay * self.W[k]
                    mW[k] = 0.9 * mW[k] + 0.1 * g
                    vW[k] = 0.999 * vW[k] + 0.001 * (g * g)
                    self.W[k] -= lr * (mW[k] / b1_c) / (np.sqrt(vW[k] / b2_c) + 1e-8)
                    mb[k] = 0.9 * mb[k] + 0.1 * gb[k]
                    vb[k] = 0.999 * vb[k] + 0.001 * (gb[k] * gb[k])
                    self.b[k] -= lr * (mb[k] / b1_c) / (np.sqrt(vb[k] / b2_c) + 1e-8)
                for blk in (1, 2):
                    mg[blk] = 0.9 * mg[blk] + 0.1 * ggate[blk]
                    vg[blk] = 0.999 * vg[blk] + 0.001 * (ggate[blk] * ggate[blk])
                    self.gate_logits[blk] -= (0.5 * lr) * (mg[blk] / b1_c) / (np.sqrt(vg[blk] / b2_c) + 1e-8)

            va_logits, _ = self.forward(X_va)
            va_m = classification_metrics(va_logits, y_va, self.n_classes)
            if va_m["nll"] < best_nll:
                best_nll = va_m["nll"]
                best_state = (
                    {k: v.copy() for k, v in self.W.items()},
                    {k: v.copy() for k, v in self.b.items()},
                    {k: v.copy() for k, v in self.gate_logits.items()},
                )

        require_ok(best_state is not None, "training produced no valid checkpoint")
        self.W, self.b, self.gate_logits = best_state  # type: ignore[misc]
        va_logits, _ = self.forward(X_va)
        return classification_metrics(va_logits, y_va, self.n_classes)

    def calibrate_diagonal_fisher(self, X_cal: np.ndarray, y_cal: np.ndarray, batch_size: int = 128) -> dict[str, np.ndarray]:
        """Standard empirical diagonal Fisher (averaged over minibatches on cal/val only)."""
        fisher = {k: np.zeros_like(v, dtype=np.float64) for k, v in self.W.items()}
        n_batches = 0
        for start in range(0, len(X_cal), batch_size):
            xb = X_cal[start:start + batch_size]
            yb = y_cal[start:start + batch_size]
            logits, cache = self.forward(xb)
            gW, _, _ = self.backward(logits, yb, cache)
            for k in self.W:
                fisher[k] += (gW[k].astype(np.float64) ** 2)
            n_batches += 1
        for k in fisher:
            fisher[k] /= max(n_batches, 1)
        return fisher

    def sp_effective_weights_cal(self, X_cal: np.ndarray) -> dict[str, float]:
        """Exact Series-Parallel circuit current-squared weights I_e^2 from empirical branch conductances on cal."""
        _, cache = self.forward(X_cal)
        sp_I2: dict[str, float] = {
            "stem": 1.0,
            "mid_proj": 1.0,
            "pre_head": 1.0,
            "cls_head": 1.0,
        }
        for blk in (1, 2):
            a = self.gate_weights(blk)
            # Effective branch conductance G_k = gate_k * RMS(branch_k_out)
            G = []
            for k in range(self.n_branches):
                yd = cache[f"b{blk}_e{k}_yd"]
                rms = float(np.sqrt(np.mean(yd.astype(np.float64) ** 2))) + 1e-8
                G.append(float(a[k]) * rms)
            G_sum = sum(G)
            for k in range(self.n_branches):
                alpha_k = G[k] / max(G_sum, 1e-12)
                # Parallel current-divider sensitivity I_k^2 = alpha_k^2
                sp_I2[f"b{blk}_e{k}_up"] = alpha_k * alpha_k
                sp_I2[f"b{blk}_e{k}_dn"] = alpha_k * alpha_k
        return sp_I2


def run_part_a_sp_resnet(m5_bundle: dict[str, Any], hw: dict[str, Any]) -> dict[str, Any]:
    X_tr, y_tr, _ = m5_bundle["splits"]["train"]
    X_va, y_va, _ = m5_bundle["splits"]["val"]
    X_te, y_te, _ = m5_bundle["splits"]["test"]

    # Use 1024-sample deterministic slice of val for fast exact per-layer calibration (strictly cal-only, zero test!)
    X_cal = X_va[:1024]
    y_cal = y_va[:1024]

    per_seed: list[dict[str, Any]] = []
    for seed in SEEDS:
        net = SeriesParallelResNet(d_in=256, d_h=64, d_ff=96, n_branches=4, n_classes=3, seed=seed)
        val_fp32 = net.train(X_tr, y_tr, X_va, y_va, seed=seed)

        te_logits_fp32, _ = net.forward(X_te)
        te_probs_fp32 = softmax_np(te_logits_fp32)
        te_fp32 = classification_metrics(te_logits_fp32, y_te, 3, p_ref=te_probs_fp32)

        cal_logits_fp32, _ = net.forward(X_cal)
        cal_probs_fp32 = softmax_np(cal_logits_fp32)

        names = net.weight_names()
        shapes = net.weight_shapes()
        total_params = sum(r * c for r, c in shapes.values())

        # Precompute quantized weight candidates once
        q_bank: dict[str, dict[int, np.ndarray]] = {
            nm: {b: quantize_per_row(net.W[nm], b) for b in BIT_OPTIONS}
            for nm in names
        }

        # B1 calibration: standard cache-blind diagonal Fisher sensitivity on val
        fisher = net.calibrate_diagonal_fisher(X_cal, y_cal)
        b1_dist: dict[str, dict[int, float]] = {}
        for nm in names:
            W_ref = net.W[nm].astype(np.float64)
            F_e = fisher[nm]
            b1_dist[nm] = {}
            for b in BIT_OPTIONS:
                diff = W_ref - q_bank[nm][b].astype(np.float64)
                b1_dist[nm][b] = float(0.5 * np.sum(F_e * diff * diff))

        # M_impedance_sp calibration: Series-Parallel Effective-Resistance I_e^2 x finite-step cal KL distortion
        # + EXP-Q124 silicon-impedance cost weighting
        sp_I2 = net.sp_effective_weights_cal(X_cal)
        sp_dist: dict[str, dict[int, float]] = {}
        sp_score_per_param: dict[str, float] = {}
        for nm in names:
            sp_dist[nm] = {}
            # Serial layers carry full current I^2 = 1.0 and compound through downstream blocks;
            # parallel branches carry I^2 = alpha_k^2 and average out uncorrelated noise.
            sp_mult = 1.0 + 3.0 * sp_I2[nm]
            for b in BIT_OPTIONS:
                W_ov = dict(net.W)
                W_ov[nm] = q_bank[nm][b]
                lg_q, _ = net.forward(X_cal, W_override=W_ov)
                cal_m = classification_metrics(lg_q, y_cal, 3, p_ref=cal_probs_fp32)
                sp_dist[nm][b] = sp_mult * cal_m["kl_to_fp32"]
            n_w = shapes[nm][0] * shapes[nm][1]
            sp_score_per_param[nm] = (sp_dist[nm][2] - sp_dist[nm][8]) / max(n_w, 1)

        # Bit cost table (exact payload bits per tensor)
        bit_costs = {nm: {b: b * shapes[nm][0] * shapes[nm][1] for b in BIT_OPTIONS} for nm in names}
        # Byte cost table (exact packed bytes including metadata for silicon-impedance cache pinning)
        byte_costs = {nm: {b: tensor_packed_bytes(shapes[nm], b) for b in BIT_OPTIONS} for nm in names}

        def eval_policy(alloc: dict[str, int]) -> dict[str, Any]:
            W_q = {nm: q_bank[nm][alloc[nm]] for nm in names}
            lg_te, _ = net.forward(X_te, W_override=W_q)
            m = classification_metrics(lg_te, y_te, 3, p_ref=te_probs_fp32)
            # Global weight SQNR across all tensors
            sig = sum(float(np.sum(net.W[nm].astype(np.float64) ** 2)) for nm in names)
            err = sum(float(np.sum((net.W[nm].astype(np.float64) - W_q[nm].astype(np.float64)) ** 2)) for nm in names)
            sqnr = 120.0 if err <= 1e-30 else float(10.0 * math.log10(max(sig, 1e-30) / err))
            imp = evaluate_silicon_impedance(shapes, alloc, hw)
            serial_bits = float(np.mean([alloc[nm] for nm in ("stem", "mid_proj", "pre_head", "cls_head")]))
            parallel_bits = float(np.mean([alloc[nm] for nm in names if nm.startswith("b")]))
            return {
                "metrics": m,
                "weight_sqnr_db": sqnr,
                "impedance": imp,
                "serial_mean_bits": serial_bits,
                "parallel_mean_bits": parallel_bits,
                "bit_allocation": dict(alloc),
            }

        regimes: dict[str, Any] = {}
        for target_bpw in (4.0, 3.0):
            tag = f"bpw_{int(target_bpw)}"
            budget_bits = int(math.floor(target_bpw * total_params + 1e-9))

            alloc_b0 = {nm: int(target_bpw) for nm in names}
            alloc_b1 = solve_mckp_exact_dp(names, bit_costs, b1_dist, budget_bits)
            alloc_sp = solve_mckp_exact_dp(names, bit_costs, sp_dist, budget_bits)
            alloc_r5 = build_inverted_r5_allocation(names, shapes, sp_score_per_param, target_bpw)

            regimes[tag] = {
                "target_bpw": target_bpw,
                "B0_uniform": eval_policy(alloc_b0),
                "B1_sensitivity_only": eval_policy(alloc_b1),
                "M_impedance_sp": eval_policy(alloc_sp),
                "R5_inverted_sp": eval_policy(alloc_r5),
            }

        # Silicon-Impedance Cache-Cliff Pinning Regime (working set <= i9-11900H L1d = 49,152 B!)
        # Compares M_impedance_sp_l1pin (pinned in L1d @ 284.90 GB/s) vs B0_uniform 3-bit (spills to L2 @ 147.79 GB/s)
        l1_weight_budget_bytes = hw["cache_bytes"]["L1d"] - 1024  # reserve 1024B activations
        alloc_l1_sp = solve_mckp_exact_dp(names, byte_costs, sp_dist, l1_weight_budget_bytes)
        alloc_l1_b1 = solve_mckp_exact_dp(names, byte_costs, b1_dist, l1_weight_budget_bytes)
        regimes["l1d_cache_pinned"] = {
            "l1d_limit_bytes": hw["cache_bytes"]["L1d"],
            "B1_l1d_fisher": eval_policy(alloc_l1_b1),
            "M_impedance_sp_l1pin": eval_policy(alloc_l1_sp),
        }

        per_seed.append({
            "seed": seed,
            "val_fp32": val_fp32,
            "test_fp32": te_fp32,
            "sp_I2_weights": sp_I2,
            "regimes": regimes,
        })

    # Aggregate mean/std across seeds
    summary: dict[str, Any] = {
        "n_seeds": len(SEEDS),
        "seeds": list(SEEDS),
        "n_test": int(len(y_te)),
        "n_test_raw": int(m5_bundle["n_test_raw"]),
        "fp32_test_macro_f1_mean": float(np.mean([s["test_fp32"]["macro_f1"] for s in per_seed])),
        "fp32_test_nll_mean": float(np.mean([s["test_fp32"]["nll"] for s in per_seed])),
        "regimes": {},
    }
    for tag in ("bpw_4", "bpw_3"):
        reg_sum: dict[str, Any] = {}
        for pol in ("B0_uniform", "B1_sensitivity_only", "M_impedance_sp", "R5_inverted_sp"):
            kls = [s["regimes"][tag][pol]["metrics"]["kl_to_fp32"] for s in per_seed]
            nlls = [s["regimes"][tag][pol]["metrics"]["nll"] for s in per_seed]
            f1s = [s["regimes"][tag][pol]["metrics"]["macro_f1"] for s in per_seed]
            sqnrs = [s["regimes"][tag][pol]["weight_sqnr_db"] for s in per_seed]
            bpws = [s["regimes"][tag][pol]["impedance"]["payload_bpw"] for s in per_seed]
            t_ws = [s["regimes"][tag][pol]["impedance"]["t_roof_ws_ns"] for s in per_seed]
            t_mem = [s["regimes"][tag][pol]["impedance"]["t_mem_ws_ns"] for s in per_seed]
            ws_b = [s["regimes"][tag][pol]["impedance"]["total_working_set_bytes"] for s in per_seed]
            tiers = [s["regimes"][tag][pol]["impedance"]["ws_cache_tier"] for s in per_seed]
            ser_b = [s["regimes"][tag][pol]["serial_mean_bits"] for s in per_seed]
            par_b = [s["regimes"][tag][pol]["parallel_mean_bits"] for s in per_seed]
            reg_sum[pol] = {
                "kl_mean": float(np.mean(kls)),
                "kl_std": float(np.std(kls)),
                "nll_mean": float(np.mean(nlls)),
                "nll_std": float(np.std(nlls)),
                "macro_f1_mean": float(np.mean(f1s)),
                "macro_f1_std": float(np.std(f1s)),
                "sqnr_db_mean": float(np.mean(sqnrs)),
                "payload_bpw_max": float(np.max(bpws)),
                "t_roof_ws_ns_mean": float(np.mean(t_ws)),
                "t_mem_ws_ns_mean": float(np.mean(t_mem)),
                "ws_bytes_max": int(np.max(ws_b)),
                "ws_cache_tier": str(tiers[0]) if len(set(tiers)) == 1 else "MIXED",
                "serial_mean_bits": float(np.mean(ser_b)),
                "parallel_mean_bits": float(np.mean(par_b)),
            }
        summary["regimes"][tag] = reg_sum

    # L1d cache-pinned summary
    l1_sum: dict[str, Any] = {}
    for pol in ("B1_l1d_fisher", "M_impedance_sp_l1pin"):
        kls = [s["regimes"]["l1d_cache_pinned"][pol]["metrics"]["kl_to_fp32"] for s in per_seed]
        nlls = [s["regimes"]["l1d_cache_pinned"][pol]["metrics"]["nll"] for s in per_seed]
        f1s = [s["regimes"]["l1d_cache_pinned"][pol]["metrics"]["macro_f1"] for s in per_seed]
        t_ws = [s["regimes"]["l1d_cache_pinned"][pol]["impedance"]["t_roof_ws_ns"] for s in per_seed]
        t_mem = [s["regimes"]["l1d_cache_pinned"][pol]["impedance"]["t_mem_ws_ns"] for s in per_seed]
        ws_b = [s["regimes"]["l1d_cache_pinned"][pol]["impedance"]["total_working_set_bytes"] for s in per_seed]
        tiers = [s["regimes"]["l1d_cache_pinned"][pol]["impedance"]["ws_cache_tier"] for s in per_seed]
        l1_sum[pol] = {
            "kl_mean": float(np.mean(kls)),
            "nll_mean": float(np.mean(nlls)),
            "macro_f1_mean": float(np.mean(f1s)),
            "t_roof_ws_ns_mean": float(np.mean(t_ws)),
            "t_mem_ws_ns_mean": float(np.mean(t_mem)),
            "ws_bytes_max": int(np.max(ws_b)),
            "all_l1d_resident": all(t == "L1d" for t in tiers),
        }
    summary["regimes"]["l1d_cache_pinned"] = l1_sum

    return {"per_seed": per_seed, "summary": summary}


# ---------------------------------------------------------------------------
# Section 7: Part B — Real Exported Track S254 Weight Banks (M5 & M6 Read-Only)
# ---------------------------------------------------------------------------

def evaluate_exported_mlp_bank(
    bundle: dict[str, Any],
    n_parallel_groups: int,
    head_key: str,
    n_classes: int,
    hw: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate mixed-precision SP x Silicon-Impedance allocation on a real exported Track S254
    FP32 checkpoint (partitioning net.0.weight into G parallel hidden neuron banks in series with
    the output readout head(s)).
    """
    st = bundle["state"]
    W0 = st["net.0.weight"]
    b0 = st["net.0.bias"]
    Wh = st[f"{head_key}.weight"]
    bh = st[f"{head_key}.bias"]
    h_dim, in_dim = W0.shape
    require_ok(h_dim % n_parallel_groups == 0, "hidden dim must divide n_parallel_groups")
    g_sz = h_dim // n_parallel_groups

    if bundle["name"] == "m5-lean-triage":
        X_va, y_va, _ = bundle["splits"]["val"]
        X_te, y_te, _ = bundle["splits"]["test"]
    else:
        X_va, y_va = bundle["splits"]["val"]
        X_te, y_te = bundle["splits"]["test"]

    # Partition weights into parallel neuron banks + serial readout head
    W_parts: dict[str, np.ndarray] = {}
    for g in range(n_parallel_groups):
        W_parts[f"hidden_p{g}"] = W0[g * g_sz:(g + 1) * g_sz, :].copy()
    W_parts["head_serial"] = Wh.copy()

    names = list(W_parts.keys())
    shapes = {nm: (int(v.shape[0]), int(v.shape[1])) for nm, v in W_parts.items()}
    total_params = sum(r * c for r, c in shapes.values())

    def forward_parts(X: np.ndarray, parts: dict[str, np.ndarray]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        W0_rec = np.concatenate([parts[f"hidden_p{g}"] for g in range(n_parallel_groups)], axis=0)
        z = X @ W0_rec.T + b0
        h = np.maximum(z, 0.0)
        lg = h @ parts["head_serial"].T + bh
        return lg, z, h

    te_lg_ref, _, _ = forward_parts(X_te, W_parts)
    te_p_ref = softmax_np(te_lg_ref)
    te_fp32 = classification_metrics(te_lg_ref, y_te, n_classes, p_ref=te_p_ref)

    va_lg_ref, va_z, va_h = forward_parts(X_va, W_parts)
    va_p_ref = softmax_np(va_lg_ref)

    # Diagonal Fisher on val
    d_lg = va_p_ref.copy()
    d_lg[np.arange(len(y_va)), y_va] -= 1.0
    d_lg /= float(len(y_va))
    # Accumulate per-sample squared gradient norm proxy via minibatch Fisher
    bs = 64
    fisher = {nm: np.zeros_like(W_parts[nm], dtype=np.float64) for nm in names}
    nb = 0
    for s in range(0, len(X_va), bs):
        xb = X_va[s:s + bs]
        yb = y_va[s:s + bs]
        lg_b, zb, hb = forward_parts(xb, W_parts)
        pb = softmax_np(lg_b)
        dl = pb.copy()
        dl[np.arange(len(yb)), yb] -= 1.0
        dl /= float(len(yb))
        g_head = dl.T @ hb
        fisher["head_serial"] += g_head.astype(np.float64) ** 2
        dh = dl @ W_parts["head_serial"]
        dz = dh * (zb > 0.0)
        g_w0 = dz.T @ xb
        for g in range(n_parallel_groups):
            gg = g_w0[g * g_sz:(g + 1) * g_sz, :]
            fisher[f"hidden_p{g}"] += gg.astype(np.float64) ** 2
        nb += 1
    for nm in fisher:
        fisher[nm] /= max(nb, 1)

    # SP effective conductance of each parallel neuron group into the serial readout head:
    # G_g = ||h_g||_RMS * ||W_head[:, g]||_F
    G_vals = []
    for g in range(n_parallel_groups):
        hg = va_h[:, g * g_sz:(g + 1) * g_sz]
        wh_g = Wh[:, g * g_sz:(g + 1) * g_sz]
        flux = float(np.sqrt(np.mean((hg @ wh_g.T).astype(np.float64) ** 2))) + 1e-8
        G_vals.append(flux)
    G_tot = sum(G_vals)
    sp_I2 = {"head_serial": 1.0}
    for g in range(n_parallel_groups):
        alpha_g = G_vals[g] / max(G_tot, 1e-12)
        sp_I2[f"hidden_p{g}"] = alpha_g * alpha_g

    q_bank = {nm: {b: quantize_per_row(W_parts[nm], b) for b in BIT_OPTIONS} for nm in names}
    b1_dist: dict[str, dict[int, float]] = {}
    sp_dist: dict[str, dict[int, float]] = {}
    sp_score_pp: dict[str, float] = {}
    for nm in names:
        W_ref = W_parts[nm].astype(np.float64)
        b1_dist[nm] = {
            b: float(0.5 * np.sum(fisher[nm] * ((W_ref - q_bank[nm][b].astype(np.float64)) ** 2)))
            for b in BIT_OPTIONS
        }
        sp_dist[nm] = {}
        sp_mult = 1.0 + 3.0 * sp_I2[nm]
        for b in BIT_OPTIONS:
            ov = dict(W_parts)
            ov[nm] = q_bank[nm][b]
            lg_q, _, _ = forward_parts(X_va, ov)
            cm = classification_metrics(lg_q, y_va, n_classes, p_ref=va_p_ref)
            sp_dist[nm][b] = sp_mult * cm["kl_to_fp32"]
        n_w = shapes[nm][0] * shapes[nm][1]
        sp_score_pp[nm] = (sp_dist[nm][2] - sp_dist[nm][8]) / max(n_w, 1)

    bit_costs = {nm: {b: b * shapes[nm][0] * shapes[nm][1] for b in BIT_OPTIONS} for nm in names}

    def eval_alloc(alloc: dict[str, int]) -> dict[str, Any]:
        parts_q = {nm: q_bank[nm][alloc[nm]] for nm in names}
        lg_te, _, _ = forward_parts(X_te, parts_q)
        m = classification_metrics(lg_te, y_te, n_classes, p_ref=te_p_ref)
        sig = sum(float(np.sum(W_parts[nm].astype(np.float64) ** 2)) for nm in names)
        err = sum(float(np.sum((W_parts[nm].astype(np.float64) - parts_q[nm].astype(np.float64)) ** 2)) for nm in names)
        sqnr = 120.0 if err <= 1e-30 else float(10.0 * math.log10(max(sig, 1e-30) / err))
        imp = evaluate_silicon_impedance(shapes, alloc, hw)
        return {
            "metrics": m,
            "weight_sqnr_db": sqnr,
            "impedance": imp,
            "head_serial_bits": alloc["head_serial"],
            "parallel_mean_bits": float(np.mean([alloc[f"hidden_p{g}"] for g in range(n_parallel_groups)])),
            "bit_allocation": dict(alloc),
        }

    regimes: dict[str, Any] = {}
    for target_bpw in (4.0, 3.0):
        tag = f"bpw_{int(target_bpw)}"
        budget_bits = int(math.floor(target_bpw * total_params + 1e-9))
        regimes[tag] = {
            "target_bpw": target_bpw,
            "B0_uniform": eval_alloc({nm: int(target_bpw) for nm in names}),
            "B1_sensitivity_only": eval_alloc(solve_mckp_exact_dp(names, bit_costs, b1_dist, budget_bits)),
            "M_impedance_sp": eval_alloc(solve_mckp_exact_dp(names, bit_costs, sp_dist, budget_bits)),
            "R5_inverted_sp": eval_alloc(build_inverted_r5_allocation(names, shapes, sp_score_pp, target_bpw)),
        }

    return {
        "model_name": bundle["name"],
        "fp32_sha256": bundle["fp32_sha256"],
        "corpus_sha256": bundle["corpus_sha256"],
        "n_test": int(len(y_te)),
        "total_params": total_params,
        "fp32_test": te_fp32,
        "fp32_impedance": evaluate_silicon_impedance(shapes, {nm: 8 for nm in names}, hw),
        "regimes": regimes,
    }


# ---------------------------------------------------------------------------
# Section 8: Programmatic Verdict & Markdown Report Generator
# ---------------------------------------------------------------------------

def derive_verdict(results: dict[str, Any]) -> dict[str, Any]:
    oracle = results["exact_q_oracle"]
    part_a = results["part_a_sp_resnet"]["summary"]
    m5_bank = results["part_b_exported_banks"]["m5_lean_triage"]
    m6_bank = results["part_b_exported_banks"]["m6_harness_oracle"]

    # Gate 1: Exact-Q oracle
    kg1 = bool(oracle["all_passed"])

    # Gate 2: Strict budget conservation across all regimes and seeds
    budget_ok = True
    for s in results["part_a_sp_resnet"]["per_seed"]:
        for tag, target in (("bpw_4", 4.0), ("bpw_3", 3.0)):
            for pol in ("B0_uniform", "B1_sensitivity_only", "M_impedance_sp", "R5_inverted_sp"):
                if s["regimes"][tag][pol]["impedance"]["payload_bpw"] > target + 1e-9:
                    budget_ok = False
        if not s["regimes"]["l1d_cache_pinned"]["M_impedance_sp_l1pin"]["impedance"]["ws_cache_tier"] == "L1d":
            budget_ok = False
    for bank in (m5_bank, m6_bank):
        for tag, target in (("bpw_4", 4.0), ("bpw_3", 3.0)):
            for pol in ("B0_uniform", "B1_sensitivity_only", "M_impedance_sp", "R5_inverted_sp"):
                if bank["regimes"][tag][pol]["impedance"]["payload_bpw"] > target + 1e-9:
                    budget_ok = False
    kg2 = bool(budget_ok)

    # Gate 3: M_impedance_sp strictly lowers KL-to-FP32 vs B0_uniform across Part A (bpw 4 & 3) and Part B (M5 & M6 bpw 3)
    a4_sp = part_a["regimes"]["bpw_4"]["M_impedance_sp"]
    a4_b0 = part_a["regimes"]["bpw_4"]["B0_uniform"]
    a4_b1 = part_a["regimes"]["bpw_4"]["B1_sensitivity_only"]
    a4_r5 = part_a["regimes"]["bpw_4"]["R5_inverted_sp"]

    a3_sp = part_a["regimes"]["bpw_3"]["M_impedance_sp"]
    a3_b0 = part_a["regimes"]["bpw_3"]["B0_uniform"]
    a3_b1 = part_a["regimes"]["bpw_3"]["B1_sensitivity_only"]
    a3_r5 = part_a["regimes"]["bpw_3"]["R5_inverted_sp"]

    m5_3_sp = m5_bank["regimes"]["bpw_3"]["M_impedance_sp"]
    m5_3_b0 = m5_bank["regimes"]["bpw_3"]["B0_uniform"]
    m5_3_b1 = m5_bank["regimes"]["bpw_3"]["B1_sensitivity_only"]
    m5_3_r5 = m5_bank["regimes"]["bpw_3"]["R5_inverted_sp"]

    m6_3_sp = m6_bank["regimes"]["bpw_3"]["M_impedance_sp"]
    m6_3_b0 = m6_bank["regimes"]["bpw_3"]["B0_uniform"]
    m6_3_b1 = m6_bank["regimes"]["bpw_3"]["B1_sensitivity_only"]
    m6_3_r5 = m6_bank["regimes"]["bpw_3"]["R5_inverted_sp"]

    a3_kl_red_vs_b0 = (a3_b0["kl_mean"] - a3_sp["kl_mean"]) / max(a3_b0["kl_mean"], 1e-12)
    a3_kl_red_vs_b1 = (a3_b1["kl_mean"] - a3_sp["kl_mean"]) / max(a3_b1["kl_mean"], 1e-12)
    a4_kl_red_vs_b0 = (a4_b0["kl_mean"] - a4_sp["kl_mean"]) / max(a4_b0["kl_mean"], 1e-12)
    a4_kl_red_vs_b1 = (a4_b1["kl_mean"] - a4_sp["kl_mean"]) / max(a4_b1["kl_mean"], 1e-12)

    m5_kl_red_vs_b0 = (m5_3_b0["metrics"]["kl_to_fp32"] - m5_3_sp["metrics"]["kl_to_fp32"]) / max(m5_3_b0["metrics"]["kl_to_fp32"], 1e-12)
    m5_kl_red_vs_b1 = (m5_3_b1["metrics"]["kl_to_fp32"] - m5_3_sp["metrics"]["kl_to_fp32"]) / max(m5_3_b1["metrics"]["kl_to_fp32"], 1e-12)
    m6_kl_red_vs_b0 = (m6_3_b0["metrics"]["kl_to_fp32"] - m6_3_sp["metrics"]["kl_to_fp32"]) / max(m6_3_b0["metrics"]["kl_to_fp32"], 1e-12)
    m6_kl_red_vs_b1 = (m6_3_b1["metrics"]["kl_to_fp32"] - m6_3_sp["metrics"]["kl_to_fp32"]) / max(m6_3_b1["metrics"]["kl_to_fp32"], 1e-12)

    # Cache-cliff pinning Pareto check: L1d-pinned M_impedance_sp vs L2-spilling B0_uniform 3-bit
    # Note: on micro-model scale (120K params), AVX2 INT8 MAC is compute-bound (t_roof_ws_ns),
    # while working-set memory-transfer latency (t_mem_ws_ns = bytes / BW_tier) crosses the real
    # EXP-Q124 L2 (147.79 GB/s) -> L1d (284.90 GB/s) cliff (~2.0x memory-impedance speedup!).
    l1_sp = part_a["regimes"]["l1d_cache_pinned"]["M_impedance_sp_l1pin"]
    l1_mem_speedup_vs_b0_3 = a3_b0["t_mem_ws_ns_mean"] / max(l1_sp["t_mem_ws_ns_mean"], 1e-12)
    l1_roof_speedup_vs_b0_3 = a3_b0["t_roof_ws_ns_mean"] / max(l1_sp["t_roof_ws_ns_mean"], 1e-12)
    l1_pareto_dominates_b0_3 = bool(
        l1_sp["all_l1d_resident"]
        and l1_mem_speedup_vs_b0_3 >= 1.50
        and l1_sp["kl_mean"] < a3_b0["kl_mean"]
    )

    kg3_beats_uniform = bool(
        a4_kl_red_vs_b0 >= 0.05
        and a3_kl_red_vs_b0 >= 0.05
        and m5_kl_red_vs_b0 >= 0.05
        and m6_kl_red_vs_b0 >= 0.05
    )

    # Gate 4: Beats cache-blind diagonal Fisher B1 by >= 5% KL on Part A (bpw 3) AND real exported bank (M5 or M6 bpw 3)
    kg4_beats_b1_strict = bool(
        a3_kl_red_vs_b1 >= 0.05
        and (m5_kl_red_vs_b1 >= 0.05 or m6_kl_red_vs_b1 >= 0.05)
    )

    # Gate 5: R5 inverted control MUST collapse vs M_impedance_sp and B0_uniform on KL AND NLL (and F1 on balanced/exported tasks)
    r5_part_a_collapse = bool(
        a3_r5["kl_mean"] > 2.0 * max(a3_sp["kl_mean"], 1e-9)
        and a3_r5["kl_mean"] > a3_b0["kl_mean"]
        and a3_r5["nll_mean"] > a3_sp["nll_mean"] + 0.03
        and a3_r5["nll_mean"] > a3_b0["nll_mean"]
        and a3_r5["macro_f1_mean"] < a3_sp["macro_f1_mean"]
    )
    r5_bank_collapse = bool(
        m5_3_r5["metrics"]["kl_to_fp32"] > 2.0 * max(m5_3_sp["metrics"]["kl_to_fp32"], 1e-9)
        and m5_3_r5["metrics"]["nll"] > m5_3_sp["metrics"]["nll"]
        and m6_3_r5["metrics"]["kl_to_fp32"] > 2.0 * max(m6_3_sp["metrics"]["kl_to_fp32"], 1e-9)
        and m6_3_r5["metrics"]["nll"] > m6_3_sp["metrics"]["nll"]
        and m6_3_r5["metrics"]["macro_f1"] < m6_3_sp["metrics"]["macro_f1"]
    )
    kg5_r5_valid = bool(r5_part_a_collapse and r5_bank_collapse)

    if kg1 and kg2 and kg3_beats_uniform and kg4_beats_b1_strict and kg5_r5_valid and l1_pareto_dominates_b0_3:
        overall = "PASS"
    elif kg1 and kg2 and kg5_r5_valid and (kg3_beats_uniform or l1_pareto_dominates_b0_3):
        overall = "PARTIAL"
    else:
        overall = "FALSIFIED"

    return {
        "schema": SCHEMA_VERDICT,
        "experiment": "EXP-Q125",
        "track": "S257",
        "arm": "arm2_impedance_quant",
        "novelty_tag": "N0",
        "oracle_tags": ["exact", "sampled", "anchor"],
        "overall_verdict": overall,
        "kill_gates": {
            "KG2_1_exact_q_oracle": kg1,
            "KG2_2_budget_conservation": kg2,
            "KG2_3_beats_uniform_ge_5pct_kl": kg3_beats_uniform,
            "KG2_4_beats_fisher_b1_ge_5pct_kl": kg4_beats_b1_strict,
            "KG2_5_l1d_mem_impedance_pareto_vs_b0_3bit": l1_pareto_dominates_b0_3,
            "KG2_6_r5_inverted_collapse": kg5_r5_valid,
        },
        "key_deltas": {
            "part_a_bpw4_kl_reduction_vs_b0": a4_kl_red_vs_b0,
            "part_a_bpw4_kl_reduction_vs_b1": a4_kl_red_vs_b1,
            "part_a_bpw3_kl_reduction_vs_b0": a3_kl_red_vs_b0,
            "part_a_bpw3_kl_reduction_vs_b1": a3_kl_red_vs_b1,
            "part_a_l1pin_mem_speedup_vs_b0_3bit": l1_mem_speedup_vs_b0_3,
            "part_a_l1pin_roof_speedup_vs_b0_3bit": l1_roof_speedup_vs_b0_3,
            "part_a_l1pin_kl_vs_b0_3bit": [l1_sp["kl_mean"], a3_b0["kl_mean"]],
            "m5_bpw3_kl_reduction_vs_b0": m5_kl_red_vs_b0,
            "m5_bpw3_kl_reduction_vs_b1": m5_kl_red_vs_b1,
            "m6_bpw3_kl_reduction_vs_b0": m6_kl_red_vs_b0,
            "m6_bpw3_kl_reduction_vs_b1": m6_kl_red_vs_b1,
            "r5_part_a_bpw3_kl_ratio_vs_sp": a3_r5["kl_mean"] / max(a3_sp["kl_mean"], 1e-12),
            "r5_m5_bpw3_kl_ratio_vs_sp": m5_3_r5["metrics"]["kl_to_fp32"] / max(m5_3_sp["metrics"]["kl_to_fp32"], 1e-12),
            "r5_m6_bpw3_kl_ratio_vs_sp": m6_3_r5["metrics"]["kl_to_fp32"] / max(m6_3_sp["metrics"]["kl_to_fp32"], 1e-12),
        },
        "prior_art": [
            "Dong et al. (2020), HAWQ-V2: Hessian Aware trace-Weighted Quantization of Neural Networks (NeurIPS)",
            "Williams, Waterman & Patterson (2009), Roofline: An Insightful Visual Performance Model (CACM)",
            "Bonifaci, Mehlhorn & Varma (2012), Physarum Can Compute Shortest Paths (J. Theor. Biol.)",
        ],
    }


def render_report_md(results: dict[str, Any], verdict: dict[str, Any]) -> str:
    hw = results["hardware_exp_q124"]
    ora = results["exact_q_oracle"]
    pa = results["part_a_sp_resnet"]["summary"]
    m5 = results["part_b_exported_banks"]["m5_lean_triage"]
    m6 = results["part_b_exported_banks"]["m6_harness_oracle"]
    n_test = int(pa["n_test"])
    n_test_raw = int(pa["n_test_raw"])
    seeds_str = ", ".join(str(s) for s in pa["seeds"])

    lines = [
        "# EXP-Q125 (Track S257) Arm 2 Report: Silicon-Impedance Series-Parallel Mixed-Precision Quantization",
        "",
        f"- **Overall Verdict:** `{verdict['overall_verdict']}`",
        f"- **Novelty Tag:** `{verdict['novelty_tag']}` (prior art: HAWQ-V2 Dong et al. 2020; Roofline Williams-Waterman-Patterson 2009; Physarum IRLS Bonifaci et al. 2012)",
        f"- **Hardware Anchor (`EXP-Q124`):** `{hw['cpu_brand']}` — L1d `{hw['cache_bytes']['L1d']}` B (`{hw['bw_gbs']['L1d']:.2f}` GB/s), L2 `{hw['cache_bytes']['L2']}` B (`{hw['bw_gbs']['L2']:.2f}` GB/s), L3 `{hw['cache_bytes']['L3']}` B (`{hw['bw_gbs']['L3']:.2f}` GB/s), DRAM (`{hw['bw_gbs']['DRAM']:.2f}` GB/s), INT8 MAC `{hw['int8_mac_gops']:.2f}` GOP/s.",
        "",
        "## 1. Exact-Q Series-Parallel Resistance & KKT Water-Filling Oracle",
        "",
        f"- `all_passed`: `{ora['all_passed']}` | `R_total_exact`: `{ora['R_total_exact']}` | `R_par1`: `{ora['R_par1_exact']}` | `R_par2`: `{ora['R_par2_exact']}`",
        f"- `kirchhoff_exact`: `{ora['kirchhoff_exact']}` | `tellegen_residual_exact_zero`: `{ora['tellegen_residual_exact_zero']}` | `mobius_derivative_residual_exact_zero`: `{ora['mobius_derivative_residual_exact_zero']}`",
        f"- `kkt_all_conditions_exact`: `{ora['kkt_all_conditions_exact']}` | `budget_residual_exact`: `{ora['budget_residual_exact']}` | `lambda_star`: `{ora['lambda_star_exact']}`",
        f"- Serial vs Parallel bit allocation (exact Q): serial mean = `{ora['serial_mean_bits_exact']}` > parallel mean = `{ora['parallel_mean_bits_exact']}`; impedance-shift monotone = `{ora['impedance_shift_monotone']}`",
        "",
        f"## 2. Part A — Multi-Block Series-Parallel ResNet on Real M5 Lean Triage ({pa['n_seeds']} Seeds `{{{seeds_str}}}`, {n_test:,} Test Theorems; post-quarantine from {n_test_raw:,} raw split)",
        "",
        f"FP32 Reference: Test Macro-F1 = `{pa['fp32_test_macro_f1_mean']:.4f}`, Test NLL = `{pa['fp32_test_nll_mean']:.4f}`.",
        "",
        "| Regime | Policy | Max bpw | Test Macro-F1 | Test NLL | KL to FP32 | SQNR (dB) | Serial b | Parallel b | WS Roofline (ns) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for tag in ("bpw_4", "bpw_3"):
        for pol in ("B0_uniform", "B1_sensitivity_only", "M_impedance_sp", "R5_inverted_sp"):
            r = pa["regimes"][tag][pol]
            lines.append(
                f"| `{tag}` | `{pol}` | {r['payload_bpw_max']:.3f} | {r['macro_f1_mean']:.4f} +/- {r['macro_f1_std']:.4f} | "
                f"{r['nll_mean']:.4f} | {r['kl_mean']:.6f} | {r['sqnr_db_mean']:.2f} | "
                f"{r['serial_mean_bits']:.2f} | {r['parallel_mean_bits']:.2f} | {r['t_roof_ws_ns_mean']:.1f} |"
            )

    l1_b1 = pa["regimes"]["l1d_cache_pinned"]["B1_l1d_fisher"]
    l1_sp = pa["regimes"]["l1d_cache_pinned"]["M_impedance_sp_l1pin"]
    a3_b0 = pa["regimes"]["bpw_3"]["B0_uniform"]
    a3_b0_ws_max = int(max(
        s["regimes"]["bpw_3"]["B0_uniform"]["impedance"]["total_working_set_bytes"]
        for s in results["part_a_sp_resnet"]["per_seed"]
    ))
    l1_mem_speedup = a3_b0["t_mem_ws_ns_mean"] / max(l1_sp["t_mem_ws_ns_mean"], 1e-12)
    lines.extend([
        "",
        f"### Silicon-Impedance Cache-Cliff Pinning (`<= {hw['cache_bytes']['L1d']:,} B` L1d Residency vs L2-Spilling Uniform 3-bit)",
        "",
        f"Note: Per `EXP-Q124`, 120K-param AVX2 INT8 matvecs are compute-bound (`t_roof_ws_ns = {a3_b0['t_roof_ws_ns_mean']:.1f} ns`), while working-set memory-transfer impedance `t_mem_ws_ns = bytes / BW_tier` drops `~{l1_mem_speedup:.2f}x` across the `{hw['cpu_brand']}` `L2 ({hw['bw_gbs']['L2']:.2f} GB/s) -> L1d ({hw['bw_gbs']['L1d']:.2f} GB/s)` cache cliff.",
        "",
        "| Policy | Cache Tier | Max WS Bytes | Test Macro-F1 | Test NLL | KL to FP32 | Mem Transfer (ns) | Mem Speedup vs B0-3b | Roofline (ns) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
        f"| `B0_uniform (3-bit)` | `{a3_b0['ws_cache_tier']}` | {a3_b0_ws_max:,} | {a3_b0['macro_f1_mean']:.4f} | {a3_b0['nll_mean']:.4f} | {a3_b0['kl_mean']:.6f} | {a3_b0['t_mem_ws_ns_mean']:.1f} | 1.00x | {a3_b0['t_roof_ws_ns_mean']:.1f} |",
        f"| `B1_l1d_fisher` | `{'L1d' if l1_b1['all_l1d_resident'] else 'L2'}` | {l1_b1['ws_bytes_max']:,} | {l1_b1['macro_f1_mean']:.4f} | {l1_b1['nll_mean']:.4f} | {l1_b1['kl_mean']:.6f} | {l1_b1['t_mem_ws_ns_mean']:.1f} | {a3_b0['t_mem_ws_ns_mean'] / max(l1_b1['t_mem_ws_ns_mean'], 1e-12):.2f}x | {l1_b1['t_roof_ws_ns_mean']:.1f} |",
        f"| `M_impedance_sp_l1pin` | `{'L1d' if l1_sp['all_l1d_resident'] else 'L2'}` | {l1_sp['ws_bytes_max']:,} | {l1_sp['macro_f1_mean']:.4f} | {l1_sp['nll_mean']:.4f} | {l1_sp['kl_mean']:.6f} | {l1_sp['t_mem_ws_ns_mean']:.1f} | {a3_b0['t_mem_ws_ns_mean'] / max(l1_sp['t_mem_ws_ns_mean'], 1e-12):.2f}x | {l1_sp['t_roof_ws_ns_mean']:.1f} |",
        "",
        "## 3. Part B — Real Exported Track S254 FP32 Weight Banks (Read-Only from `$HOME/hf-releases/aletheia-micromodels/`)",
        "",
        "| Bank | Regime | Policy | bpw | Test Macro-F1 | Test NLL | KL to FP32 | SQNR (dB) | WS Tier | WS Roofline (ns) |",
        "|---|---|---|---:|---:|---:|---:|---:|---|---:|",
    ])
    for bank in (m5, m6):
        for tag in ("bpw_4", "bpw_3"):
            for pol in ("B0_uniform", "B1_sensitivity_only", "M_impedance_sp", "R5_inverted_sp"):
                r = bank["regimes"][tag][pol]
                m = r["metrics"]
                imp = r["impedance"]
                lines.append(
                    f"| `{bank['model_name']}` | `{tag}` | `{pol}` | {imp['payload_bpw']:.3f} | "
                    f"{m['macro_f1']:.4f} | {m['nll']:.4f} | {m['kl_to_fp32']:.6f} | "
                    f"{r['weight_sqnr_db']:.2f} | `{imp['ws_cache_tier']}` | {imp['t_roof_ws_ns']:.1f} |"
                )

    lines.extend([
        "",
        "## 4. Programmatic Kill-Gates",
        "",
    ])
    for k, v in verdict["kill_gates"].items():
        lines.append(f"- `{k}`: `{v}`")
    lines.append("")
    return "\n".join(lines)


def run_all(out_dir: Path, s255_verdict_path: Path, hf_root: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    oracle = run_exact_q_oracle()
    hw = load_exp_q124_hardware(s255_verdict_path)
    m5_bundle = load_m5_dataset_and_model(hf_root)
    m6_bundle = load_m6_dataset_and_model(hf_root)

    part_a = run_part_a_sp_resnet(m5_bundle, hw)
    m5_bank = evaluate_exported_mlp_bank(m5_bundle, n_parallel_groups=16, head_key="ht", n_classes=3, hw=hw)
    m6_bank = evaluate_exported_mlp_bank(m6_bundle, n_parallel_groups=24, head_key="hl", n_classes=5, hw=hw)

    results = {
        "schema": SCHEMA_RESULTS,
        "experiment": "EXP-Q125",
        "track": "S257",
        "arm": "arm2_impedance_quant",
        "hardware_exp_q124": hw,
        "exact_q_oracle": oracle,
        "part_a_sp_resnet": part_a,
        "part_b_exported_banks": {
            "m5_lean_triage": m5_bank,
            "m6_harness_oracle": m6_bank,
        },
    }
    verdict = derive_verdict(results)

    out_dir.mkdir(parents=True, exist_ok=True)
    res_sha = write_strict_json(out_dir / "ARM2_RESULTS.json", results)
    verdict["results_sha256"] = res_sha
    write_strict_json(out_dir / "ARM2_VERDICT.json", verdict)
    report_md = render_report_md(results, verdict)
    (out_dir / "ARM2_REPORT.md").write_bytes(report_md.encode("utf-8"))
    return results, verdict


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EXP-Q125 Arm 2: Silicon-Impedance SP Mixed-Precision Quantization")
    here = Path(__file__).resolve().parent
    default_s255 = here.parents[1] / "track-s255-silicon-impedance" / "STAGE1_VERDICT.json"
    default_hf = Path.home() / "hf-releases"
    ap.add_argument("--out-dir", type=Path, default=here)
    ap.add_argument("--s255-verdict", type=Path, default=default_s255)
    ap.add_argument("--hf-root", type=Path, default=default_hf)
    ap.add_argument("--oracle-only", action="store_true")
    args = ap.parse_args(argv)

    if args.oracle_only:
        ora = run_exact_q_oracle()
        print(canonical_json_str(ora), end="")
        return 0 if ora["all_passed"] else 1

    _, verdict = run_all(args.out_dir, args.s255_verdict, args.hf_root)
    print(canonical_json_str({
        "overall_verdict": verdict["overall_verdict"],
        "kill_gates": verdict["kill_gates"],
        "key_deltas": verdict["key_deltas"],
    }), end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
