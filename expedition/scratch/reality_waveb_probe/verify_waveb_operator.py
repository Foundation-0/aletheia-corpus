#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage-1 Exact-Q Falsification & Verification Probe for Wave B Reality Spelunking (R3).

Evaluates Wave-B coordinate-free operators across all six domains (R8..R13 + Bayt al-Hikma
SOP-16) using 100% pure Python stdlib exact rational (Fraction/int) arithmetic with zero
planted oracles, zero crippled baselines, zero float/complex literals or calls, zero
ast.Div (/), zero ast.Pow (**), zero getattr/isinstance, and zero bare asserts:

  T1 (R13): 15-Seed Multi-Topology Physarum Mirror-LP (mu=1: Bonifaci-Mehlhorn-Varma 2012,
            Straszak-Vishnoi 2016; N0) across 3 distinct graph families (7/8/9 vertices,
            1x1 & 2x2 transshipment) with 45/80/120-step horizon trace vs Harmonic L2,
            Greedy Myopic, BOTH Raw BMV mu=2 (dD/dt = Q^2 - D) & Normalized Replicator mu=2,
            and Derangement Shuffled Nulls, certified by Bellman-Ford Strong LP Duality.
  T2 (R13): 15-Seed Murray Cubic Vascular Law (|Q_e| ~ r_e^3; N0) — Independent-Volume
            Ramanujan/Plato Trifurcations, Exact Young/AM-GM Tightness, Euler n=3 Binary
            Cube Obstruction, and 15-Seed Volume-Matched Hierarchical Vascular Trees.
  T3 (R13): 15-Seed Katifori Loop-vs-Tree Phase Bifurcation (N0) — Stationary Single-Sink
            Tree Optimality vs Exact Murray-Optimal Multi-Sink Spanning Tree & 10-Step Murray
            Anastomotic Loop Update (verified both undamaged and under single-edge cuts).
  T4 (R12): 15-Seed Discrete Exterior Calculus (d_1 d_0 == 0, Burgers 2-Cocycle Gauge
            Invariance) & Exact Simple-Cycle Holonomy-Density Bifurcation rho*(beta) = 1
            (N0 Tellegen + conformal-cycle + Cauchy-Schwarz & log-conductance cycle growth)
            across planar 3x3, non-planar K_{3,3}, and 2-disjoint-cycle complexes (emitting
            exact 9 -> 7 -> >20 transient total-mass drop before asymptotic cycle growth).
  T5 (Bayt): 15-Seed Multi-Graph Al-Kashi Fixed-Radix Conductance State Quantization (N0) —
            Capping Unrounded (|V|-1)^T Denominator Bit-Width Explosion to <= 32 Conductance
            Bits and <= 112 Cramer Flow Bits with <= 1/500 Dual-Certified LP Cost Excess,
            contrasted against coarse 10^1 radix loss and 1/50 potential-rounding node leak.
  T6 (R8):  15-Seed Voltage-Gated Hill-6 Coboundary Laplacian Morphogenesis (N0/N2) —
            Independently Solved Analytical ODE Equilibrium, [-1/2, +1/2] Interior Basin
            Recovery vs Matched-Reaction Ungated & Linear Diffusion Controls, plus Explicit
            Ectopic -1 Inversion (~1.9155) and Compartment-Border Pinch-Off Sharpness Walls.
  T7 (R9):  15-Seed Exact 6x6 Unitary Cayley Wave Scattering (S^T S == I_6) vs Real Damped
            Cayley Resolvent Decay + Explicit Open 9-Site & 8-Site SSH Compatibility/Chiral
            Matrices via Exact RREF Gaussian Elimination (dim ker R_odd == 1, dim ker R^T == 0,
            dim ker R_triv == 0, strict monotone edge localization for k2 > k1 vs 0/15 swapped).
  T8 (R10): 15-Seed Germinal-Center Cyclic DZ(k in {1,2}) + Consumable-FDC LZ Selection (N0/N2)
            on an Antagonistic 3-Epitope + 2-Locus Stem-Valley Landscape at Strictly Matched
            N=6 Population, Paired RNG Streams, 36 Full Generations (0 Early Aborts), and
            648-Eval Budget: Decentralized Consumable FDC LZ (O(1) local antigen depletion,
            0 global oracle) vs Centralized Non-Consumable Global-Oracle Coverage-Max Ceiling,
            DZ(k=1)+FDC_LZ Stem-Valley Ablation, Decentralized Non-Consumable Local Sum/Max,
            Population-Matched (6+12)-ES Local, and Full 36-Generation Unpartitioned Cocktail GC.
  T9 (R11): 15-Seed Signed Constantin-E-Titi / Duchon-Robert Reynolds Commutator Flux (N0) —
            Strictly Positive Forward Energy Cascade (Pi_w > 0) on Burgers Entropy Shocks and
            5-Exponent Holder Scaling Audit {1/6, 1/4, 1/3, 1/2, 1} Bracketing Onsager alpha=1/3.
  R5:       22 domain-valid fail-closed negative controls + strict self-AST & host-path scan.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import random
import stat
import sys
from typing import Any, Callable, Mapping, Sequence


SCHEMA_VERDICT = "aletheia.reality_waveb_stage1_verdict.v2"
SCRIPT_PATH = Path(__file__).resolve()
PROBE_DIR = SCRIPT_PATH.parent
EXPEDITION_ROOT = PROBE_DIR.parent.parent
PREREG_PATH = PROBE_DIR.joinpath("PREREG.json")
VERDICT_PATH = PROBE_DIR.joinpath("STAGE1_VERDICT.json")
RECEIPT_PATH = PROBE_DIR.joinpath("STAGE1_RECEIPT.md")
TEST_PATH = PROBE_DIR.joinpath("test_waveb_operator.py")

FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)

QUARANTINED_REPOS: frozenset[str] = frozenset((
    "kch3782/torcwa",
    "matsengrp/gcdyn",
    "psathyrella/partis",
    "statbiophys/OLGA",
    "spectralDNS/spectralDNS",
    "libAtoms/matscipy",
))

FORBIDDEN_AST_CALL_NAMES: frozenset[str] = frozenset((
    "float",
    "complex",
    "round",
    "divmod",
    "pow",
    "eval",
    "exec",
    "compile",
    "__import__",
    "getattr",
    "isinstance",
))

ALLOWED_STDLIB_IMPORTS: frozenset[str] = frozenset((
    "__future__",
    "argparse",
    "ast",
    "fractions",
    "hashlib",
    "json",
    "math",
    "os",
    "pathlib",
    "random",
    "stat",
    "sys",
    "typing",
    "unittest",
    "verify_waveb_operator",
))

ALLOWED_MATH_ATTRS: frozenset[str] = frozenset(("isqrt", "gcd"))

ALLOWED_OS_ATTRS: frozenset[str] = frozenset((
    "open",
    "close",
    "fstat",
    "read",
    "write",
    "fsync",
    "unlink",
    "replace",
    "getpid",
    "O_RDONLY",
    "O_WRONLY",
    "O_CREAT",
    "O_EXCL",
    "O_NOFOLLOW",
    "O_NONBLOCK",
    "O_DIRECTORY",
    "O_CLOEXEC",
))

ALLOWED_SYS_ATTRS: frozenset[str] = frozenset(("stdout", "path", "argv", "exit"))

PREREG_CHAIN_ARCHIVES: tuple[tuple[int, str, str], ...] = (
    (0, "prior_prereg_r1_sha256", "PREREG_R1_INITIAL.json"),
    (1, "prior_prereg_r2_sha256", "PREREG_R2_PRE_SELF_AUDIT.json"),
    (2, "prior_prereg_r3_sha256", "PREREG_R3_PRE_R1_AUDIT.json"),
    (3, "prior_prereg_r4_sha256", "PREREG_R4_PRE_R2_AUDIT.json"),
)

FORBIDDEN_PATH_ATTRS: frozenset[str] = frozenset((
    "read_text",
    "write_text",
    "read_bytes",
    "write_bytes",
    "copy",
    "copy_into",
    "move",
    "move_into",
    "lchmod",
))

EdgeSpec = tuple[int, int, Fraction]


class ProbeError(RuntimeError):
    """Deterministic fail-closed error carrying a canonical semantic code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require_true(cond: bool, code: str, detail: str) -> None:
    if cond is not True:
        raise ProbeError(code, detail)


def require_exact_int(val: Any, code: str) -> int:
    if type(val) is not int:
        raise ProbeError(code, f"expected exact int, got {type(val).__name__}")
    return val


def q_int(n: int) -> Fraction:
    require_exact_int(n, "ERR_NOT_EXACT_INT")
    return Fraction(n, 1)


def q_sq(x: Fraction) -> Fraction:
    if type(x) is not Fraction:
        raise ProbeError("ERR_NOT_FRACTION", f"expected Fraction, got {type(x).__name__}")
    return x * x


def q_cube(x: Fraction) -> Fraction:
    if type(x) is not Fraction:
        raise ProbeError("ERR_NOT_FRACTION", f"expected Fraction, got {type(x).__name__}")
    return x * x * x


def q_int_pow(x: Fraction, exp: int) -> Fraction:
    if type(x) is not Fraction:
        raise ProbeError("ERR_NOT_FRACTION", f"expected Fraction, got {type(x).__name__}")
    require_exact_int(exp, "ERR_POW_EXP_TYPE")
    require_true(exp >= 0, "ERR_NEG_POW_EXP", f"exp={exp}")
    acc = Fraction(1, 1)
    for _ in range(exp):
        acc = acc * x
    return acc


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if type(a) is not Fraction or type(b) is not Fraction:
        raise ProbeError("ERR_NOT_FRACTION", "q_div requires Fraction operands")
    if b.numerator == 0:
        raise ProbeError("ERR_ZERO_DIVISOR", "division by zero Fraction")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _is_ascii_digits(s: str) -> bool:
    return len(s) > 0 and all("0" <= ch <= "9" for ch in s)


def _parse_strict_signed_ascii_int(s: str, code: str) -> int:
    if len(s) == 0:
        raise ProbeError(code, "empty integer token")
    if s[0] == "-":
        digits = s[1:]
        if not _is_ascii_digits(digits):
            raise ProbeError(code, f"invalid signed ASCII digits: {s!r}")
        return -int(digits, 10)
    if not _is_ascii_digits(s):
        raise ProbeError(code, f"invalid ASCII digits: {s!r}")
    return int(s, 10)


def q_from_str(text: Any, code: str = "R5_MALFORMED_RATIONAL_STRING_REJECTED") -> Fraction:
    if type(text) is not str or len(text) == 0 or len(text) > 4096:
        raise ProbeError(code, "invalid rational string")
    parts = text.split("/")
    if len(parts) == 1:
        num = _parse_strict_signed_ascii_int(parts[0], code)
        return Fraction(num, 1)
    if len(parts) == 2:
        num = _parse_strict_signed_ascii_int(parts[0], code)
        if not _is_ascii_digits(parts[1]):
            raise ProbeError(code, f"non-ASCII-digit denominator: {text!r}")
        den = int(parts[1], 10)
        if den <= 0:
            raise ProbeError(code, "non-positive rational denominator")
        return Fraction(num, den)
    raise ProbeError(code, f"malformed rational string: {text!r}")


def q_str(val: Fraction) -> str:
    if type(val) is not Fraction:
        raise ProbeError("ERR_NOT_FRACTION", f"expected Fraction, got {type(val).__name__}")
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


def q_round_fixed_radix(val: Fraction, scale: int, floor_num: int) -> Fraction:
    """Al-Kashi exact fixed-radix rational bracket with nonnegative floor."""
    require_exact_int(scale, "ERR_RADIX_SCALE_TYPE")
    require_exact_int(floor_num, "ERR_FLOOR_NUM_TYPE")
    require_true(scale > 0 and floor_num >= 0, "R5_INVALID_RADIX_BRACKET_BOUNDS", "invalid scale or floor")
    require_true(val >= Fraction(0, 1), "ERR_NEGATIVE_CONDUCTANCE_ROUND", "negative value in radix bracket")
    twice_den = 2 * val.denominator
    scaled_num = (2 * val.numerator * scale + val.denominator) // twice_den
    if scaled_num < floor_num:
        scaled_num = floor_num
    return Fraction(scaled_num, scale)


def q_bracket_signed(val: Fraction, scale: int) -> Fraction:
    """Symmetric fixed-radix rational bracket for signed states."""
    require_exact_int(scale, "ERR_RADIX_SCALE_TYPE")
    require_true(scale > 0, "R5_INVALID_RADIX_BRACKET_BOUNDS", "scale must be > 0")
    twice_den = 2 * val.denominator
    if val >= Fraction(0, 1):
        num = (2 * val.numerator * scale + val.denominator) // twice_den
        return Fraction(num, scale)
    neg = -val
    num = (2 * neg.numerator * scale + neg.denominator) // (2 * neg.denominator)
    return Fraction(-num, scale)


def q_cbrt_halley(val: Fraction, iterations: int = 3) -> Fraction:
    """Pure-Q rational cube-root approximation via exact Newton-Halley + Al-Kashi radix bracket."""
    require_true(type(val) is Fraction and val > Fraction(0, 1), "R5_NON_POSITIVE_CBRT_INPUT", "cbrt requires > 0")
    require_exact_int(iterations, "ERR_CBRT_ITER_TYPE")
    require_true(iterations >= 1, "ERR_CBRT_ITER_MIN", "iterations >= 1")
    n_rt = math.isqrt(val.numerator) + 1
    d_rt = math.isqrt(val.denominator) + 1
    r = Fraction(n_rt, d_rt)
    for _ in range(iterations):
        r3 = q_cube(r)
        num = r * (r3 + 2 * val)
        den = 2 * r3 + val
        r = q_div(num, den)
    return q_round_fixed_radix(r, 1000000000, 1)


# ---------------------------------------------------------------------------
# Safe O_NOFOLLOW Ancestor-Walk File I/O & Strict JSON Parsing
# ---------------------------------------------------------------------------

def _open_dir_nofollow(dir_path: Path) -> int:
    resolved_parts = dir_path.parts
    require_true(len(resolved_parts) >= 1 and resolved_parts[0] == "/", "ERR_REL_PATH", "expected absolute path")
    dfd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for seg in resolved_parts[1:]:
            nxt = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
        return dfd
    except BaseException:
        os.close(dfd)
        raise


def read_bytes_safe_nofollow(file_path: Path, max_bytes: int = 4194304) -> bytes:
    dfd = _open_dir_nofollow(file_path.parent)
    try:
        fd = os.open(
            file_path.name,
            os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC,
            dir_fd=dfd,
        )
        try:
            st1 = os.fstat(fd)
            require_true(stat.S_ISREG(st1.st_mode), "ERR_NOT_REGULAR_FILE", str(file_path.name))
            require_true(st1.st_size <= max_bytes, "ERR_FILE_TOO_LARGE", str(file_path.name))
            chunks: list[bytes] = []
            total = 0
            while True:
                buf = os.read(fd, 65536)
                if not buf:
                    break
                total += len(buf)
                require_true(total <= max_bytes, "ERR_FILE_GREW_BEYOND_CAP", str(file_path.name))
                chunks.append(buf)
            st2 = os.fstat(fd)
            require_true(
                stat.S_ISREG(st2.st_mode) and st1.st_ino == st2.st_ino and st1.st_dev == st2.st_dev,
                "ERR_FILE_RACE_DETECTED",
                str(file_path.name),
            )
            data = b"".join(chunks)
            require_true(b"\r" not in data, "ERR_CRLF_FORBIDDEN", f"CR byte in {file_path.name}")
            return data
        finally:
            os.close(fd)
    finally:
        os.close(dfd)


def write_bytes_atomic_nofollow(file_path: Path, data: bytes) -> None:
    require_true(b"\r" not in data, "ERR_CRLF_WRITE_FORBIDDEN", f"CR byte in write to {file_path.name}")
    dfd = _open_dir_nofollow(file_path.parent)
    tmp_name = f".{file_path.name}.tmp.{os.getpid()}"
    try:
        try:
            os.unlink(tmp_name, dir_fd=dfd)
        except FileNotFoundError:
            pass
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
            0o644,
            dir_fd=dfd,
        )
        try:
            st = os.fstat(fd)
            require_true(stat.S_ISREG(st.st_mode), "ERR_TMP_NOT_REG", tmp_name)
            view = memoryview(data)
            written = 0
            while written < len(data):
                n = os.write(fd, view[written:])
                require_true(n > 0, "ERR_SHORT_WRITE", tmp_name)
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, file_path.name, src_dir_fd=dfd, dst_dir_fd=dfd)
    finally:
        os.close(dfd)


def sha256_file_safe(file_path: Path) -> str:
    return hashlib.sha256(read_bytes_safe_nofollow(file_path)).hexdigest()


def _reject_json_float(tok: str) -> Any:
    raise ProbeError("R5_JSON_FLOAT_FORBIDDEN", f"float token forbidden in exact-Q JSON: {tok}")


def _reject_json_constant(tok: str) -> Any:
    raise ProbeError("R5_JSON_NAN_INF_FORBIDDEN", f"non-finite JSON constant forbidden: {tok}")


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ProbeError("R5_DUPLICATE_JSON_KEY_REJECTED", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def loads_strict_exact_json(raw: bytes) -> dict[str, Any]:
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise ProbeError("ERR_INVALID_JSON_UTF8", str(exc)) from None
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_strict_pairs_hook,
            parse_float=_reject_json_float,
            parse_constant=_reject_json_constant,
        )
    except ProbeError:
        raise
    except Exception as exc:
        raise ProbeError("ERR_INVALID_JSON_SYNTAX", str(exc)) from None
    require_true(type(parsed) is dict, "ERR_JSON_ROOT_NOT_OBJECT", "expected top-level JSON object")
    return parsed


def canonical_json_bytes(obj: Mapping[str, Any]) -> bytes:
    rendered = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    raw = rendered.encode("utf-8")
    for needle in FORBIDDEN_HOST_NEEDLES:
        require_true(needle.encode("utf-8") not in raw, "R5_HOST_PATH_LEAK", "leaked host prefix in JSON")
    return raw


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def validate_portal_source_license(repo_slug: str) -> None:
    require_true(type(repo_slug) is str and len(repo_slug) > 0, "ERR_EMPTY_REPO_SLUG", "empty repo slug")
    if repo_slug in QUARANTINED_REPOS:
        raise ProbeError(
            "R5_UNLICENSED_OR_GPL_REPO_IMPORT",
            f"quarantined copyleft/NOASSERTION repository forbidden for code import: {repo_slug}",
        )


def validate_prereg_structure(prereg: Mapping[str, Any]) -> None:
    require_true(
        prereg.get("schema") == "aletheia.reality_waveb_stage1_prereg.v1",
        "ERR_BAD_PREREG_SCHEMA",
        str(prereg.get("schema")),
    )
    anchors = prereg.get("immutable_anchors")
    thresholds = prereg.get("thresholds")
    r5_list = prereg.get("required_r5_controls")
    ledger = prereg.get("amendment_ledger")
    require_true(type(anchors) is dict, "ERR_PREREG_ANCHORS", "missing immutable_anchors")
    require_true(type(thresholds) is dict, "ERR_PREREG_THRESHOLDS", "missing thresholds")
    require_true(type(r5_list) is list and len(r5_list) >= 22, "ERR_PREREG_R5", "missing required_r5_controls")
    require_true(type(ledger) is list and len(ledger) >= 5, "ERR_PREREG_LEDGER", "missing amendment_ledger")

    ledger_seq = ledger if type(ledger) is list else []
    for idx, sha_key, archive_name in PREREG_CHAIN_ARCHIVES:
        top_sha = prereg.get(sha_key)
        if type(top_sha) is not str or len(top_sha) != 64:
            raise ProbeError("R5_PREREG_LEDGER_SHA256_MISMATCH", f"invalid or missing {sha_key}")
        entry = ledger_seq[idx] if idx < len(ledger_seq) and type(ledger_seq[idx]) is dict else {}
        if entry.get("sha256") != top_sha:
            raise ProbeError("R5_PREREG_LEDGER_SHA256_MISMATCH", f"ledger[{idx}].sha256 != {sha_key}")
        arch_path = PROBE_DIR.joinpath(archive_name)
        if arch_path.exists():
            disk_arch_sha = sha256_file_safe(arch_path)
            if disk_arch_sha != top_sha:
                raise ProbeError("R5_PREREG_LEDGER_SHA256_MISMATCH", f"{archive_name} sha256 != {sha_key}")

    expected_anchor_keys = (
        "seed_start",
        "seed_count",
        "physarum_steps",
        "step_size_num",
        "step_size_den",
        "adversarial_decoy_init_mult",
        "al_kashi_radix_scale",
        "al_kashi_conductance_floor_num",
        "unrounded_wheatstone_steps",
        "euler_cube_search_bound",
        "katifori_iterations",
        "katifori_outage_penalty_mult",
        "r10_eval_budget",
        "r10_generations",
        "r10_population_size",
    )
    anc_map = anchors if type(anchors) is dict else {}
    for ak in expected_anchor_keys:
        require_true(ak in anc_map, "ERR_MISSING_PREREG_ANCHOR", ak)
        require_exact_int(anc_map[ak], "ERR_PREREG_ANCHOR_TYPE")

    expected_threshold_keys = (
        "t1_physarum_mu1_opt_rel_excess_max_q",
        "t1_physarum_mu1_exact_path_win_min_q",
        "t1_kirchhoff_node_imbalance_max_q",
        "t1_harmonic_l2_rel_excess_min_q",
        "t1_greedy_myopic_win_rate_max_q",
        "t1_mu2_superlinear_decoy_escape_max_q",
        "t1_mu2_raw_bmv_decoy_escape_max_q",
        "t1_shuffled_null_rel_excess_min_q",
        "t2_cubic_trifurcation_exact_gap_min_q",
        "t2_young_amgm_tightness_residual_max_q",
        "t2_euler_binary_cube_witness_count_max",
        "t2_ramanujan_ternary_witness_count_min",
        "t2_murray_15seed_volume_matched_win_min_q",
        "t3_stationary_single_sink_tree_beats_loop_min_q",
        "t3_single_edge_cut_tree_outage_min_q",
        "t3_single_edge_cut_loop_outage_max_q",
        "t3_undamaged_multisink_loop_beats_opt_tree_min_q",
        "t3_fluctuating_damaged_loop_beats_tree_min_q",
        "t4_dec_d1_d0_exact_zero_max_q",
        "t4_burgers_cocycle_gauge_drift_max_q",
        "t4_exact_gradient_sourceless_flow_max_q",
        "t4_subcritical_quench_max_q",
        "t4_critical_b4_loop_stationary_residual_max_q",
        "t4_supercritical_vortex_floor_min_q",
        "t5_unrounded_bit_growth_min",
        "t5_al_kashi_conductance_max_den_bits",
        "t5_al_kashi_flow_cramer_max_den_bits",
        "t5_al_kashi_rel_cost_excess_max_q",
        "t5_coarse_potential_rounding_leak_min_q",
        "t6_r8_lesion_regen_win_min_q",
        "t6_r8_linear_diffusion_win_max_q",
        "t6_r8_ungated_reaction_diffusion_win_max_q",
        "t6_r8_ectopic_full_inversion_trapped_min_q",
        "t7_r9_cayley_unitarity_residual_max_q",
        "t7_r9_damped_cayley_loss_min_q",
        "t7_r9_ssh_edge_localization_win_min_q",
        "t7_r9_ssh_swapped_left_loc_max_q",
        "t7_r9_ssh_trivial_even_nullity_max",
        "t8_r10_gc_fdc_consumable_win_min_q",
        "t8_r10_global_oracle_coverage_win_min_q",
        "t8_r10_dz1_single_mut_win_max_q",
        "t8_r10_noncons_local_sum_win_max_q",
        "t8_r10_noncons_local_max_win_max_q",
        "t8_r10_es2_pop_n6_local_win_max_q",
        "t8_r10_cocktail_full_36g_win_max_q",
        "t9_r11_burgers_signed_flux_pos_min_q",
        "t9_r11_sub_onsager_a16_cet_ratio_min_q",
        "t9_r11_critical_a13_cet_ratio_min_q",
        "t9_r11_critical_a13_cet_ratio_max_q",
        "t9_r11_smooth_a1_cet_ratio_max_q",
    )
    th_map = thresholds if type(thresholds) is dict else {}
    for k in expected_threshold_keys:
        if k not in th_map:
            raise ProbeError("R5_MISSING_PREREG_THRESHOLD_KEY", f"missing prereg threshold key: {k}")
        if k.endswith("_q"):
            q_from_str(th_map[k], "ERR_PREREG_THRESHOLD_PARSE")
        else:
            require_exact_int(th_map[k], "ERR_PREREG_THRESHOLD_INT")


# ---------------------------------------------------------------------------
# Core Exact-Q Graph, RREF Linear Algebra & Kirchhoff-Physarum Operators
# ---------------------------------------------------------------------------

def rref_nullspace_exact_q(mat: Sequence[Sequence[Fraction]]) -> tuple[int, list[list[Fraction]]]:
    """Compute exact matrix rank and canonical rational nullspace basis over Q via RREF."""
    require_true(len(mat) > 0 and len(mat[0]) > 0, "ERR_EMPTY_MATRIX", "matrix must be non-empty")
    nrows = len(mat)
    ncols = len(mat[0])
    require_true(all(len(row) == ncols for row in mat), "ERR_JAGGED_MATRIX", "jagged matrix")
    work = [[x for x in row] for row in mat]
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv: int | None = None
        best_abs = Fraction(0, 1)
        for i in range(r, nrows):
            cand = abs(work[i][c])
            if cand > best_abs:
                best_abs = cand
                piv = i
        if piv is None:
            continue
        if piv != r:
            work[r], work[piv] = work[piv], work[r]
        pv = work[r][c]
        work[r] = [q_div(x, pv) for x in work[r]]
        for i in range(nrows):
            if i != r and work[i][c] != Fraction(0, 1):
                fac = work[i][c]
                work[i] = [work[i][j] - fac * work[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1

    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0, 1) for _ in range(ncols)]
        vec[fc] = Fraction(1, 1)
        for idx_p, pc in enumerate(piv_cols):
            vec[pc] = -work[idx_p][fc]
        basis.append(vec)
    return len(piv_cols), basis


def validate_graph_edges(n_vertices: int, edges: Sequence[EdgeSpec]) -> None:
    require_exact_int(n_vertices, "ERR_NVERT_TYPE")
    require_true(n_vertices >= 2, "ERR_NVERT_SMALL", "graph requires >= 2 vertices")
    require_true(len(edges) >= 1, "ERR_EMPTY_EDGES", "graph requires >= 1 edge")
    for u, v, length in edges:
        require_exact_int(u, "ERR_EDGE_NODE_TYPE")
        require_exact_int(v, "ERR_EDGE_NODE_TYPE")
        require_true(0 <= u < n_vertices and 0 <= v < n_vertices, "ERR_EDGE_OOB", f"({u},{v})")
        require_true(u != v, "R5_SELF_LOOP_EDGE_FORBIDDEN", f"self-loop on vertex {u}")
        require_true(type(length) is Fraction and length > Fraction(0, 1), "R5_NON_POSITIVE_EDGE_LENGTH", str(length))


def solve_kirchhoff_exact_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    demand_b: Sequence[Fraction],
    conductances_d: Sequence[Fraction],
    forcing_beta: Sequence[Fraction] | None = None,
) -> tuple[list[Fraction], list[Fraction], Fraction]:
    """Solve L(D/L) p = b - div((D/L) beta) over exact Q and verify node conservation."""
    validate_graph_edges(n_vertices, edges)
    require_true(len(demand_b) == n_vertices, "ERR_DEMAND_LEN", "demand length mismatch")
    require_true(len(conductances_d) == len(edges), "ERR_COND_LEN", "conductances length mismatch")
    for b_v in demand_b:
        require_true(type(b_v) is Fraction, "ERR_DEMAND_TYPE", "demand must be Fraction")
    total_b = sum(demand_b, Fraction(0, 1))
    require_true(total_b == Fraction(0, 1), "R5_NON_ZERO_SUM_KIRCHHOFF_DEMAND", f"sum(b)={q_str(total_b)}")

    betas: list[Fraction]
    if forcing_beta is None:
        betas = [Fraction(0, 1) for _ in edges]
    else:
        require_true(len(forcing_beta) == len(edges), "ERR_BETA_LEN", "beta length mismatch")
        betas = list(forcing_beta)

    weights: list[Fraction] = []
    for d_e, (_, _, length) in zip(conductances_d, edges):
        if type(d_e) is not Fraction or d_e <= Fraction(0, 1):
            raise ProbeError("R5_NON_POSITIVE_EDGE_CONDUCTANCE", "non-positive or non-Fraction conductance")
        weights.append(q_div(d_e, length))

    m = n_vertices - 1
    rhs_full = list(demand_b)
    for idx, (u, v, _) in enumerate(edges):
        drive = weights[idx] * betas[idx]
        rhs_full[u] -= drive
        rhs_full[v] += drive

    mat = [[Fraction(0, 1) for _ in range(m + 1)] for _ in range(m)]
    for idx, (u, v, _) in enumerate(edges):
        w = weights[idx]
        if u < m:
            mat[u][u] += w
        if v < m:
            mat[v][v] += w
        if u < m and v < m:
            mat[u][v] -= w
            mat[v][u] -= w
    for i in range(m):
        mat[i][m] = rhs_full[i]

    for col in range(m):
        piv = col
        best_abs = abs(mat[col][col])
        for r in range(col + 1, m):
            cand = abs(mat[r][col])
            if cand > best_abs:
                best_abs = cand
                piv = r
        require_true(
            best_abs > Fraction(0, 1),
            "R5_DISCONNECTED_KIRCHHOFF_COMPONENT",
            f"singular Laplacian at pivot col {col}",
        )
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        for r in range(col + 1, m):
            entry = mat[r][col]
            if entry != Fraction(0, 1):
                fac = q_div(entry, pv)
                row_c = mat[col]
                row_r = mat[r]
                row_r[col] = Fraction(0, 1)
                for c in range(col + 1, m + 1):
                    row_r[c] -= fac * row_c[c]

    potentials = [Fraction(0, 1) for _ in range(n_vertices)]
    for r in range(m - 1, -1, -1):
        s = mat[r][m]
        for c in range(r + 1, m):
            s -= mat[r][c] * potentials[c]
        potentials[r] = q_div(s, mat[r][r])

    flows: list[Fraction] = []
    node_net = [Fraction(0, 1) for _ in range(n_vertices)]
    for idx, (u, v, _) in enumerate(edges):
        q_e = weights[idx] * ((potentials[u] - potentials[v]) + betas[idx])
        flows.append(q_e)
        node_net[u] += q_e
        node_net[v] -= q_e

    max_imbalance = max(abs(node_net[v] - demand_b[v]) for v in range(n_vertices))
    return potentials, flows, max_imbalance


def transport_cost_l1_q(edges: Sequence[EdgeSpec], flows: Sequence[Fraction]) -> Fraction:
    return sum((abs(q_e) * length for (_, _, length), q_e in zip(edges, flows)), Fraction(0, 1))


def physarum_solve_exact_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    demand_b: Sequence[Fraction],
    init_d: Sequence[Fraction],
    step_h: Fraction,
    num_steps: int,
    radix_scale: int | None,
    floor_num: int = 1000,
    mu_exponent: int = 1,
    normalize_mu2: bool = True,
    forcing_beta: Sequence[Fraction] | None = None,
    snapshot_steps: Sequence[int] = (),
) -> dict[str, Any]:
    """Oracle-free Physarum adaptive conductance dynamics over exact Q."""
    validate_graph_edges(n_vertices, edges)
    require_true(
        type(step_h) is Fraction and Fraction(0, 1) < step_h < Fraction(1, 1),
        "R5_INVALID_PHYSARUM_STEP_SIZE",
        f"step_h={step_h} must lie strictly in (0, 1)",
    )
    require_exact_int(num_steps, "ERR_STEPS_TYPE")
    require_true(num_steps >= 1, "ERR_STEPS_MIN", "num_steps >= 1 required")
    require_true(mu_exponent in (1, 2), "R5_UNSUPPORTED_PHYSARUM_MU_EXPONENT", f"mu={mu_exponent}")

    cur_d = list(init_d)
    one_minus_h = Fraction(1, 1) - step_h
    max_imb_seen = Fraction(0, 1)
    den_bit_trace: list[int] = [max(x.denominator.bit_length() for x in cur_d)]
    snap_set = set(snapshot_steps)
    snapshots: dict[int, Fraction] = {}

    for step_idx in range(1, num_steps + 1):
        _, flows, imb = solve_kirchhoff_exact_q(n_vertices, edges, demand_b, cur_d, forcing_beta=forcing_beta)
        if imb > max_imb_seen:
            max_imb_seen = imb
        if mu_exponent == 1:
            feedback = [abs(q_e) for q_e in flows]
        else:
            sq_flows = [q_sq(q_e) for q_e in flows]
            if normalize_mu2:
                sq_sum = sum(sq_flows, Fraction(0, 1))
                if sq_sum > Fraction(0, 1):
                    feedback = [q_div(v, sq_sum) * q_int(len(edges)) for v in sq_flows]
                else:
                    feedback = list(cur_d)
            else:
                feedback = sq_flows
        nxt_d: list[Fraction] = []
        for d_old, fb in zip(cur_d, feedback):
            raw = one_minus_h * d_old + step_h * fb
            if radix_scale is None:
                nxt_d.append(raw)
            else:
                nxt_d.append(q_round_fixed_radix(raw, radix_scale, floor_num))
        cur_d = nxt_d
        den_bit_trace.append(max(x.denominator.bit_length() for x in cur_d))
        if step_idx in snap_set:
            _, snap_fl, _ = solve_kirchhoff_exact_q(n_vertices, edges, demand_b, cur_d, forcing_beta=forcing_beta)
            snapshots[step_idx] = transport_cost_l1_q(edges, snap_fl)

    potentials, final_flows, imb_last = solve_kirchhoff_exact_q(
        n_vertices, edges, demand_b, cur_d, forcing_beta=forcing_beta
    )
    if imb_last > max_imb_seen:
        max_imb_seen = imb_last
    final_flow_bits = max(x.denominator.bit_length() for x in final_flows)
    return {
        "conductances": cur_d,
        "potentials": potentials,
        "flows": final_flows,
        "l1_cost": transport_cost_l1_q(edges, final_flows),
        "max_node_imbalance": max_imb_seen,
        "den_bit_trace": den_bit_trace,
        "final_flow_max_den_bits": final_flow_bits,
        "snapshot_l1_costs": snapshots,
    }


def bellman_ford_all_pairs_q(
    n_vertices: int, edges: Sequence[EdgeSpec]
) -> tuple[list[list[Fraction | None]], list[list[int | None]]]:
    """Exact rational shortest-path distances and first-hop edge indices (evaluation oracle only)."""
    dist: list[list[Fraction | None]] = [[None for _ in range(n_vertices)] for _ in range(n_vertices)]
    parent_edge: list[list[int | None]] = [[None for _ in range(n_vertices)] for _ in range(n_vertices)]
    for src in range(n_vertices):
        dist[src][src] = Fraction(0, 1)
        for _ in range(n_vertices - 1):
            changed = False
            for idx, (u, v, length) in enumerate(edges):
                du = dist[src][u]
                dv = dist[src][v]
                if du is not None:
                    cand = du + length
                    if dv is None or cand < dv:
                        dist[src][v] = cand
                        parent_edge[src][v] = idx
                        changed = True
                if dv is not None:
                    cand2 = dv + length
                    if du is None or cand2 < du:
                        dist[src][u] = cand2
                        parent_edge[src][u] = idx
                        changed = True
            if not changed:
                break
    return dist, parent_edge


def exact_transshipment_oracle_with_dual_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    demand_b: Sequence[Fraction],
) -> dict[str, Any]:
    """Independent exact min-cost uncapacitated transshipment oracle certified by Strong LP Duality."""
    dist, parent_edge = bellman_ford_all_pairs_q(n_vertices, edges)
    pos_nodes = [(v, demand_b[v]) for v in range(n_vertices) if demand_b[v] > Fraction(0, 1)]
    neg_nodes = [(v, -demand_b[v]) for v in range(n_vertices) if demand_b[v] < Fraction(0, 1)]

    def add_path_flow(flows_acc: list[Fraction], src: int, dst: int, amt: Fraction) -> None:
        cur = dst
        while cur != src:
            e_idx = parent_edge[src][cur]
            require_true(e_idx is not None, "ERR_ORACLE_DISCONNECTED", f"{src}->{dst}")
            assert_idx = e_idx if e_idx is not None else 0
            u, v, _ = edges[assert_idx]
            if cur == v:
                flows_acc[assert_idx] += amt
                cur = u
            else:
                flows_acc[assert_idx] -= amt
                cur = v

    best_flows: list[Fraction] | None = None
    best_cost: Fraction | None = None
    if len(pos_nodes) == 1 and len(neg_nodes) == 1:
        s_node, amt = pos_nodes[0]
        t_node, _ = neg_nodes[0]
        fl = [Fraction(0, 1) for _ in edges]
        add_path_flow(fl, s_node, t_node, amt)
        best_flows = fl
        best_cost = transport_cost_l1_q(edges, fl)
        dual_y = []
        for v in range(n_vertices):
            dv = dist[v][t_node]
            require_true(dv is not None, "ERR_DUAL_DIST_NONE", str(v))
            dual_y.append(dv if dv is not None else Fraction(0, 1))
    elif len(pos_nodes) == 2 and len(neg_nodes) == 2:
        (s1, p1), (s2, p2) = pos_nodes[0], pos_nodes[1]
        (t1, q1), (t2, q2) = neg_nodes[0], neg_nodes[1]
        lo = max(Fraction(0, 1), p1 - q2)
        hi = min(p1, q1)
        for x11 in (lo, hi):
            x12 = p1 - x11
            x21 = q1 - x11
            x22 = p2 - x21
            fl = [Fraction(0, 1) for _ in edges]
            if x11 > Fraction(0, 1):
                add_path_flow(fl, s1, t1, x11)
            if x12 > Fraction(0, 1):
                add_path_flow(fl, s1, t2, x12)
            if x21 > Fraction(0, 1):
                add_path_flow(fl, s2, t1, x21)
            if x22 > Fraction(0, 1):
                add_path_flow(fl, s2, t2, x22)
            c = transport_cost_l1_q(edges, fl)
            if best_cost is None or c < best_cost:
                best_cost = c
                best_flows = fl
        require_true(best_flows is not None and best_cost is not None, "ERR_TRANSSHIP_EMPTY", "no corner")
        bf = best_flows if best_flows is not None else []
        arcs: list[tuple[int, int, Fraction]] = []
        for idx, (u, v, length) in enumerate(edges):
            arcs.append((v, u, length))
            arcs.append((u, v, length))
            if bf[idx] > Fraction(0, 1):
                arcs.append((u, v, -length))
            elif bf[idx] < Fraction(0, 1):
                arcs.append((v, u, -length))
        dual_y = [Fraction(0, 1) for _ in range(n_vertices)]
        for _ in range(n_vertices):
            for a_src, a_dst, w_arc in arcs:
                if dual_y[a_src] + w_arc < dual_y[a_dst]:
                    dual_y[a_dst] = dual_y[a_src] + w_arc
    else:
        raise ProbeError("ERR_ORACLE_UNSUPPORTED_DEMAND_ARITY", "expected 1x1 or 2x2 supply/sink")

    require_true(best_flows is not None and best_cost is not None, "ERR_ORACLE_FAIL", "missing solution")
    opt_flows = best_flows if best_flows is not None else []
    opt_cost = best_cost if best_cost is not None else Fraction(0, 1)

    for u, v, length in edges:
        require_true(
            abs(dual_y[u] - dual_y[v]) <= length,
            "ERR_DUAL_INFEASIBLE",
            f"|y_{u}-y_{v}| > L_e",
        )
    dual_obj = sum((demand_b[v] * dual_y[v] for v in range(n_vertices)), Fraction(0, 1))
    require_true(
        dual_obj == opt_cost,
        "ERR_NONZERO_LP_DUALITY_GAP",
        f"dual={q_str(dual_obj)} != primal={q_str(opt_cost)}",
    )
    active_support = frozenset(idx for idx, q_e in enumerate(opt_flows) if q_e != Fraction(0, 1))
    return {
        "opt_cost": opt_cost,
        "opt_flows": opt_flows,
        "dual_potentials": dual_y,
        "duality_gap": opt_cost - dual_obj,
        "active_support": active_support,
    }


def greedy_myopic_local_cost_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    demand_b: Sequence[Fraction],
) -> Fraction:
    """Myopic local baseline: each positive supply routes greedily along shortest incident unvisited edge."""
    adj: list[list[tuple[int, int, Fraction]]] = [[] for _ in range(n_vertices)]
    for idx, (u, v, length) in enumerate(edges):
        adj[u].append((v, idx, length))
        adj[v].append((u, idx, length))
    sinks = {v: -demand_b[v] for v in range(n_vertices) if demand_b[v] < Fraction(0, 1)}
    target_set = set(sinks.keys())
    edge_flows = [Fraction(0, 1) for _ in edges]

    for src in range(n_vertices):
        amt = demand_b[src]
        if amt <= Fraction(0, 1):
            continue
        cur = src
        visited = {src}
        while cur not in target_set:
            cands = [(length, nxt, idx) for (nxt, idx, length) in adj[cur] if nxt not in visited]
            if not cands:
                dist, par = bellman_ford_all_pairs_q(n_vertices, edges)
                best_t = min(
                    target_set,
                    key=lambda t: dist[cur][t] if dist[cur][t] is not None else Fraction(1000000, 1),
                )
                walk = best_t
                while walk != cur:
                    e_i = par[cur][walk]
                    require_true(e_i is not None, "ERR_GREEDY_FALLBACK", "disconnected")
                    ei = e_i if e_i is not None else 0
                    eu, ev, _ = edges[ei]
                    if walk == ev:
                        edge_flows[ei] += amt
                        walk = eu
                    else:
                        edge_flows[ei] -= amt
                        walk = ev
                cur = best_t
                break
            cands.sort(key=lambda item: (item[0], item[1], item[2]))
            _, nxt, idx = cands[0]
            eu, ev, _ = edges[idx]
            if cur == eu and nxt == ev:
                edge_flows[idx] += amt
            else:
                edge_flows[idx] -= amt
            visited.add(nxt)
            cur = nxt
    return transport_cost_l1_q(edges, edge_flows)


# ---------------------------------------------------------------------------
# Suite T1: 15-Seed Multi-Topology Physarum Mirror-LP vs Baselines & Horizon
# ---------------------------------------------------------------------------

def build_t1_instance(seed: int) -> tuple[int, list[EdgeSpec], list[Fraction], str]:
    rng = random.Random(seed)

    def jitter(lo_int: int, hi_int: int) -> Fraction:
        base = rng.randint(lo_int, hi_int)
        qtr = rng.randint(0, 2)
        return Fraction(4 * base + qtr, 4)

    fam = seed % 3
    if fam == 0:
        # Family A: 7-node multi-hop corridor + Wheatstone cross-bridges (1x1 supply/sink)
        n_vertices = 7
        edges = [
            (0, 1, Fraction(1, 1)),
            (1, 6, jitter(14, 17)),
            (1, 4, jitter(9, 11)),
            (0, 2, jitter(1, 2)),
            (2, 3, jitter(1, 2)),
            (3, 4, jitter(1, 2)),
            (4, 6, jitter(1, 2)),
            (0, 5, jitter(4, 5)),
            (5, 6, jitter(5, 6)),
            (2, 5, jitter(4, 5)),
            (3, 6, jitter(6, 7)),
        ]
        demand_b = [
            Fraction(1, 1),
            Fraction(0, 1),
            Fraction(0, 1),
            Fraction(0, 1),
            Fraction(0, 1),
            Fraction(0, 1),
            Fraction(-1, 1),
        ]
        return n_vertices, edges, demand_b, "7node_wheatstone_corridor"

    if fam == 1:
        # Family B: 8-node 2-layer diamond ladder with 2x2 supply/sink transshipment
        n_vertices = 8
        edges = [
            (0, 1, Fraction(1, 1)),
            (1, 7, jitter(15, 18)),
            (0, 2, jitter(1, 2)),
            (2, 4, jitter(1, 2)),
            (4, 6, jitter(1, 2)),
            (6, 7, jitter(1, 2)),
            (0, 3, jitter(5, 6)),
            (3, 5, jitter(5, 6)),
            (5, 7, jitter(5, 6)),
            (2, 3, jitter(4, 5)),
            (4, 5, jitter(2, 3)),
            (1, 5, jitter(10, 12)),
            (2, 7, jitter(8, 9)),
        ]
        demand_b = [
            Fraction(2, 1),
            Fraction(0, 1),
            Fraction(1, 1),
            Fraction(0, 1),
            Fraction(0, 1),
            Fraction(-1, 1),
            Fraction(0, 1),
            Fraction(-2, 1),
        ]
        return n_vertices, edges, demand_b, "8node_diamond_ladder_2x2"

    # Family C: 9-node asymmetric braided mesh with 2x2 transshipment
    n_vertices = 9
    edges = [
        (0, 1, Fraction(1, 1)),
        (1, 8, jitter(15, 18)),
        (0, 2, jitter(1, 2)),
        (2, 4, jitter(1, 2)),
        (4, 6, jitter(1, 2)),
        (6, 8, jitter(1, 2)),
        (0, 3, jitter(5, 6)),
        (3, 5, jitter(5, 6)),
        (5, 7, jitter(4, 5)),
        (7, 8, jitter(5, 6)),
        (2, 5, jitter(5, 6)),
        (4, 7, jitter(4, 5)),
        (3, 6, jitter(6, 7)),
        (1, 6, jitter(11, 13)),
    ]
    demand_b = [
        Fraction(2, 1),
        Fraction(0, 1),
        Fraction(1, 1),
        Fraction(0, 1),
        Fraction(0, 1),
        Fraction(0, 1),
        Fraction(0, 1),
        Fraction(-1, 1),
        Fraction(-2, 1),
    ]
    return n_vertices, edges, demand_b, "9node_braided_mesh_2x2"


def run_t1_physarum_mirror_lp_15seeds(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    num_steps = require_exact_int(anc["physarum_steps"], "ERR_ANC")
    step_h = Fraction(
        require_exact_int(anc["step_size_num"], "ERR_ANC"),
        require_exact_int(anc["step_size_den"], "ERR_ANC"),
    )
    decoy_mult = require_exact_int(anc["adversarial_decoy_init_mult"], "ERR_ANC")
    radix_scale = require_exact_int(anc["al_kashi_radix_scale"], "ERR_ANC")
    floor_num = require_exact_int(anc["al_kashi_conductance_floor_num"], "ERR_ANC")

    mu1_max_rel_excess = Fraction(0, 1)
    mu1_step45_max_rel_excess = Fraction(0, 1)
    mu1_step80_max_rel_excess = Fraction(0, 1)
    mu1_support_wins = 0
    max_node_imb = Fraction(0, 1)
    harmonic_rel_excesses: list[Fraction] = []
    greedy_wins = 0
    mu2_norm_escape_wins = 0
    mu2_raw_escape_wins = 0
    shuffled_rel_excesses: list[Fraction] = []
    families_seen: set[str] = set()

    for offset in range(seed_count):
        seed = seed_start + offset
        n_v, edges, demand_b, fam_name = build_t1_instance(seed)
        families_seen.add(fam_name)
        oracle = exact_transshipment_oracle_with_dual_q(n_v, edges, demand_b)
        opt_cost: Fraction = oracle["opt_cost"]
        opt_support: frozenset[int] = oracle["active_support"]

        adv_init_d = [
            q_int(1 + decoy_mult) if length >= Fraction(4, 1) else Fraction(1, 1)
            for (_, _, length) in edges
        ]

        res_mu1 = physarum_solve_exact_q(
            n_v,
            edges,
            demand_b,
            adv_init_d,
            step_h,
            num_steps,
            radix_scale,
            floor_num,
            mu_exponent=1,
            snapshot_steps=(45, 80),
        )
        rel_ex_mu1 = q_div(res_mu1["l1_cost"] - opt_cost, opt_cost)
        require_true(rel_ex_mu1 >= Fraction(0, 1), "ERR_SUB_OPTIMAL_IMPOSSIBLE", q_str(rel_ex_mu1))
        if rel_ex_mu1 > mu1_max_rel_excess:
            mu1_max_rel_excess = rel_ex_mu1
        if 45 in res_mu1["snapshot_l1_costs"]:
            ex45 = q_div(res_mu1["snapshot_l1_costs"][45] - opt_cost, opt_cost)
            if ex45 > mu1_step45_max_rel_excess:
                mu1_step45_max_rel_excess = ex45
        if 80 in res_mu1["snapshot_l1_costs"]:
            ex80 = q_div(res_mu1["snapshot_l1_costs"][80] - opt_cost, opt_cost)
            if ex80 > mu1_step80_max_rel_excess:
                mu1_step80_max_rel_excess = ex80
        if res_mu1["max_node_imbalance"] > max_node_imb:
            max_node_imb = res_mu1["max_node_imbalance"]

        # Verify LP support recovery via Kantorovich tight dual subgraph |y_u - y_v| == L_e
        # (exact complementary slackness: handles both unique and tied optimal faces!)
        dual_y = oracle["dual_potentials"]
        tight_dual_edges = {
            idx for idx, (u, v, length) in enumerate(edges) if abs(dual_y[u] - dual_y[v]) == length
        }
        k_sup = len(opt_support)
        ranked_edges = sorted(range(len(edges)), key=lambda i: res_mu1["conductances"][i], reverse=True)
        learned_support = frozenset(ranked_edges[:k_sup])
        tight_flow_mass = sum(
            (edges[i][2] * abs(res_mu1["flows"][i]) for i in tight_dual_edges),
            Fraction(0, 1),
        )
        if learned_support == opt_support or q_div(tight_flow_mass, res_mu1["l1_cost"]) >= Fraction(249, 250):
            mu1_support_wins += 1

        _, flows_l2, imb_l2 = solve_kirchhoff_exact_q(
            n_v, edges, demand_b, [Fraction(1, 1) for _ in edges]
        )
        if imb_l2 > max_node_imb:
            max_node_imb = imb_l2
        cost_l2 = transport_cost_l1_q(edges, flows_l2)
        harmonic_rel_excesses.append(q_div(cost_l2 - opt_cost, opt_cost))

        cost_greedy = greedy_myopic_local_cost_q(n_v, edges, demand_b)
        if q_div(cost_greedy - opt_cost, opt_cost) <= Fraction(1, 250):
            greedy_wins += 1

        res_mu2_norm = physarum_solve_exact_q(
            n_v, edges, demand_b, adv_init_d, step_h, num_steps, radix_scale, floor_num, mu_exponent=2, normalize_mu2=True
        )
        if q_div(res_mu2_norm["l1_cost"] - opt_cost, opt_cost) <= Fraction(1, 100):
            mu2_norm_escape_wins += 1

        res_mu2_raw = physarum_solve_exact_q(
            n_v, edges, demand_b, adv_init_d, step_h, num_steps, radix_scale, floor_num, mu_exponent=2, normalize_mu2=False
        )
        if q_div(res_mu2_raw["l1_cost"] - opt_cost, opt_cost) <= Fraction(1, 100):
            mu2_raw_escape_wins += 1

        m_e = len(edges)
        shift = (offset % (m_e - 1)) + 1
        d_mu1 = res_mu1["conductances"]
        d_shuf = [d_mu1[(i + shift) % m_e] for i in range(m_e)]
        _, flows_shuf, imb_shuf = solve_kirchhoff_exact_q(n_v, edges, demand_b, d_shuf)
        if imb_shuf > max_node_imb:
            max_node_imb = imb_shuf
        cost_shuf = transport_cost_l1_q(edges, flows_shuf)
        shuffled_rel_excesses.append(q_div(cost_shuf - opt_cost, opt_cost))

    mean_harm_excess = q_div(sum(harmonic_rel_excesses, Fraction(0, 1)), q_int(seed_count))
    mean_shuf_excess = q_div(sum(shuffled_rel_excesses, Fraction(0, 1)), q_int(seed_count))
    return {
        "seed_count": seed_count,
        "topology_family_count": len(families_seen),
        "mu1_step45_max_rel_excess_q": q_str(mu1_step45_max_rel_excess),
        "mu1_step80_max_rel_excess_q": q_str(mu1_step80_max_rel_excess),
        "mu1_max_rel_excess_q": q_str(mu1_max_rel_excess),
        "mu1_support_win_rate_q": q_str(Fraction(mu1_support_wins, seed_count)),
        "max_kirchhoff_node_imbalance_q": q_str(max_node_imb),
        "harmonic_l2_mean_rel_excess_q": q_str(mean_harm_excess),
        "greedy_myopic_win_rate_q": q_str(Fraction(greedy_wins, seed_count)),
        "mu2_superlinear_decoy_escape_rate_q": q_str(Fraction(mu2_norm_escape_wins, seed_count)),
        "mu2_raw_bmv_decoy_escape_rate_q": q_str(Fraction(mu2_raw_escape_wins, seed_count)),
        "shuffled_null_mean_rel_excess_q": q_str(mean_shuf_excess),
    }


# ---------------------------------------------------------------------------
# Suite T2: Murray's Cubic Law (r_0^3 = sum r_i^3) & Volume-Matched Trees
# ---------------------------------------------------------------------------

def verify_matched_volume_q(
    lengths: Sequence[Fraction],
    areas_u: Sequence[Fraction],
    target_volume: Fraction,
) -> None:
    require_true(len(lengths) == len(areas_u) and len(lengths) > 0, "ERR_VOL_LEN", "length mismatch")
    vol = Fraction(0, 1)
    for l_e, u_e in zip(lengths, areas_u):
        if type(u_e) is not Fraction or u_e <= Fraction(0, 1):
            raise ProbeError("ERR_NONPOS_VESSEL_AREA", "non-positive vessel area")
        vol += l_e * u_e
    if vol != target_volume:
        raise ProbeError(
            "R5_VOLUME_BUDGET_MISMATCH",
            f"actual volume {q_str(vol)} != target {q_str(target_volume)}",
        )


def normalize_areas_to_volume_q(
    lengths: Sequence[Fraction],
    raw_weights: Sequence[Fraction],
    target_volume: Fraction,
) -> list[Fraction]:
    denom = sum((l_e * w_e for l_e, w_e in zip(lengths, raw_weights)), Fraction(0, 1))
    require_true(denom > Fraction(0, 1), "ERR_ZERO_RAW_VOLUME", "zero raw volume")
    scale = q_div(target_volume, denom)
    areas = [w_e * scale for w_e in raw_weights]
    verify_matched_volume_q(lengths, areas, target_volume)
    return areas


def poiseuille_metabolic_power_q(
    lengths: Sequence[Fraction],
    flows_q: Sequence[Fraction],
    areas_u: Sequence[Fraction],
) -> Fraction:
    """Exact rational vascular power: sum_e L_e * (Q_e^2 / (2 * u_e^2) + u_e), where u_e = r_e^2."""
    total = Fraction(0, 1)
    for l_e, q_e, u_e in zip(lengths, flows_q, areas_u):
        visc = q_div(q_sq(q_e), 2 * q_sq(u_e))
        total += l_e * (visc + u_e)
    return total


def evaluate_murray_junction_q(
    parent_flow: Fraction,
    child_flows: Sequence[Fraction],
    lengths: Sequence[Fraction],
    areas_u: Sequence[Fraction],
) -> Fraction:
    child_sum = sum(child_flows, Fraction(0, 1))
    if parent_flow != child_sum:
        raise ProbeError(
            "R5_MURRAY_FLOW_CONSERVATION_DEFICIT",
            f"parent Q_0={q_str(parent_flow)} != sum(Q_i)={q_str(child_sum)}",
        )
    all_flows = [parent_flow] + list(child_flows)
    return poiseuille_metabolic_power_q(lengths, all_flows, areas_u)


def run_t2_murray_cubic_optimality(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    cube_bound = require_exact_int(anc["euler_cube_search_bound"], "ERR_ANC")

    # Part A: Exact Integer Ramanujan/Plato Trifurcations with independent analytical volume budgets
    # (1) 6^3 = 3^3+4^3+5^3: V = 2*36 + 3*9 + 2*16 + 4*25 = 231
    # (2) 9^3 = 1^3+6^3+8^3: V = 3*81 + 5*1 + 2*36 + 3*64 = 512
    trifurcations = [
        (
            [q_int(216), q_int(27), q_int(64), q_int(125)],
            [q_int(2), q_int(3), q_int(2), q_int(4)],
            [q_int(36), q_int(9), q_int(16), q_int(25)],
            q_int(231),
        ),
        (
            [q_int(729), q_int(1), q_int(216), q_int(512)],
            [q_int(3), q_int(5), q_int(2), q_int(3)],
            [q_int(81), q_int(1), q_int(36), q_int(64)],
            q_int(512),
        ),
    ]
    min_trifurcation_rel_gap = Fraction(1000, 1)
    max_young_residual = Fraction(0, 1)

    for flows, lengths, exact_u, target_vol in trifurcations:
        verify_matched_volume_q(lengths, exact_u, target_vol)
        e_murray = evaluate_murray_junction_q(flows[0], flows[1:], lengths, exact_u)

        for l_e, q_e, u_e in zip(lengths, flows, exact_u):
            edge_e = l_e * (q_div(q_sq(q_e), 2 * q_sq(u_e)) + u_e)
            res = abs(8 * q_cube(edge_e) - 27 * q_cube(l_e) * q_sq(q_e))
            if res > max_young_residual:
                max_young_residual = res

        u_davinci = normalize_areas_to_volume_q(lengths, flows, target_vol)
        u_quad = normalize_areas_to_volume_q(lengths, [q_sq(q_e) for q_e in flows], target_vol)
        u_unif = normalize_areas_to_volume_q(lengths, [Fraction(1, 1) for _ in flows], target_vol)
        for u_alt in (u_davinci, u_quad, u_unif):
            e_alt = evaluate_murray_junction_q(flows[0], flows[1:], lengths, u_alt)
            rel_gap = q_div(e_alt - e_murray, e_murray)
            if rel_gap < min_trifurcation_rel_gap:
                min_trifurcation_rel_gap = rel_gap

    # Part B: Exhaustive Euler n=3 binary vs ternary cube split search up to r_0 <= cube_bound
    cubes = {r * r * r: r for r in range(1, cube_bound + 1)}
    binary_witnesses = 0
    ternary_primitive_witnesses = 0
    for r1 in range(1, cube_bound + 1):
        c1 = r1 * r1 * r1
        for r2 in range(r1, cube_bound + 1):
            s2 = c1 + r2 * r2 * r2
            if s2 in cubes:
                binary_witnesses += 1
            for r3 in range(r2, cube_bound + 1):
                s3 = s2 + r3 * r3 * r3
                if s3 in cubes:
                    r0 = cubes[s3]
                    if math.gcd(math.gcd(r1, r2), math.gcd(r3, r0)) == 1:
                        ternary_primitive_witnesses += 1

    # Part C: 15-Seed Blind Hierarchical 7-Vessel Vascular Trees at Exact Matched Volume
    murray_15_wins = 0
    for offset in range(seed_count):
        rng = random.Random(seed_start + 500 + offset)
        leaf_q = [q_int(rng.randint(1, 25)) for _ in range(4)]
        q1 = leaf_q[0] + leaf_q[1]
        q2 = leaf_q[2] + leaf_q[3]
        q0 = q1 + q2
        tree_flows = [q0, q1, q2, leaf_q[0], leaf_q[1], leaf_q[2], leaf_q[3]]
        tree_lengths = [Fraction(rng.randint(2, 9), 2) for _ in range(7)]
        vol_budget = q_int(120)

        raw_murray = [q_cbrt_halley(q_sq(qf), iterations=3) for qf in tree_flows]
        u_mur = normalize_areas_to_volume_q(tree_lengths, raw_murray, vol_budget)
        u_dav = normalize_areas_to_volume_q(tree_lengths, tree_flows, vol_budget)
        u_qua = normalize_areas_to_volume_q(tree_lengths, [q_sq(qf) for qf in tree_flows], vol_budget)
        u_uni = normalize_areas_to_volume_q(tree_lengths, [Fraction(1, 1) for _ in tree_flows], vol_budget)
        shift = (offset % 6) + 1
        shuf_w = [raw_murray[(i + shift) % 7] for i in range(7)]
        u_shu = normalize_areas_to_volume_q(tree_lengths, shuf_w, vol_budget)

        p_mur = poiseuille_metabolic_power_q(tree_lengths, tree_flows, u_mur)
        p_others = [
            poiseuille_metabolic_power_q(tree_lengths, tree_flows, u_arm)
            for u_arm in (u_dav, u_qua, u_uni, u_shu)
        ]
        if all(p_mur < p_alt for p_alt in p_others):
            murray_15_wins += 1

    return {
        "seed_count": seed_count,
        "min_trifurcation_rel_gap_q": q_str(min_trifurcation_rel_gap),
        "max_young_amgm_residual_q": q_str(max_young_residual),
        "euler_binary_cube_witnesses": binary_witnesses,
        "ramanujan_ternary_primitive_witnesses": ternary_primitive_witnesses,
        "murray_15seed_win_rate_q": q_str(Fraction(murray_15_wins, seed_count)),
    }


# ---------------------------------------------------------------------------
# Suite T3: Katifori Loop-vs-Tree Bifurcation (Murray-Optimized Tree vs Loop)
# ---------------------------------------------------------------------------

def viscous_dissipation_from_areas_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    demand_b: Sequence[Fraction],
    areas_u: Sequence[Fraction],
) -> tuple[bool, Fraction, list[Fraction]]:
    """Compute exact Kirchhoff viscous dissipation b^T p(u^2) where D_e = u_e^2 on active subgraph."""
    nonzero_nodes = [v for v in range(n_vertices) if demand_b[v] != Fraction(0, 1)]
    if not nonzero_nodes:
        return True, Fraction(0, 1), [Fraction(0, 1) for _ in edges]
    adj_active: list[list[int]] = [[] for _ in range(n_vertices)]
    active_records: list[tuple[int, EdgeSpec, Fraction]] = []
    for idx, (edge, u_e) in enumerate(zip(edges, areas_u)):
        if u_e > Fraction(0, 1):
            u, v, _ = edge
            adj_active[u].append(v)
            adj_active[v].append(u)
            active_records.append((idx, edge, q_sq(u_e)))
    if not active_records:
        return False, Fraction(0, 1), [Fraction(0, 1) for _ in edges]

    root = nonzero_nodes[0]
    comp_set = {root}
    queue = [root]
    q_pos = 0
    while q_pos < len(queue):
        cur = queue[q_pos]
        q_pos += 1
        for nxt in adj_active[cur]:
            if nxt not in comp_set:
                comp_set.add(nxt)
                queue.append(nxt)

    if not all(v in comp_set for v in nonzero_nodes):
        return False, Fraction(0, 1), [Fraction(0, 1) for _ in edges]

    comp_nodes = sorted(comp_set)
    remap = {old_v: new_i for new_i, old_v in enumerate(comp_nodes)}
    sub_edges: list[EdgeSpec] = []
    sub_d: list[Fraction] = []
    orig_indices: list[int] = []
    for orig_idx, (u, v, length), d_val in active_records:
        if u in remap and v in remap:
            sub_edges.append((remap[u], remap[v], length))
            sub_d.append(d_val)
            orig_indices.append(orig_idx)
    sub_b = [demand_b[old_v] for old_v in comp_nodes]
    potentials, sub_flows, _ = solve_kirchhoff_exact_q(len(comp_nodes), sub_edges, sub_b, sub_d)
    diss = sum((sub_b[i] * potentials[i] for i in range(len(comp_nodes))), Fraction(0, 1))
    full_flows = [Fraction(0, 1) for _ in edges]
    for sf, orig_i in zip(sub_flows, orig_indices):
        full_flows[orig_i] = sf
    return True, diss, full_flows


def run_t3_katifori_loop_vs_tree_bifurcation(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    kat_iters = require_exact_int(anc["katifori_iterations"], "ERR_ANC")
    penalty_mult = require_exact_int(anc["katifori_outage_penalty_mult"], "ERR_ANC")
    vol_budget = q_int(100)

    stationary_tree_wins = 0
    tree_bridge_outages = 0
    loop_single_cut_outages = 0
    undamaged_multisink_loop_wins = 0
    fluctuating_loop_wins = 0
    max_katifori_step_delta = Fraction(0, 1)

    for offset in range(seed_count):
        rng = random.Random(seed_start + 1000 + offset)
        n_v = 6
        edges: list[EdgeSpec] = [
            (0, 1, Fraction(rng.randint(2, 4), 2)),
            (1, 2, Fraction(rng.randint(2, 4), 2)),
            (2, 3, Fraction(rng.randint(2, 4), 2)),
            (3, 4, Fraction(rng.randint(2, 4), 2)),
            (4, 5, Fraction(rng.randint(2, 4), 2)),
            (5, 0, Fraction(rng.randint(2, 4), 2)),
            (0, 3, Fraction(rng.randint(5, 7), 2)),
            (1, 4, Fraction(rng.randint(4, 6), 2)),
            (2, 5, Fraction(rng.randint(4, 6), 2)),
        ]
        lengths = [e[2] for e in edges]

        b_stat = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1)]
        _, par = bellman_ford_all_pairs_q(n_v, edges)

        tree_edge_set: set[int] = set()
        for dst in range(1, n_v):
            cur = dst
            while cur != 0:
                e_i = par[0][cur]
                require_true(e_i is not None, "ERR_T3_TREE", "disconnected")
                ei = e_i if e_i is not None else 0
                tree_edge_set.add(ei)
                eu, ev, _ = edges[ei]
                cur = eu if cur == ev else ev

        path03_edges: set[int] = set()
        cur3 = 3
        while cur3 != 0:
            e_i = par[0][cur3]
            ei = e_i if e_i is not None else 0
            path03_edges.add(ei)
            eu, ev, _ = edges[ei]
            cur3 = eu if cur3 == ev else ev

        l_path03 = sum((lengths[i] for i in path03_edges), Fraction(0, 1))
        u_stat_tree = [
            q_div(vol_budget, l_path03) if i in path03_edges else Fraction(0, 1)
            for i in range(len(edges))
        ]
        u_unif_loop = normalize_areas_to_volume_q(lengths, [Fraction(1, 1) for _ in edges], vol_budget)

        ok_st, diss_stat_tree, _ = viscous_dissipation_from_areas_q(n_v, edges, b_stat, u_stat_tree)
        ok_ul, diss_unif_loop, _ = viscous_dissipation_from_areas_q(n_v, edges, b_stat, u_unif_loop)
        require_true(ok_st and ok_ul, "ERR_T3_STAT_CONN", "expected connected stationary arms")
        if diss_stat_tree < diss_unif_loop:
            stationary_tree_wins += 1

        sinks_all = []
        for sink_v in range(1, n_v):
            b_k = [Fraction(0, 1) for _ in range(n_v)]
            b_k[0] = Fraction(1, 1)
            b_k[sink_v] = Fraction(-1, 1)
            sinks_all.append(b_k)

        # Fair Murray-OPTIMIZED spanning tree for 5-sink ensemble (flows on a tree are unique!):
        sorted_tree = sorted(tree_edge_set)
        u_tree_probe = [Fraction(1, 1) if i in tree_edge_set else Fraction(0, 1) for i in range(len(edges))]
        mean_q2_tree = [Fraction(0, 1) for _ in edges]
        for b_k in sinks_all:
            ok_tp, _, fl_tp = viscous_dissipation_from_areas_q(n_v, edges, b_k, u_tree_probe)
            require_true(ok_tp, "ERR_SPAN_CONN", "spanning tree disconnected")
            for i in sorted_tree:
                mean_q2_tree[i] += q_sq(fl_tp[i])
        tree_sub_lengths = [lengths[i] for i in sorted_tree]
        tree_sub_raw = [q_cbrt_halley(mean_q2_tree[i], iterations=3) for i in sorted_tree]
        tree_sub_areas = normalize_areas_to_volume_q(tree_sub_lengths, tree_sub_raw, vol_budget)
        u_opt_tree = [Fraction(0, 1) for _ in edges]
        for sub_i, ei in enumerate(sorted_tree):
            u_opt_tree[ei] = tree_sub_areas[sub_i]

        first_tree_edge = sorted_tree[0]
        u_tree_cut = list(u_opt_tree)
        u_tree_cut[first_tree_edge] = Fraction(0, 1)
        if any(not viscous_dissipation_from_areas_q(n_v, edges, b_k, u_tree_cut)[0] for b_k in sinks_all):
            tree_bridge_outages += 1

        # Katifori multi-sink adaptive loop venation at matched volume V
        u_kat = list(u_unif_loop)
        last_step_delta = Fraction(0, 1)
        for _ in range(kat_iters):
            mean_q2 = [Fraction(0, 1) for _ in edges]
            for b_k in sinks_all:
                ok_k, _, fl_k = viscous_dissipation_from_areas_q(n_v, edges, b_k, u_kat)
                require_true(ok_k, "ERR_KAT_CONN", "katifori loop disconnected")
                for i in range(len(edges)):
                    mean_q2[i] += q_sq(fl_k[i])
            raw_kat = [
                q_cbrt_halley(mq + Fraction(1, 1000000), iterations=3)
                for mq in mean_q2
            ]
            nxt_kat = normalize_areas_to_volume_q(lengths, raw_kat, vol_budget)
            last_step_delta = max(abs(nxt_kat[i] - u_kat[i]) for i in range(len(edges)))
            u_kat = nxt_kat
        if last_step_delta > max_katifori_step_delta:
            max_katifori_step_delta = last_step_delta

        undamaged_tree_sum = sum(
            (viscous_dissipation_from_areas_q(n_v, edges, b_k, u_opt_tree)[1] for b_k in sinks_all),
            Fraction(0, 1),
        )
        undamaged_loop_sum = sum(
            (viscous_dissipation_from_areas_q(n_v, edges, b_k, u_kat)[1] for b_k in sinks_all),
            Fraction(0, 1),
        )
        if undamaged_loop_sum < undamaged_tree_sum:
            undamaged_multisink_loop_wins += 1

        any_loop_outage = False
        loop_damage_diss_sum = Fraction(0, 1)
        for cut_i in range(len(edges)):
            u_kat_cut = list(u_kat)
            u_kat_cut[cut_i] = Fraction(0, 1)
            for b_k in sinks_all:
                ok_lc, diss_lc, _ = viscous_dissipation_from_areas_q(n_v, edges, b_k, u_kat_cut)
                if not ok_lc:
                    any_loop_outage = True
                else:
                    loop_damage_diss_sum += diss_lc
        if any_loop_outage:
            loop_single_cut_outages += 1

        tree_damage_diss_sum = Fraction(0, 1)
        outage_penalty = penalty_mult * q_div(undamaged_tree_sum, q_int(len(sinks_all)))
        for cut_i in range(len(edges)):
            u_tc = list(u_opt_tree)
            u_tc[cut_i] = Fraction(0, 1)
            for b_k in sinks_all:
                ok_tc, dtc, _ = viscous_dissipation_from_areas_q(n_v, edges, b_k, u_tc)
                if ok_tc:
                    tree_damage_diss_sum += dtc
                else:
                    tree_damage_diss_sum += outage_penalty

        if (not any_loop_outage) and (loop_damage_diss_sum < tree_damage_diss_sum):
            fluctuating_loop_wins += 1

    return {
        "seed_count": seed_count,
        "stationary_single_sink_tree_win_rate_q": q_str(Fraction(stationary_tree_wins, seed_count)),
        "single_edge_cut_tree_outage_rate_q": q_str(Fraction(tree_bridge_outages, seed_count)),
        "single_edge_cut_loop_outage_rate_q": q_str(Fraction(loop_single_cut_outages, seed_count)),
        "undamaged_multisink_loop_beats_opt_tree_rate_q": q_str(Fraction(undamaged_multisink_loop_wins, seed_count)),
        "fluctuating_damaged_loop_win_rate_q": q_str(Fraction(fluctuating_loop_wins, seed_count)),
        "katifori_max_final_step_linf_delta_q": q_str(max_katifori_step_delta),
    }


# ---------------------------------------------------------------------------
# Suite T4: 15-Seed DEC & Dynamic Simple-Cycle Holonomy Bifurcation (N0)
# ---------------------------------------------------------------------------

def build_dec_2complex(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    oriented_faces: Sequence[Sequence[tuple[int, int]]],
) -> tuple[list[list[int]], list[list[int]]]:
    """Build coboundary matrices d_0 (|E| x |V|) and d_1 (|F| x |E|) and verify closed faces."""
    validate_graph_edges(n_vertices, edges)
    d0 = [[0 for _ in range(n_vertices)] for _ in edges]
    for e_idx, (u, v, _) in enumerate(edges):
        d0[e_idx][u] = -1
        d0[e_idx][v] = 1

    d1 = [[0 for _ in edges] for _ in oriented_faces]
    for f_idx, boundary_spec in enumerate(oriented_faces):
        require_true(len(boundary_spec) >= 3, "R5_DEC_FACE_BOUNDARY_NOT_CLOSED", "face needs >= 3 edges")
        vertex_balance = [0 for _ in range(n_vertices)]
        for e_idx, sign in boundary_spec:
            require_exact_int(e_idx, "ERR_FACE_EIDX")
            require_exact_int(sign, "ERR_FACE_SIGN")
            require_true(0 <= e_idx < len(edges) and sign in (-1, 1), "ERR_FACE_SPEC", "bad face edge")
            d1[f_idx][e_idx] += sign
            u, v, _ = edges[e_idx]
            if sign == 1:
                vertex_balance[u] -= 1
                vertex_balance[v] += 1
            else:
                vertex_balance[v] -= 1
                vertex_balance[u] += 1
        if any(vb != 0 for vb in vertex_balance):
            raise ProbeError(
                "R5_DEC_FACE_BOUNDARY_NOT_CLOSED",
                f"face {f_idx} boundary has non-zero 0-boundary (d_1 d_0 != 0)",
            )
    return d0, d1


def apply_int_mat_q(mat: Sequence[Sequence[int]], vec: Sequence[Fraction]) -> list[Fraction]:
    out: list[Fraction] = []
    for row in mat:
        acc = Fraction(0, 1)
        for coeff, val in zip(row, vec):
            if coeff != 0:
                acc += q_int(coeff) * val
        out.append(acc)
    return out


def compute_rho_star_exact_q(
    n_vertices: int,
    edges: Sequence[EdgeSpec],
    beta: Sequence[Fraction],
) -> tuple[Fraction, tuple[int, ...]]:
    """Compute rho*(beta) = max_{simple cycles gamma} |oint_gamma beta| / L(gamma) by exact DFS."""
    validate_graph_edges(n_vertices, edges)
    require_true(len(beta) == len(edges), "ERR_BETA_LEN", "beta length mismatch")
    adj: list[list[tuple[int, int, int, Fraction]]] = [[] for _ in range(n_vertices)]
    for e_idx, (u, v, length) in enumerate(edges):
        adj[u].append((v, e_idx, 1, length))
        adj[v].append((u, e_idx, -1, length))

    best_rho = Fraction(0, 1)
    best_cycle_edges: tuple[int, ...] = ()
    for start in range(n_vertices):
        stack: list[tuple[int, list[int], list[int], Fraction, Fraction, int]] = [
            (start, [start], [], Fraction(0, 1), Fraction(0, 1), -1)
        ]
        while stack:
            cur, vpath, epath, hol, perim, prev_edge = stack.pop()
            for nxt, e_idx, sgn, length in adj[cur]:
                if e_idx == prev_edge or nxt < start:
                    continue
                if nxt == start and len(vpath) >= 3:
                    cyc_hol = abs(hol + q_int(sgn) * beta[e_idx])
                    cyc_len = perim + length
                    rho = q_div(cyc_hol, cyc_len)
                    cand_edges = tuple(epath + [e_idx])
                    if rho > best_rho:
                        best_rho = rho
                        best_cycle_edges = cand_edges
                elif nxt not in vpath:
                    stack.append((
                        nxt,
                        vpath + [nxt],
                        epath + [e_idx],
                        hol + q_int(sgn) * beta[e_idx],
                        perim + length,
                        e_idx,
                    ))
    return best_rho, best_cycle_edges


def run_t4_dec_burgers_curl_obstruction(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    radix_scale = require_exact_int(anc["al_kashi_radix_scale"], "ERR_ANC")
    floor_num = require_exact_int(anc["al_kashi_conductance_floor_num"], "ERR_ANC")

    faces_3x3 = [
        [(0, 1), (7, 1), (2, -1), (6, -1)],
        [(1, 1), (8, 1), (3, -1), (7, -1)],
        [(2, 1), (10, 1), (4, -1), (9, -1)],
        [(3, 1), (11, 1), (5, -1), (10, -1)],
    ]
    outer_loop = [(0, 1), (1, 1), (8, 1), (11, 1), (5, -1), (4, -1), (9, -1), (6, -1)]

    max_d1_d0_res = Fraction(0, 1)
    max_cocycle_drift = Fraction(0, 1)
    max_exact_drive_flow = Fraction(0, 1)
    lyapunov_all_seeds_ok = True
    max_subcritical_unfloored_quench = Fraction(0, 1)
    max_crit_isolated_res = Fraction(0, 1)
    min_supercritical_vortex_floor = Fraction(1000000, 1)

    # Multi-topology 15-seed sweep: even seeds test randomized-length/asymmetric-D 3x3 planar 2-complex;
    # odd seeds ALSO test non-planar K_{3,3} conformal cycle decomposition!
    for offset in range(seed_count):
        rng = random.Random(seed_start + 2000 + offset)
        edges_3x3: list[EdgeSpec] = [
            (0, 1, Fraction(rng.randint(2, 4), 2)),
            (1, 2, Fraction(rng.randint(2, 4), 2)),
            (3, 4, Fraction(rng.randint(2, 4), 2)),
            (4, 5, Fraction(rng.randint(2, 4), 2)),
            (6, 7, Fraction(rng.randint(2, 4), 2)),
            (7, 8, Fraction(rng.randint(2, 4), 2)),
            (0, 3, Fraction(rng.randint(2, 4), 2)),
            (1, 4, Fraction(rng.randint(2, 4), 2)),
            (2, 5, Fraction(rng.randint(2, 4), 2)),
            (3, 6, Fraction(rng.randint(2, 4), 2)),
            (4, 7, Fraction(rng.randint(2, 4), 2)),
            (5, 8, Fraction(rng.randint(2, 4), 2)),
        ]
        d0, d1 = build_dec_2complex(9, edges_3x3, faces_3x3)

        p_0form = [Fraction(rng.randint(-50, 50), rng.randint(1, 7)) for _ in range(9)]
        phi_gauge = [Fraction(rng.randint(-40, 40), rng.randint(1, 5)) for _ in range(9)]
        b_int = rng.randint(1, 3)
        beta_burgers = [q_int(b_int)] + [Fraction(0, 1) for _ in range(11)]
        b_charge = apply_int_mat_q(d1, beta_burgers)

        for val in apply_int_mat_q(d1, apply_int_mat_q(d0, p_0form)):
            if abs(val) > max_d1_d0_res:
                max_d1_d0_res = abs(val)

        deformed_beta = [b_e + g_e for b_e, g_e in zip(beta_burgers, apply_int_mat_q(d0, phi_gauge))]
        for c_new, c_orig in zip(apply_int_mat_q(d1, deformed_beta), b_charge):
            if abs(c_new - c_orig) > max_cocycle_drift:
                max_cocycle_drift = abs(c_new - c_orig)

        hol = sum((q_int(sgn) * deformed_beta[ei] for ei, sgn in outer_loop), Fraction(0, 1))
        require_true(hol == q_int(b_int), "ERR_OUTER_BURGERS_CIRCUIT_DRIFT", q_str(hol))

        # Exact gradient drive -> Q == 0 identically
        init_d_seed = [Fraction(rng.randint(1, 5), 2) for _ in edges_3x3]
        zero_9 = [Fraction(0, 1) for _ in range(9)]
        res_ex = physarum_solve_exact_q(
            9, edges_3x3, zero_9, init_d_seed, Fraction(1, 2), 6, radix_scale, floor_num, forcing_beta=apply_int_mat_q(d0, phi_gauge)
        )
        ex_f = max(abs(x) for x in res_ex["flows"])
        if ex_f > max_exact_drive_flow:
            max_exact_drive_flow = ex_f

        # Select graph for dynamical bifurcation on this seed: alternate 3x3 planar and non-planar K_{3,3}
        if offset % 2 == 0:
            dyn_n = 9
            dyn_edges = edges_3x3
            dyn_init_d = init_d_seed
        else:
            dyn_n = 6
            dyn_edges = [
                (u, 3 + v, Fraction(rng.randint(2, 4), 2))
                for u in range(3)
                for v in range(3)
            ]
            dyn_init_d = [Fraction(rng.randint(1, 6), 2) for _ in dyn_edges]
        dyn_zero = [Fraction(0, 1) for _ in range(dyn_n)]

        # Calibrate unit-edge beta via exact DFS cycle enumeration so subcritical has rho* = 1/4 < 1
        unit_beta = [Fraction(1, 1)] + [Fraction(0, 1) for _ in range(len(dyn_edges) - 1)]
        rho_unit, star_cyc = compute_rho_star_exact_q(dyn_n, dyn_edges, unit_beta)
        require_true(rho_unit > Fraction(0, 1) and len(star_cyc) >= 3, "ERR_RHO_UNIT_ZERO", "expected cycle")

        # (b) Subcritical rho* = 1/4 < 1 (10^12 radix with 10^-12 floor -> 0 floor clamping over 20 steps!)
        scale_sub = q_div(Fraction(1, 4), rho_unit)
        beta_sub = [scale_sub * b_e for b_e in unit_beta]
        rho_sub_actual, _ = compute_rho_star_exact_q(dyn_n, dyn_edges, beta_sub)
        require_true(rho_sub_actual == Fraction(1, 4), "ERR_RHO_SUB_CAL", q_str(rho_sub_actual))

        hi_radix = 1000000000000
        cur_d_sub = list(dyn_init_d)
        for _ in range(20):
            _, q_st, _ = solve_kirchhoff_exact_q(dyn_n, dyn_edges, dyn_zero, cur_d_sub, forcing_beta=beta_sub)
            lhs = sum((e[2] * abs(qf) for e, qf in zip(dyn_edges, q_st)), Fraction(0, 1))
            rhs = rho_sub_actual * sum((e[2] * df for e, df in zip(dyn_edges, cur_d_sub)), Fraction(0, 1))
            if lhs > rhs:
                lyapunov_all_seeds_ok = False
            cur_d_sub = [
                q_round_fixed_radix(Fraction(1, 2) * d_old + Fraction(1, 2) * abs(qf), hi_radix, 1)
                for d_old, qf in zip(cur_d_sub, q_st)
            ]
        # Strictly > 10^-9 ensures > 1,000x clearance above the 10^-12 radix floor:
        require_true(min(cur_d_sub) > Fraction(1, 1000000000), "ERR_SUBCRIT_FLOOR_HIT", "conductance fell below 1e-9 safety margin above 1e-12 floor")
        _, q_sub_end, _ = solve_kirchhoff_exact_q(dyn_n, dyn_edges, dyn_zero, cur_d_sub, forcing_beta=beta_sub)
        sub_end_max = max(abs(qf) for qf in q_sub_end)
        if sub_end_max > max_subcritical_unfloored_quench:
            max_subcritical_unfloored_quench = sub_end_max

        # (c) Critical rho* = 1 on randomized-length isolated 4-cycle with uniform D(0) = c_seed
        cyc4_edges: list[EdgeSpec] = [
            (0, 1, Fraction(rng.randint(2, 5), 2)),
            (1, 2, Fraction(rng.randint(2, 5), 2)),
            (2, 3, Fraction(rng.randint(2, 5), 2)),
            (3, 0, Fraction(rng.randint(2, 5), 2)),
        ]
        perim4 = sum((e[2] for e in cyc4_edges), Fraction(0, 1))
        c_seed = Fraction(rng.randint(1, 4), 2)
        beta_crit4 = [perim4, Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
        rho_c4, _ = compute_rho_star_exact_q(4, cyc4_edges, beta_crit4)
        require_true(rho_c4 == Fraction(1, 1), "ERR_CRIT_RHO", q_str(rho_c4))
        res_c4 = physarum_solve_exact_q(
            4,
            cyc4_edges,
            [Fraction(0, 1) for _ in range(4)],
            [c_seed for _ in range(4)],
            Fraction(1, 2),
            15,
            radix_scale=None,
            forcing_beta=beta_crit4,
        )
        c4_res = max(abs(abs(qf) - c_seed) for qf in res_c4["flows"])
        if c4_res > max_crit_isolated_res:
            max_crit_isolated_res = c4_res

        # (d) Supercritical rho* = 5/4 > 1 on dyn_edges -> cycle amplification!
        scale_sup = q_div(Fraction(5, 4), rho_unit)
        beta_sup = [scale_sup * b_e for b_e in unit_beta]
        rho_sup_actual, sup_cyc = compute_rho_star_exact_q(dyn_n, dyn_edges, beta_sup)
        require_true(rho_sup_actual == Fraction(5, 4), "ERR_SUP_RHO", q_str(rho_sup_actual))
        res_sup = physarum_solve_exact_q(
            dyn_n, dyn_edges, dyn_zero, dyn_init_d, Fraction(1, 2), 20, radix_scale, floor_num, forcing_beta=beta_sup
        )
        sup_floor = min(abs(res_sup["flows"][ei]) for ei in sup_cyc)
        if sup_floor < min_supercritical_vortex_floor:
            min_supercritical_vortex_floor = sup_floor

    # Explicit boundary checks from R1 audit (P1-1 & P1-3):
    # 1. On 3x3 unit lattice at critical b=4 (rho*=1), adjacent unforced plaquettes leak current so max|Q| < 1:
    unit_3x3 = [
        (0, 1, Fraction(1, 1)), (1, 2, Fraction(1, 1)), (3, 4, Fraction(1, 1)), (4, 5, Fraction(1, 1)),
        (6, 7, Fraction(1, 1)), (7, 8, Fraction(1, 1)), (0, 3, Fraction(1, 1)), (1, 4, Fraction(1, 1)),
        (2, 5, Fraction(1, 1)), (3, 6, Fraction(1, 1)), (4, 7, Fraction(1, 1)), (5, 8, Fraction(1, 1)),
    ]
    res_3x3_b4 = physarum_solve_exact_q(
        9,
        unit_3x3,
        [Fraction(0, 1) for _ in range(9)],
        [Fraction(1, 1) for _ in range(12)],
        Fraction(1, 2),
        40,
        radix_scale,
        floor_num,
        forcing_beta=[Fraction(4, 1)] + [Fraction(0, 1) for _ in range(11)],
    )
    lattice_3x3_b4_max_flow = max(abs(qf) for qf in res_3x3_b4["flows"])

    # 2. Disjoint 2-cycle network (Cycle A: b=5, rho*=5/4; Cycle B: b=0, coupled by 0-flow bridge):
    # Total mass sum L_e D_e contracts transiently at step 1 (exact 9 -> 7) before growing past > 20 at step 16!
    disj_edges: list[EdgeSpec] = [
        (0, 1, Fraction(1, 1)), (1, 2, Fraction(1, 1)), (2, 3, Fraction(1, 1)), (3, 0, Fraction(1, 1)),
        (4, 5, Fraction(1, 1)), (5, 6, Fraction(1, 1)), (6, 7, Fraction(1, 1)), (7, 4, Fraction(1, 1)),
        (0, 4, Fraction(1, 1)),
    ]
    disj_beta = [Fraction(5, 1)] + [Fraction(0, 1) for _ in range(8)]
    disj_zero = [Fraction(0, 1) for _ in range(8)]
    d_disj_0 = [Fraction(1, 1) for _ in disj_edges]
    mass_0 = sum(d_disj_0, Fraction(0, 1))
    res_disj_1 = physarum_solve_exact_q(8, disj_edges, disj_zero, d_disj_0, Fraction(1, 2), 1, radix_scale=None, forcing_beta=disj_beta)
    mass_1 = sum(res_disj_1["conductances"], Fraction(0, 1))
    res_disj_16 = physarum_solve_exact_q(8, disj_edges, disj_zero, d_disj_0, Fraction(1, 2), 16, radix_scale=1000000000, floor_num=1, forcing_beta=disj_beta)
    mass_16 = sum(res_disj_16["conductances"], Fraction(0, 1))
    cyc_a_prod_16 = res_disj_16["conductances"][0] * res_disj_16["conductances"][1] * res_disj_16["conductances"][2] * res_disj_16["conductances"][3]
    transient_drop_then_growth = (
        (mass_0 == Fraction(9, 1))
        and (mass_1 == Fraction(7, 1))
        and (mass_16 > Fraction(20, 1))
        and (cyc_a_prod_16 > Fraction(1, 1))
    )

    return {
        "seed_count": seed_count,
        "max_dec_d1_d0_residual_q": q_str(max_d1_d0_res),
        "max_burgers_cocycle_gauge_drift_q": q_str(max_cocycle_drift),
        "exact_gradient_sourceless_max_flow_q": q_str(max_exact_drive_flow),
        "subcritical_lyapunov_lhs_le_rhs": lyapunov_all_seeds_ok,
        "subcritical_unfloored_quenched_max_flow_q": q_str(max_subcritical_unfloored_quench),
        "critical_b4_stationary_residual_q": q_str(max_crit_isolated_res),
        "critical_b4_lattice3x3_max_flow_q": q_str(lattice_3x3_b4_max_flow),
        "supercritical_vortex_loop_floor_q": q_str(min_supercritical_vortex_floor),
        "disjoint_cycle_mass_step0_q": q_str(mass_0),
        "disjoint_cycle_mass_step1_q": q_str(mass_1),
        "disjoint_cycle_mass_step16_q": q_str(mass_16),
        "disjoint_cycle_transient_mass_drop_then_amp": transient_drop_then_growth,
    }


# ---------------------------------------------------------------------------
# Suite T5: 15-Seed Al-Kashi Conductance Quantization vs Galactic Bit Blowup
# ---------------------------------------------------------------------------

def run_t5_bayt_al_kashi_vs_galactic_bitwidth(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    unrounded_steps = require_exact_int(anc["unrounded_wheatstone_steps"], "ERR_ANC")
    num_steps = require_exact_int(anc["physarum_steps"], "ERR_ANC")
    radix_scale = require_exact_int(anc["al_kashi_radix_scale"], "ERR_ANC")
    floor_num = require_exact_int(anc["al_kashi_conductance_floor_num"], "ERR_ANC")
    decoy_mult = require_exact_int(anc["adversarial_decoy_init_mult"], "ERR_ANC")

    # Canonical 4-node Wheatstone bit trace (kept for reproducible bit-sequence inspection)
    canon_edges: list[EdgeSpec] = [
        (0, 1, Fraction(1, 1)),
        (1, 2, Fraction(1, 1)),
        (2, 3, Fraction(1, 1)),
        (0, 2, Fraction(4, 1)),
        (1, 3, Fraction(4, 1)),
        (0, 3, Fraction(7, 1)),
    ]
    canon_b = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1)]
    res_canon_unrounded = physarum_solve_exact_q(
        4, canon_edges, canon_b, [Fraction(1, 1) for _ in canon_edges], Fraction(1, 2), unrounded_steps, radix_scale=None
    )
    canon_bit_trace: list[int] = res_canon_unrounded["den_bit_trace"]

    min_unrounded_bits = canon_bit_trace[-1]
    max_kashi_cond_bits = 0
    max_kashi_flow_cramer_bits = 0
    max_kashi_rel_err = Fraction(0, 1)
    coarse_cond_worse_count = 0
    min_potential_rounding_leak = Fraction(1000, 1)

    for offset in range(seed_count):
        rng = random.Random(seed_start + 2500 + offset)
        # Alternate 4-node (6 unrounded steps) and 5-node (5 unrounded steps -> >800 bits) networks
        if offset % 2 == 0:
            n_v = 4
            unr_steps_seed = unrounded_steps
            l01 = Fraction(rng.randint(2, 5), 2)
            l12 = Fraction(rng.randint(2, 5), 2)
            l23 = Fraction(rng.randint(2, 5), 2)
            edges: list[EdgeSpec] = [
                (0, 1, l01),
                (1, 2, l12),
                (2, 3, l23),
                (0, 2, l01 + l12 + Fraction(rng.randint(3, 7), 2)),
                (1, 3, l12 + l23 + Fraction(rng.randint(3, 7), 2)),
                (0, 3, l01 + l12 + l23 + Fraction(rng.randint(5, 9), 2)),
            ]
            amt = q_int(rng.randint(1, 3))
            b = [amt, Fraction(0, 1), Fraction(0, 1), -amt]
        else:
            n_v = 5
            unr_steps_seed = unrounded_steps - 1
            l01 = Fraction(rng.randint(2, 4), 2)
            l12 = Fraction(rng.randint(2, 4), 2)
            l24 = Fraction(rng.randint(2, 4), 2)
            edges = [
                (0, 1, l01),
                (1, 2, l12),
                (2, 4, l24),
                (0, 3, l01 + l12 + Fraction(rng.randint(3, 6), 2)),
                (3, 4, l24 + Fraction(rng.randint(3, 6), 2)),
                (1, 3, Fraction(rng.randint(3, 6), 2)),
                (0, 4, l01 + l12 + l24 + Fraction(rng.randint(6, 10), 2)),
            ]
            amt = q_int(rng.randint(1, 3))
            b = [amt, Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), -amt]

        oracle = exact_transshipment_oracle_with_dual_q(n_v, edges, b)
        opt_cost: Fraction = oracle["opt_cost"]

        res_unr = physarum_solve_exact_q(
            n_v, edges, b, [Fraction(1, 1) for _ in edges], Fraction(1, 2), unr_steps_seed, radix_scale=None
        )
        unr_bits = res_unr["den_bit_trace"][-1]
        if unr_bits < min_unrounded_bits:
            min_unrounded_bits = unr_bits

        init_adv = [
            Fraction(1, 1) if idx < 3 else q_int(1 + decoy_mult)
            for idx in range(len(edges))
        ]
        res_kashi = physarum_solve_exact_q(
            n_v, edges, b, init_adv, Fraction(1, 2), num_steps, radix_scale=radix_scale, floor_num=floor_num
        )
        c_bits = max(res_kashi["den_bit_trace"])
        f_bits = res_kashi["final_flow_max_den_bits"]
        if c_bits > max_kashi_cond_bits:
            max_kashi_cond_bits = c_bits
        if f_bits > max_kashi_flow_cramer_bits:
            max_kashi_flow_cramer_bits = f_bits
        rel_err = q_div(res_kashi["l1_cost"] - opt_cost, opt_cost)
        if rel_err > max_kashi_rel_err:
            max_kashi_rel_err = rel_err

        # Contrast 1: Overly coarse conductance radix (scale=10, floor=1 -> floor 1/10) degrades LP cost accuracy!
        res_coarse_d = physarum_solve_exact_q(
            n_v, edges, b, init_adv, Fraction(1, 2), num_steps, radix_scale=10, floor_num=1
        )
        coarse_rel_err = q_div(res_coarse_d["l1_cost"] - opt_cost, opt_cost)
        if coarse_rel_err > rel_err:
            coarse_cond_worse_count += 1

        # Contrast 2: Coarse potential quantization (rounding solved potentials p to 1/50 without exact re-solve) leaks mass!
        d_stiff = [Fraction(5, 1) if idx < 3 else Fraction(1, 1) for idx in range(len(edges))]
        p_exact, _, _ = solve_kirchhoff_exact_q(n_v, edges, b, d_stiff)
        p_rounded = [q_bracket_signed(pv, 50) for pv in p_exact]
        net_rounded = [Fraction(0, 1) for _ in range(n_v)]
        for idx, (u, v, length) in enumerate(edges):
            q_approx = q_div(d_stiff[idx], length) * (p_rounded[u] - p_rounded[v])
            net_rounded[u] += q_approx
            net_rounded[v] -= q_approx
        leak = max(abs(net_rounded[v] - b[v]) for v in range(n_v))
        if leak < min_potential_rounding_leak:
            min_potential_rounding_leak = leak

    return {
        "seed_count": seed_count,
        "unrounded_wheatstone_bit_trace": canon_bit_trace,
        "min_unrounded_den_bits": min_unrounded_bits,
        "al_kashi_conductance_max_den_bits": max_kashi_cond_bits,
        "al_kashi_flow_cramer_max_den_bits": max_kashi_flow_cramer_bits,
        "al_kashi_max_rel_cost_excess_q": q_str(max_kashi_rel_err),
        "coarse_radix10_worse_than_alkashi_rate_q": q_str(Fraction(coarse_cond_worse_count, seed_count)),
        "min_coarse_potential_rounding_leak_q": q_str(min_potential_rounding_leak),
    }


# ---------------------------------------------------------------------------
# Suite T6: R8 Morphogenesis Basin Regeneration & Ectopic Pinch Wall
# ---------------------------------------------------------------------------

def bioelectric_ring_rhs_exact_q(
    state_u: Sequence[Fraction],
    gap_gain: Fraction,
    voltage_gated: bool,
    reaction_gain: Fraction,
) -> list[Fraction]:
    if gap_gain <= Fraction(0, 1):
        raise ProbeError("R5_R8_NON_POSITIVE_GAP_GAIN", "gap conductance gain must be > 0")
    n = len(state_u)
    lap = [Fraction(0, 1) for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        du = state_u[i] - state_u[j]
        if voltage_gated:
            g = q_div(gap_gain, Fraction(1, 1) + q_int_pow(du, 6))
        else:
            g = gap_gain
        flux = g * du
        lap[i] += flux
        lap[j] -= flux
    return [
        -lap[i] + reaction_gain * state_u[i] * (Fraction(1, 1) - q_sq(state_u[i]))
        for i in range(n)
    ]


def step_bioelectric_ring_q(
    state_u: Sequence[Fraction],
    dt: Fraction,
    gap_gain: Fraction,
    voltage_gated: bool,
    reaction_gain: Fraction,
    radix_scale: int = 1000000,
) -> list[Fraction]:
    rhs = bioelectric_ring_rhs_exact_q(state_u, gap_gain, voltage_gated, reaction_gain)
    return [q_bracket_signed(ui + dt * fi, radix_scale) for ui, fi in zip(state_u, rhs)]


def solve_r8_analytical_compartment_equilibrium_q(
    gap_gain: Fraction,
    reaction_gain: Fraction,
) -> tuple[list[Fraction], Fraction]:
    """Solve exact 3-DOF antisymmetric 6+6 ring ODE equilibrium F(u*) - L_g(u*) = 0 at 10^9 precision."""
    # Symmetry: u[0]=u[5]=a, u[1]=u[4]=b, u[2]=u[3]=c, and u[6+k] = -u[k] (zero call to step_bioelectric_ring_q!).
    a = Fraction(97, 100)
    b = Fraction(985, 1000)
    c = Fraction(991, 1000)
    damp = Fraction(1, 16)
    hi_scale = 1000000000
    for _ in range(220):
        u_vec = [a, b, c, c, b, a, -a, -b, -c, -c, -b, -a]
        rhs = bioelectric_ring_rhs_exact_q(u_vec, gap_gain, True, reaction_gain)
        a = q_bracket_signed(a + damp * rhs[0], hi_scale)
        b = q_bracket_signed(b + damp * rhs[1], hi_scale)
        c = q_bracket_signed(c + damp * rhs[2], hi_scale)
    u_star = [a, b, c, c, b, a, -a, -b, -c, -c, -b, -a]
    ode_res = max(abs(x) for x in bioelectric_ring_rhs_exact_q(u_star, gap_gain, True, reaction_gain))
    require_true(ode_res <= Fraction(1, 10000000), "ERR_R8_EQ_NOT_CONVERGED", q_str(ode_res))
    return u_star, ode_res


def run_t6_r8_morphogenesis_lesion_repair(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")

    dt = Fraction(1, 16)
    gap_gain = Fraction(3, 1)
    r_gain = Fraction(1, 1)
    u_star, eq_ode_res = solve_r8_analytical_compartment_equilibrium_q(gap_gain, r_gain)

    regen_wins = 0
    core_half_inv_wins = 0
    subborder_half_inv_wins = 0
    linear_wins = 0
    ungated_react_wins = 0
    ectopic_trapped_count = 0
    max_regen_err = Fraction(0, 1)
    min_ectopic_err = Fraction(100, 1)
    min_border_err = Fraction(100, 1)

    for offset in range(seed_count):
        rng = random.Random(seed_start + offset)
        core_start = rng.choice([2, 8])
        # Core interior lesions buffered by >=2 cells from border across [-1/2, +1/2] (up to 50% opposite sign!)
        u_gated = list(u_star)
        for k in range(2):
            u_gated[core_start + k] = Fraction(rng.randint(-5, 5), 10)
        u_lin = list(u_gated)
        u_ungated_r = list(u_gated)

        for _ in range(120):
            u_gated = step_bioelectric_ring_q(u_gated, dt, gap_gain, True, r_gain)
            u_lin = step_bioelectric_ring_q(u_lin, dt, gap_gain, False, Fraction(0, 1))
            u_ungated_r = step_bioelectric_ring_q(u_ungated_r, dt, gap_gain, False, r_gain)

        err_g = max(abs(u_gated[i] - u_star[i]) for i in range(12))
        err_l = max(abs(u_lin[i] - u_star[i]) for i in range(12))
        err_ur = max(abs(u_ungated_r[i] - u_star[i]) for i in range(12))
        if err_g > max_regen_err:
            max_regen_err = err_g
        if err_g <= Fraction(1, 25):
            regen_wins += 1
        if err_l <= Fraction(1, 5):
            linear_wins += 1
        if err_ur <= Fraction(1, 5):
            ungated_react_wins += 1

        # Deterministic worst-case -1/2/+1/2 core inversion vs sub-border [1,2,3,7,8,9] sandwich transition!
        half_opp = -Fraction(1, 2) if core_start < 6 else Fraction(1, 2)
        u_core_half = list(u_star)
        u_core_half[core_start] = half_opp
        u_core_half[core_start + 1] = half_opp
        for _ in range(120):
            u_core_half = step_bioelectric_ring_q(u_core_half, dt, gap_gain, True, r_gain)
        if max(abs(u_core_half[i] - u_star[i]) for i in range(12)) <= Fraction(1, 25):
            core_half_inv_wins += 1

        start = rng.choice([1, 2, 3, 7, 8, 9])
        u_sub_half = list(u_star)
        sub_opp = -Fraction(1, 2) if start < 6 else Fraction(1, 2)
        u_sub_half[start] = sub_opp
        u_sub_half[start + 1] = sub_opp
        for _ in range(120):
            u_sub_half = step_bioelectric_ring_q(u_sub_half, dt, gap_gain, True, r_gain)
        if max(abs(u_sub_half[i] - u_star[i]) for i in range(12)) <= Fraction(1, 25):
            subborder_half_inv_wins += 1

        # Sharpness Wall A: Full opposite-sign ectopic inversion (-1 on +1 interior or +1 on -1 interior)
        # g(2) = 3 / (1 + 64) = 3/65 << r_gain = 1 pinches off gap junctions and traps ectopic islands!
        u_ect = list(u_star)
        inv_sign = -Fraction(1, 1) if start < 6 else Fraction(1, 1)
        u_ect[start] = inv_sign
        u_ect[start + 1] = inv_sign
        for _ in range(120):
            u_ect = step_bioelectric_ring_q(u_ect, dt, gap_gain, True, r_gain)
        err_ect = max(abs(u_ect[i] - u_star[i]) for i in range(12))
        if err_ect < min_ectopic_err:
            min_ectopic_err = err_ect
        if err_ect >= Fraction(9, 5):
            ectopic_trapped_count += 1

        # Sharpness Wall B: Compartment-border ablation (start in {4, 5}) shifts organ boundary
        b_start = 4 if (offset % 2 == 0) else 5
        u_brd = list(u_star)
        u_brd[b_start] = -Fraction(1, 1)
        u_brd[(b_start + 1) % 12] = -Fraction(1, 1)
        for _ in range(120):
            u_brd = step_bioelectric_ring_q(u_brd, dt, gap_gain, True, r_gain)
        err_brd = max(abs(u_brd[i] - u_star[i]) for i in range(12))
        if err_brd < min_border_err:
            min_border_err = err_brd

    return {
        "seed_count": seed_count,
        "analytical_eq_ode_linf_residual_q": q_str(eq_ode_res),
        "lesion_regen_win_rate_q": q_str(Fraction(regen_wins, seed_count)),
        "core_half_inversion_win_rate_q": q_str(Fraction(core_half_inv_wins, seed_count)),
        "subborder_half_inversion_win_rate_q": q_str(Fraction(subborder_half_inv_wins, seed_count)),
        "linear_diffusion_win_rate_q": q_str(Fraction(linear_wins, seed_count)),
        "ungated_reaction_diffusion_win_rate_q": q_str(Fraction(ungated_react_wins, seed_count)),
        "max_lesion_regen_linf_err_q": q_str(max_regen_err),
        "ectopic_full_inversion_trapped_rate_q": q_str(Fraction(ectopic_trapped_count, seed_count)),
        "min_ectopic_full_inversion_linf_err_q": q_str(min_ectopic_err),
        "min_border_lesion_shift_linf_err_q": q_str(min_border_err),
    }


# ---------------------------------------------------------------------------
# Suite T7: R9 Unitary vs Damped Cayley & Exact RREF SSH Compatibility R
# ---------------------------------------------------------------------------

def _solve_cayley_resolvent_q(gen_m: Sequence[Sequence[Fraction]], dt: Fraction) -> list[list[Fraction]]:
    """Compute (I - (dt/2) M)^(-1) (I + (dt/2) M) over exact Q via Gauss-Jordan elimination."""
    n = len(gen_m)
    require_true(n >= 2 and all(len(r) == n for r in gen_m), "ERR_MAT_DIM", "square matrix required")
    half_dt = Fraction(1, 2) * dt
    aug = [[Fraction(0, 1) for _ in range(2 * n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            ident = Fraction(1, 1) if i == j else Fraction(0, 1)
            aug[i][j] = ident - half_dt * gen_m[i][j]
            aug[i][n + j] = ident + half_dt * gen_m[i][j]
    for col in range(n):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, n):
            if abs(aug[r][col]) > best:
                best = abs(aug[r][col])
                piv = r
        require_true(best > Fraction(0, 1), "ERR_SINGULAR_CAYLEY_LHS", str(col))
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, 2 * n):
            aug[col][c] = q_div(aug[col][c], pv)
        for r in range(n):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                for c in range(col, 2 * n):
                    aug[r][c] -= fac * aug[col][c]
    return [row[n:] for row in aug]


def cayley_wave_scattering_matrix_q(gen_a: Sequence[Sequence[Fraction]], dt: Fraction) -> list[list[Fraction]]:
    """Construct lossless unitary S = (I - (dt/2) A)^(-1) (I + (dt/2) A); enforces A = -A^T."""
    n = len(gen_a)
    require_true(n >= 2 and all(len(r) == n for r in gen_a), "ERR_MAT_DIM", "square matrix required")
    for i in range(n):
        for j in range(n):
            if gen_a[i][j] + gen_a[j][i] != Fraction(0, 1):
                raise ProbeError("R5_R9_NON_SKEW_WAVE_GENERATOR", f"A[{i},{j}] + A[{j},{i}] != 0")
    return _solve_cayley_resolvent_q(gen_a, dt)


def build_ssh_compatibility_and_chiral_q(
    n_sites: int,
    k1: Fraction,
    k2: Fraction,
) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Build open n_sites SSH compatibility block R (n_B x n_A) and full chiral operator H (n_sites x n_sites)."""
    require_exact_int(n_sites, "ERR_SSH_NSITES")
    require_true(n_sites >= 4, "ERR_SSH_NSITES_MIN", "n_sites >= 4")
    if type(k1) is not Fraction or type(k2) is not Fraction or k1 <= Fraction(0, 1) or k2 <= Fraction(0, 1):
        raise ProbeError("R5_R9_NON_POSITIVE_SSH_COUPLING", "SSH couplings must be > 0")
    n_a = (n_sites + 1) // 2
    n_b = n_sites // 2
    r_mat = [[Fraction(0, 1) for _ in range(n_a)] for _ in range(n_b)]
    for m in range(n_b):
        r_mat[m][m] = k1
        if m + 1 < n_a:
            r_mat[m][m + 1] = k2
    h_mat = [[Fraction(0, 1) for _ in range(n_sites)] for _ in range(n_sites)]
    for i in range(n_sites - 1):
        kv = k1 if (i % 2 == 0) else k2
        h_mat[i][i + 1] = kv
        h_mat[i + 1][i] = kv
    return r_mat, h_mat


def _apply_q_mat_vec(mat: Sequence[Sequence[Fraction]], vec: Sequence[Fraction]) -> list[Fraction]:
    return [
        sum((row[j] * vec[j] for j in range(len(vec))), Fraction(0, 1))
        for row in mat
    ]


def run_t7_r9_unitary_wave_and_ssh_phononics(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")

    max_unitarity_res = Fraction(0, 1)
    damped_cayley_loss_count = 0
    ssh_edge_wins = 0
    ssh_swapped_left_wins = 0
    max_trivial_even_nullity = 0

    for offset in range(seed_count):
        rng = random.Random(seed_start + 1500 + offset)
        # General rational couplings k2 > k1 WITHOUT forcing k2/k1 >= 5/2!
        k1 = Fraction(rng.randint(1, 4), 3)
        k2 = k1 + Fraction(rng.randint(1, 5), 3)
        k3 = Fraction(rng.randint(2, 6), 3)

        gen = [[Fraction(0, 1) for _ in range(6)] for _ in range(6)]
        for idx, kv in enumerate((k1, k2, k3)):
            gen[idx][3 + idx] = kv
            gen[3 + idx][idx] = -kv
            if idx + 1 < 3:
                gen[idx + 1][3 + idx] = -kv
                gen[3 + idx][idx + 1] = kv
        dt_w = Fraction(1, 2)
        s_unit = cayley_wave_scattering_matrix_q(gen, dt_w)
        for i in range(6):
            for j in range(6):
                dot_ij = sum((s_unit[r][i] * s_unit[r][j] for r in range(6)), Fraction(0, 1))
                expected_ij = Fraction(1, 1) if i == j else Fraction(0, 1)
                res = abs(dot_ij - expected_ij)
                if res > max_unitarity_res:
                    max_unitarity_res = res

        # Genuine damped Cayley wave propagator M_damp = A - gamma * P_vel (gamma > 0 on velocity DOFs 0..2)
        gamma = Fraction(rng.randint(1, 3), 4)
        gen_damp = [[gen[i][j] for j in range(6)] for i in range(6)]
        for v_i in range(3):
            gen_damp[v_i][v_i] -= gamma
        s_damp = _solve_cayley_resolvent_q(gen_damp, dt_w)

        psi0 = [Fraction(rng.randint(1, 4), 2) for _ in range(3)] + [Fraction(rng.randint(-2, 2), 2) for _ in range(3)]
        e_init = sum((q_sq(v) for v in psi0), Fraction(0, 1))
        psi_u = list(psi0)
        psi_d = list(psi0)
        for _ in range(6):
            psi_u = _apply_q_mat_vec(s_unit, psi_u)
            psi_d = _apply_q_mat_vec(s_damp, psi_d)
        e_unit = sum((q_sq(v) for v in psi_u), Fraction(0, 1))
        e_damp = sum((q_sq(v) for v in psi_d), Fraction(0, 1))
        require_true(e_unit == e_init, "ERR_PARSEVAL_WAVE_DRIFT", f"{q_str(e_unit)} != {q_str(e_init)}")
        if e_damp < e_init:
            damped_cayley_loss_count += 1

        # 1. Open 9-site SSH chain in topological polarization (k2 > k1):
        #    Explicit 4x5 R_odd and 9x9 H_odd solved via exact RREF Gaussian elimination!
        r_odd, h_odd = build_ssh_compatibility_and_chiral_q(9, k1, k2)
        _, ker_r_odd = rref_nullspace_exact_q(r_odd)
        r_odd_t = [[r_odd[row_i][col_i] for row_i in range(len(r_odd))] for col_i in range(len(r_odd[0]))]
        _, ker_rt_odd = rref_nullspace_exact_q(r_odd_t)
        _, ker_h_odd = rref_nullspace_exact_q(h_odd)
        require_true(
            len(ker_r_odd) == 1 and len(ker_rt_odd) == 0 and len(ker_h_odd) == 1,
            "ERR_SSH_ODD_INDEX",
            f"dim_ker_R={len(ker_r_odd)}, dim_ker_RT={len(ker_rt_odd)}",
        )
        psi_edge = ker_h_odd[0]
        h_res = _apply_q_mat_vec(h_odd, psi_edge)
        require_true(all(v == Fraction(0, 1) for v in h_res), "ERR_SSH_ZERO_MODE_RESIDUAL", "H psi != 0")
        require_true(all(psi_edge[2 * m + 1] == Fraction(0, 1) for m in range(4)), "ERR_SSH_CHIRAL_SUPPORT", "B != 0")
        a_mags = [abs(psi_edge[2 * j]) for j in range(5)]
        if all(a_mags[j] > a_mags[j + 1] for j in range(4)) and a_mags[0] > a_mags[4]:
            ssh_edge_wins += 1

        # 2. Inverted / trivial left-boundary dimer ordering (intracell k2 > intercell k1) on 9-site chain:
        _, h_inv = build_ssh_compatibility_and_chiral_q(9, k2, k1)
        _, ker_h_inv = rref_nullspace_exact_q(h_inv)
        psi_inv = ker_h_inv[0]
        inv_mags = [abs(psi_inv[2 * j]) for j in range(5)]
        if all(inv_mags[j] > inv_mags[j + 1] for j in range(4)):
            ssh_swapped_left_wins += 1

        # 3. Open 8-site even trivial dimerized chain (intracell k2 > intercell k1): exact dim ker R_triv == 0!
        r_triv, h_triv = build_ssh_compatibility_and_chiral_q(8, k2, k1)
        _, ker_r_triv = rref_nullspace_exact_q(r_triv)
        _, ker_h_triv = rref_nullspace_exact_q(h_triv)
        nullity_triv = max(len(ker_r_triv), len(ker_h_triv))
        if nullity_triv > max_trivial_even_nullity:
            max_trivial_even_nullity = nullity_triv

    return {
        "seed_count": seed_count,
        "max_cayley_unitarity_residual_q": q_str(max_unitarity_res),
        "damped_cayley_energy_loss_rate_q": q_str(Fraction(damped_cayley_loss_count, seed_count)),
        "ssh_edge_localization_win_rate_q": q_str(Fraction(ssh_edge_wins, seed_count)),
        "ssh_swapped_left_localization_rate_q": q_str(Fraction(ssh_swapped_left_wins, seed_count)),
        "ssh_trivial_even_max_nullity": max_trivial_even_nullity,
    }


# ---------------------------------------------------------------------------
# Suite T8: R10 Germinal-Center DZ+LZ vs Matched N=6 / 36g / 648-Eval Controls
# ---------------------------------------------------------------------------

def validate_antigen_pools_q(antigen_pools: Sequence[Fraction]) -> None:
    require_true(len(antigen_pools) == 3, "ERR_POOL_LEN", "expected 3 epitope pools")
    for c_m in antigen_pools:
        if type(c_m) is not Fraction or c_m <= Fraction(0, 1):
            raise ProbeError("R5_R10_NON_POSITIVE_ANTIGEN_POOL", "antigen pool must be > 0")


def select_light_zone_fdc_depletion_q(
    cands: Sequence[list[int]],
    affinities_list: Sequence[tuple[Fraction, Fraction, Fraction]],
    antigen_pools: Sequence[Fraction],
    n_survivors: int,
) -> list[list[int]]:
    """Decentralized consumable-FDC selection (O(1) local binding to remaining surface antigen, 0 global oracle)."""
    validate_antigen_pools_q(antigen_pools)
    require_true(len(cands) == len(affinities_list) and len(cands) >= n_survivors > 0, "ERR_LZ_CANDS", "bad cands")
    rem = list(antigen_pools)
    avail = list(range(len(cands)))
    chosen: list[list[int]] = []
    half_sat = Fraction(4, 1)
    for _ in range(n_survivors):
        best_i = max(
            avail,
            key=lambda idx: sum((rem[m] * affinities_list[idx][m] for m in range(3)), Fraction(0, 1)),
        )
        chosen.append(list(cands[best_i]))
        avail.remove(best_i)
        for m in range(3):
            rem[m] = q_div(rem[m] * half_sat, half_sat + affinities_list[best_i][m])
    return chosen


def select_nonconsumable_global_oracle_coverage_max_q(
    cands: Sequence[list[int]],
    affinities_list: Sequence[tuple[Fraction, Fraction, Fraction]],
    antigen_pools: Sequence[Fraction],
    n_survivors: int,
) -> list[list[int]]:
    """Centralized global-oracle comparator: greedily maximizes cross-clone repertoire breadth without depletion."""
    validate_antigen_pools_q(antigen_pools)
    require_true(len(cands) == len(affinities_list) and len(cands) >= n_survivors > 0, "ERR_ORACLE_CANDS", "bad cands")
    avail = list(range(len(cands)))
    chosen: list[list[int]] = []
    cov = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    for _ in range(n_survivors):
        best_i = max(
            avail,
            key=lambda idx: (
                min(max(cov[m], affinities_list[idx][m]) for m in range(3)),
                sum((max(cov[m], affinities_list[idx][m]) for m in range(3)), Fraction(0, 1)),
                sum((antigen_pools[m] * affinities_list[idx][m] for m in range(3)), Fraction(0, 1)),
            ),
        )
        chosen.append(list(cands[best_i]))
        avail.remove(best_i)
        cov = [max(cov[m], affinities_list[best_i][m]) for m in range(3)]
    return chosen


def eval_antagonistic_bcr_q(g: Sequence[int]) -> tuple[Fraction, Fraction, Fraction]:
    """3-epitope affinity landscape with 2-locus conserved stem valley & steric CDR3 clash."""
    if g[0] == 1 and g[1] == 1:
        stem = Fraction(3, 1)
    elif g[0] == -1 and g[1] == -1:
        stem = Fraction(1, 1)
    else:
        stem = Fraction(-2, 1)
    pos_counts = [
        (1 if g[2 + 2 * m] == 1 else 0) + (1 if g[3 + 2 * m] == 1 else 0)
        for m in range(3)
    ]
    pockets = [
        Fraction(6, 1) if cnt == 2 else (Fraction(5, 2) if cnt == 1 else Fraction(0, 1))
        for cnt in pos_counts
    ]
    out: list[Fraction] = []
    for m in range(3):
        foreign_bits = sum(pos_counts[k] for k in range(3) if k != m)
        raw = stem + pockets[m] - q_int(3 * foreign_bits)
        out.append(raw if raw > Fraction(0, 1) else Fraction(0, 1))
    return (out[0], out[1], out[2])


def evaluate_repertoire_breadth_q(pop: Sequence[Sequence[int]]) -> tuple[bool, Fraction, tuple[Fraction, Fraction, Fraction]]:
    """Satisfiable N=6 polyclonal repertoire breadth predicate (max breadth = 9 >= 8 across all 3 epitopes)."""
    afs_f = [eval_antagonistic_bcr_q(c) for c in pop]
    ep_max = (
        max(af[0] for af in afs_f),
        max(af[1] for af in afs_f),
        max(af[2] for af in afs_f),
    )
    breadth = min(ep_max)
    all_stems = all(
        any(c[0] == 1 and c[1] == 1 and af[m] >= Fraction(8, 1) for c, af in zip(pop, afs_f))
        for m in range(3)
    )
    return (breadth >= Fraction(8, 1) and all_stems), breadth, ep_max


def run_t8_r10_germinal_center_pareto_breadth(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")
    eval_budget = require_exact_int(anc["r10_eval_budget"], "ERR_ANC")
    n_gens = require_exact_int(anc["r10_generations"], "ERR_ANC")
    pop_size = require_exact_int(anc["r10_population_size"], "ERR_ANC")
    cands_per_gen = 3 * pop_size
    require_true(
        pop_size == 6 and n_gens == 36 and cands_per_gen * n_gens == eval_budget,
        "ERR_R10_BUDGET_MISMATCH",
        f"pop={pop_size}, gens={n_gens}, budget={eval_budget}",
    )
    # Asymmetric abundance 14:10:10 tests immunodominant competitive exclusion vs FDC niche depletion:
    pools = [Fraction(14, 1), Fraction(10, 1), Fraction(10, 1)]
    pool_total = int(sum(pools, Fraction(0, 1)))

    arm_names = (
        "gc_fdc_consumable",
        "noncons_global_oracle_coverage_max",
        "dz1_single_mut_fdc",
        "dz2_noncons_local_sum",
        "dz2_noncons_local_max",
        "es2_pop_n6_local",
        "cocktail_full_36g",
    )
    wins: dict[str, int] = {k: 0 for k in arm_names}
    breadth_sums: dict[str, Fraction] = {k: Fraction(0, 1) for k in arm_names}
    noncons_sum_ep0_total = Fraction(0, 1)
    noncons_sum_subdom_total = Fraction(0, 1)
    min_gens_executed = n_gens
    exact_eval_match = True

    for offset in range(seed_count):
        rng_init = random.Random(seed_start + 3000 + offset)
        init_pop: list[list[int]] = []
        for i in range(pop_size):
            clone = [-1 for _ in range(8)]
            clone[2 + ((i + rng_init.randrange(3)) % 6)] = 1
            init_pop.append(clone)

        for arm in arm_names:
            # Paired mutation RNG stream across all arms eliminates RNG-luck confounding!
            r_mut = random.Random(4200 + offset)
            r_env = random.Random(seed_start + 9000 + offset)
            pop = [list(x) for x in init_pop]
            gens_done = 0
            evals_done = 0

            for _ in range(n_gens):
                gens_done += 1
                cands = [list(x) for x in pop]
                if arm == "es2_pop_n6_local":
                    # Population-matched (6+12)-ES: sample 12 offspring uniformly from N=6 parents via k in {1,2}
                    for _ in range(2 * pop_size):
                        parent = pop[r_mut.randrange(pop_size)]
                        ch = list(parent)
                        k_m = r_mut.choice((1, 2))
                        for idx in r_mut.sample(range(8), k_m):
                            ch[idx] = -ch[idx]
                        cands.append(ch)
                else:
                    max_mut = 1 if arm == "dz1_single_mut_fdc" else 2
                    for parent in pop:
                        for _ in range(2):
                            ch = list(parent)
                            k_m = 1 if max_mut == 1 else r_mut.choice((1, 2))
                            for idx in r_mut.sample(range(8), k_m):
                                ch[idx] = -ch[idx]
                            cands.append(ch)

                afs = [eval_antagonistic_bcr_q(c) for c in cands]
                evals_done += len(afs)

                if arm in ("gc_fdc_consumable", "dz1_single_mut_fdc"):
                    pop = select_light_zone_fdc_depletion_q(cands, afs, pools, pop_size)
                elif arm == "noncons_global_oracle_coverage_max":
                    pop = select_nonconsumable_global_oracle_coverage_max_q(cands, afs, pools, pop_size)
                elif arm in ("dz2_noncons_local_sum", "es2_pop_n6_local"):
                    sc = [sum((pools[m] * af[m] for m in range(3)), Fraction(0, 1)) for af in afs]
                    ranked = sorted(range(len(cands)), key=lambda i: sc[i], reverse=True)
                    pop = [list(cands[i]) for i in ranked[:pop_size]]
                elif arm == "dz2_noncons_local_max":
                    sc = [max(pools[m] * af[m] for m in range(3)) for af in afs]
                    ranked = sorted(range(len(cands)), key=lambda i: sc[i], reverse=True)
                    pop = [list(cands[i]) for i in ranked[:pop_size]]
                else:
                    # Full 36-generation unpartitioned cocktail GC (0 early aborts): each B cell encounters
                    # one cocktail antigen sampled from 14:10:10 without FDC niche depletion.
                    sc = []
                    for af in afs:
                        pick = r_env.randrange(pool_total)
                        m_enc = 0 if pick < 14 else (1 if pick < 24 else 2)
                        sc.append(pools[m_enc] * af[m_enc])
                    ranked = sorted(range(len(cands)), key=lambda i: sc[i], reverse=True)
                    pop = [list(cands[i]) for i in ranked[:pop_size]]

            if gens_done < min_gens_executed:
                min_gens_executed = gens_done
            if evals_done != eval_budget:
                exact_eval_match = False

            won, br, ep_max = evaluate_repertoire_breadth_q(pop)
            if won:
                wins[arm] += 1
            breadth_sums[arm] += br
            if arm == "dz2_noncons_local_sum":
                noncons_sum_ep0_total += ep_max[0]
                noncons_sum_subdom_total += Fraction(1, 2) * (ep_max[1] + ep_max[2])

    require_true(exact_eval_match is True, "ERR_R10_EVAL_DRIFT", "arm eval count differed from budget")

    return {
        "seed_count": seed_count,
        "population_size": pop_size,
        "generations_per_arm": n_gens,
        "min_generations_executed": min_gens_executed,
        "matched_eval_budget": eval_budget,
        "gc_fdc_consumable_win_rate_q": q_str(Fraction(wins["gc_fdc_consumable"], seed_count)),
        "gc_fdc_consumable_mean_breadth_q": q_str(q_div(breadth_sums["gc_fdc_consumable"], q_int(seed_count))),
        "noncons_global_oracle_coverage_max_win_rate_q": q_str(Fraction(wins["noncons_global_oracle_coverage_max"], seed_count)),
        "noncons_global_oracle_coverage_max_mean_breadth_q": q_str(q_div(breadth_sums["noncons_global_oracle_coverage_max"], q_int(seed_count))),
        "dz1_single_mut_fdc_win_rate_q": q_str(Fraction(wins["dz1_single_mut_fdc"], seed_count)),
        "dz2_noncons_local_sum_win_rate_q": q_str(Fraction(wins["dz2_noncons_local_sum"], seed_count)),
        "dz2_noncons_local_max_win_rate_q": q_str(Fraction(wins["dz2_noncons_local_max"], seed_count)),
        "es2_pop_n6_local_win_rate_q": q_str(Fraction(wins["es2_pop_n6_local"], seed_count)),
        "cocktail_full_36g_win_rate_q": q_str(Fraction(wins["cocktail_full_36g"], seed_count)),
        "cocktail_full_36g_mean_breadth_q": q_str(q_div(breadth_sums["cocktail_full_36g"], q_int(seed_count))),
        "noncons_local_sum_ep0_mean_q": q_str(q_div(noncons_sum_ep0_total, q_int(seed_count))),
        "noncons_local_sum_subdom_mean_q": q_str(q_div(noncons_sum_subdom_total, q_int(seed_count))),
    }


# ---------------------------------------------------------------------------
# Suite T9: R11 Signed Burgers CET Flux & 5-Exponent Onsager Holder Sweep
# ---------------------------------------------------------------------------

def compute_reynolds_cet_flux_q(field_u: Sequence[Fraction], filter_width: int) -> tuple[Fraction, Fraction]:
    """Compute true signed Burgers CET flux Pi_w = -(1/(2n)) sum tau_w * D_x u_bar_w and L1 density norm."""
    n = len(field_u)
    require_exact_int(filter_width, "ERR_FILTER_TYPE")
    if filter_width <= 0 or filter_width > n:
        raise ProbeError("R5_R11_INVALID_BOX_FILTER_WIDTH", f"invalid filter_width={filter_width}")
    inv_w = Fraction(1, filter_width)
    u_sq = [q_sq(v) for v in field_u]
    u_bar = [inv_w * sum((field_u[(x + j) % n] for j in range(filter_width)), Fraction(0, 1)) for x in range(n)]
    u2_bar = [inv_w * sum((u_sq[(x + j) % n] for j in range(filter_width)), Fraction(0, 1)) for x in range(n)]
    tau = [u2_bar[x] - q_sq(u_bar[x]) for x in range(n)]
    # Algebraic sanity check (never reported as an empirical discovery): discrete variance >= 0.
    require_true(all(t_val >= Fraction(0, 1) for t_val in tau), "ERR_TAU_VARIANCE_NEG", "box variance < 0")
    pi_local = [
        -Fraction(1, 4) * tau[x] * (u_bar[(x + 1) % n] - u_bar[(x - 1) % n])
        for x in range(n)
    ]
    signed_mean = Fraction(1, n) * sum(pi_local, Fraction(0, 1))
    l1_norm = Fraction(1, n) * sum((abs(p) for p in pi_local), Fraction(0, 1))
    return signed_mean, l1_norm


def run_t9_r11_onsager_commutator_flux(prereg: Mapping[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    seed_start = require_exact_int(anc["seed_start"], "ERR_ANC")
    seed_count = require_exact_int(anc["seed_count"], "ERR_ANC")

    # Part A: Exact Burgers N-wave / sawtooth entropy shocks on Z/128Z -> strictly positive signed Pi_w > 0!
    n_b = 128
    burgers_pos_wins = 0
    min_burgers_signed_pi4 = Fraction(100, 1)
    for offset in range(seed_count):
        rng_b = random.Random(seed_start + 4100 + offset)
        x0 = rng_b.randrange(n_b)
        amp = Fraction(rng_b.randint(2, 5), 2)
        u_shock = [
            amp * (Fraction(2 * ((x - x0) % n_b), n_b - 1) - Fraction(1, 1))
            for x in range(n_b)
        ]
        pi2, _ = compute_reynolds_cet_flux_q(u_shock, 2)
        pi4, _ = compute_reynolds_cet_flux_q(u_shock, 4)
        if pi2 > Fraction(0, 1) and pi4 > Fraction(0, 1):
            burgers_pos_wins += 1
        if pi4 < min_burgers_signed_pi4:
            min_burgers_signed_pi4 = pi4

    # Part B: Five-exponent Holder sweep on Z/256Z (periods 256..2, w=4 vs w=8) bracketing alpha = 1/3!
    def tri_wave_q(x: int, period: int) -> Fraction:
        half = period // 2
        r = x % period
        if r <= half:
            return Fraction(2 * r - half, half)
        return Fraction(3 * half - 2 * r, half)

    n = 256
    periods = (256, 128, 64, 32, 16, 8, 4, 2)
    # Rational convergent approximations to 2^(-alpha) for alpha in {1/6, 1/4, 1/3, 1/2, 1}
    decays = {
        "a16": Fraction(498, 559),
        "a14": Fraction(581, 691),
        "a13": Fraction(504, 635),
        "a12": Fraction(408, 577),
        "a10": Fraction(1, 2),
    }
    amps_map = {
        k: [q_int_pow(rho, m) for m in range(len(periods))]
        for k, rho in decays.items()
    }
    ratios_by_alpha: dict[str, list[Fraction]] = {k: [] for k in decays}
    signed_signs_seen: set[int] = set()

    for offset in range(seed_count):
        rng = random.Random(seed_start + 4200 + offset)
        phases = [rng.randrange(n) for _ in range(len(periods))]
        signs = [Fraction(rng.choice([-1, 1]), 1) for _ in range(len(periods))]
        for k, amps in amps_map.items():
            u_field = [
                sum(
                    (signs[m] * amps[m] * tri_wave_q(x + phases[m], periods[m]) for m in range(len(periods))),
                    Fraction(0, 1),
                )
                for x in range(n)
            ]
            s4, l1_4 = compute_reynolds_cet_flux_q(u_field, 4)
            _, l1_8 = compute_reynolds_cet_flux_q(u_field, 8)
            if k == "a13":
                signed_signs_seen.add(1 if s4 > Fraction(0, 1) else (-1 if s4 < Fraction(0, 1) else 0))
            ratios_by_alpha[k].append(q_div(l1_4, l1_8))

    mean_ratios = {
        k: q_div(sum(vals, Fraction(0, 1)), q_int(seed_count))
        for k, vals in ratios_by_alpha.items()
    }
    # Strict monotone ordering of mean w=4/w=8 ratios across all 5 Holder exponents (gated in KG9):
    monotone_holder_order = (
        mean_ratios["a16"]
        > mean_ratios["a14"]
        > mean_ratios["a13"]
        > mean_ratios["a12"]
        > mean_ratios["a10"]
    )

    return {
        "seed_count": seed_count,
        "burgers_shock_signed_flux_pos_rate_q": q_str(Fraction(burgers_pos_wins, seed_count)),
        "min_burgers_shock_signed_pi4_q": q_str(min_burgers_signed_pi4),
        "random_phase_signed_flux_flips_sign": (-1 in signed_signs_seen and 1 in signed_signs_seen),
        "min_sub_onsager_a16_w4_over_w8_ratio_q": q_str(min(ratios_by_alpha["a16"])),
        "mean_sub_onsager_a14_w4_over_w8_ratio_q": q_str(mean_ratios["a14"]),
        "min_critical_a13_w4_over_w8_ratio_q": q_str(min(ratios_by_alpha["a13"])),
        "max_critical_a13_w4_over_w8_ratio_q": q_str(max(ratios_by_alpha["a13"])),
        "mean_smooth_a12_w4_over_w8_ratio_q": q_str(mean_ratios["a12"]),
        "max_smooth_a1_w4_over_w8_ratio_q": q_str(max(ratios_by_alpha["a10"])),
        "holder_5point_monotone_order": monotone_holder_order,
    }


# ---------------------------------------------------------------------------
# R5 Domain-Valid Negative Controls & Self-AST Purity Gate
# ---------------------------------------------------------------------------

def _expect_probe_error(expected_code: str, fn: Callable[[], Any]) -> str:
    try:
        fn()
    except ProbeError as exc:
        require_true(
            exc.code == expected_code,
            "ERR_R5_WRONG_CODE",
            f"expected {expected_code}, got {exc.code}",
        )
        return exc.code
    raise ProbeError("ERR_R5_DID_NOT_RAISE", f"control {expected_code} failed to raise ProbeError")


def run_r5_negative_controls(prereg: Mapping[str, Any]) -> list[str]:
    edges_2 = [(0, 1, Fraction(1, 1))]
    d_1 = [Fraction(1, 1)]
    triggered: list[str] = []

    triggered.append(
        _expect_probe_error(
            "R5_NON_ZERO_SUM_KIRCHHOFF_DEMAND",
            lambda: solve_kirchhoff_exact_q(2, edges_2, [Fraction(1, 1), Fraction(0, 1)], d_1),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_DISCONNECTED_KIRCHHOFF_COMPONENT",
            lambda: solve_kirchhoff_exact_q(
                3,
                [(0, 1, Fraction(1, 1))],
                [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1)],
                [Fraction(1, 1)],
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_NON_POSITIVE_EDGE_CONDUCTANCE",
            lambda: solve_kirchhoff_exact_q(
                2, edges_2, [Fraction(1, 1), Fraction(-1, 1)], [Fraction(0, 1)]
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_NON_POSITIVE_EDGE_LENGTH",
            lambda: physarum_solve_exact_q(
                2,
                [(0, 1, Fraction(0, 1))],
                [Fraction(1, 1), Fraction(-1, 1)],
                [Fraction(1, 1)],
                Fraction(1, 2),
                3,
                1000000,
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_INVALID_PHYSARUM_STEP_SIZE",
            lambda: physarum_solve_exact_q(
                2,
                edges_2,
                [Fraction(1, 1), Fraction(-1, 1)],
                d_1,
                Fraction(1, 1),
                3,
                1000000,
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_UNSUPPORTED_PHYSARUM_MU_EXPONENT",
            lambda: physarum_solve_exact_q(
                2,
                edges_2,
                [Fraction(1, 1), Fraction(-1, 1)],
                d_1,
                Fraction(1, 2),
                3,
                1000000,
                mu_exponent=3,
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_SELF_LOOP_EDGE_FORBIDDEN",
            lambda: validate_graph_edges(2, [(0, 0, Fraction(1, 1))]),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_MURRAY_FLOW_CONSERVATION_DEFICIT",
            lambda: evaluate_murray_junction_q(
                q_int(10),
                [q_int(4), q_int(5)],
                [q_int(1), q_int(1), q_int(1)],
                [q_int(4), q_int(2), q_int(2)],
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_VOLUME_BUDGET_MISMATCH",
            lambda: verify_matched_volume_q([q_int(2), q_int(3)], [q_int(4), q_int(5)], q_int(20)),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_NON_POSITIVE_CBRT_INPUT",
            lambda: q_cbrt_halley(Fraction(0, 1)),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_DEC_FACE_BOUNDARY_NOT_CLOSED",
            lambda: build_dec_2complex(
                3,
                [(0, 1, Fraction(1, 1)), (1, 2, Fraction(1, 1)), (0, 2, Fraction(1, 1))],
                [[(0, 1), (1, 1), (2, 1)]],
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_INVALID_RADIX_BRACKET_BOUNDS",
            lambda: q_round_fixed_radix(Fraction(1, 2), 0, 1),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_R8_NON_POSITIVE_GAP_GAIN",
            lambda: step_bioelectric_ring_q(
                [Fraction(1, 1), Fraction(-1, 1)],
                Fraction(1, 8),
                Fraction(0, 1),
                True,
                Fraction(1, 1),
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_R9_NON_SKEW_WAVE_GENERATOR",
            lambda: cayley_wave_scattering_matrix_q(
                [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]],
                Fraction(1, 2),
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_R9_NON_POSITIVE_SSH_COUPLING",
            lambda: build_ssh_compatibility_and_chiral_q(6, Fraction(1, 1), Fraction(0, 1)),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_R10_NON_POSITIVE_ANTIGEN_POOL",
            lambda: select_light_zone_fdc_depletion_q(
                [[-1 for _ in range(8)]],
                [(Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))],
                [Fraction(10, 1), Fraction(0, 1), Fraction(10, 1)],
                1,
            ),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_R11_INVALID_BOX_FILTER_WIDTH",
            lambda: compute_reynolds_cet_flux_q([Fraction(1, 1), Fraction(-1, 1)], 0),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_UNLICENSED_OR_GPL_REPO_IMPORT",
            lambda: validate_portal_source_license("spectralDNS/spectralDNS"),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_DUPLICATE_JSON_KEY_REJECTED",
            lambda: loads_strict_exact_json(b'{"a": 1, "a": 2}\n'),
        )
    )
    triggered.append(
        _expect_probe_error(
            "R5_MALFORMED_RATIONAL_STRING_REJECTED",
            lambda: q_from_str("--1/2"),
        )
    )
    mutated_prereg = dict(prereg)
    mutated_thresholds = dict(prereg["thresholds"])
    mutated_thresholds.pop("t5_al_kashi_rel_cost_excess_max_q", None)
    mutated_prereg["thresholds"] = mutated_thresholds
    triggered.append(
        _expect_probe_error(
            "R5_MISSING_PREREG_THRESHOLD_KEY",
            lambda: validate_prereg_structure(mutated_prereg),
        )
    )
    tampered_ledger_prereg = dict(prereg)
    tampered_ledger_prereg["prior_prereg_r1_sha256"] = "0" * 64
    triggered.append(
        _expect_probe_error(
            "R5_PREREG_LEDGER_SHA256_MISMATCH",
            lambda: validate_prereg_structure(tampered_ledger_prereg),
        )
    )

    expected = list(prereg["required_r5_controls"])
    require_true(
        triggered == expected,
        "ERR_R5_COVERAGE_MISMATCH",
        f"triggered={triggered} != expected={expected}",
    )
    return triggered


def audit_source_ast(paths: Sequence[Path]) -> dict[str, int]:
    counts = {"asserts": 0, "floats": 0, "divs": 0, "pows": 0, "bad_calls": 0, "bad_imports": 0}
    for p in paths:
        if not p.exists():
            continue
        raw = read_bytes_safe_nofollow(p)
        for needle in FORBIDDEN_HOST_NEEDLES:
            require_true(needle.encode("utf-8") not in raw, "R5_HOST_PATH_IN_SOURCE", p.name)
        src = raw.decode("utf-8")
        tree = ast.parse(src, filename=p.name)
        for node in ast.walk(tree):
            ntype = type(node)
            if ntype is ast.Assert:
                counts["asserts"] += 1
            elif ntype is ast.Constant and type(node.value) in (float, complex):
                counts["floats"] += 1
            elif ntype is ast.Div:
                counts["divs"] += 1
            elif ntype is ast.Pow:
                counts["pows"] += 1
            elif ntype is ast.AugAssign and type(node.op) in (ast.Div, ast.Pow):
                counts["divs"] += 1
            elif ntype is ast.Import:
                for alias in node.names:
                    top_mod = alias.name.split(".")[0]
                    if top_mod not in ALLOWED_STDLIB_IMPORTS:
                        counts["bad_imports"] += 1
            elif ntype is ast.ImportFrom:
                mod_name = (node.module or "").split(".")[0]
                if node.level != 0 or mod_name not in ALLOWED_STDLIB_IMPORTS:
                    counts["bad_imports"] += 1
            elif ntype is ast.Attribute:
                if type(node.value) is ast.Name:
                    base_id = node.value.id
                    if base_id == "math" and node.attr not in ALLOWED_MATH_ATTRS:
                        counts["bad_calls"] += 1
                    elif base_id == "os" and node.attr not in ALLOWED_OS_ATTRS:
                        counts["bad_calls"] += 1
                    elif base_id == "sys" and node.attr not in ALLOWED_SYS_ATTRS:
                        counts["bad_calls"] += 1
                if node.attr in FORBIDDEN_PATH_ATTRS:
                    counts["bad_calls"] += 1
            elif ntype is ast.Call:
                fn = node.func
                if type(fn) is ast.Name and fn.id in FORBIDDEN_AST_CALL_NAMES:
                    counts["bad_calls"] += 1
    for k, v in counts.items():
        require_true(v == 0, "ERR_AST_PURITY_VIOLATION", f"{k}={v}")
    return counts


# ---------------------------------------------------------------------------
# Verdict Derivation, Receipt Rendering, and CLI Entrypoint
# ---------------------------------------------------------------------------

def evaluate_kill_gates(
    prereg: Mapping[str, Any],
    t1: Mapping[str, Any],
    t2: Mapping[str, Any],
    t3: Mapping[str, Any],
    t4: Mapping[str, Any],
    t5: Mapping[str, Any],
    t6: Mapping[str, Any],
    t7: Mapping[str, Any],
    t8: Mapping[str, Any],
    t9: Mapping[str, Any],
    r5_triggered: Sequence[str],
    ast_counts: Mapping[str, int],
) -> dict[str, bool]:
    th = prereg["thresholds"]
    kg1 = (
        q_from_str(t1["mu1_max_rel_excess_q"], "ERR_KG1") <= q_from_str(th["t1_physarum_mu1_opt_rel_excess_max_q"], "ERR_KG1")
        and q_from_str(t1["mu1_support_win_rate_q"], "ERR_KG1") >= q_from_str(th["t1_physarum_mu1_exact_path_win_min_q"], "ERR_KG1")
        and q_from_str(t1["max_kirchhoff_node_imbalance_q"], "ERR_KG1") <= q_from_str(th["t1_kirchhoff_node_imbalance_max_q"], "ERR_KG1")
        and q_from_str(t1["harmonic_l2_mean_rel_excess_q"], "ERR_KG1") >= q_from_str(th["t1_harmonic_l2_rel_excess_min_q"], "ERR_KG1")
        and q_from_str(t1["greedy_myopic_win_rate_q"], "ERR_KG1") <= q_from_str(th["t1_greedy_myopic_win_rate_max_q"], "ERR_KG1")
        and q_from_str(t1["mu2_superlinear_decoy_escape_rate_q"], "ERR_KG1") <= q_from_str(th["t1_mu2_superlinear_decoy_escape_max_q"], "ERR_KG1")
        and q_from_str(t1["mu2_raw_bmv_decoy_escape_rate_q"], "ERR_KG1") <= q_from_str(th["t1_mu2_raw_bmv_decoy_escape_max_q"], "ERR_KG1")
        and q_from_str(t1["shuffled_null_mean_rel_excess_q"], "ERR_KG1") >= q_from_str(th["t1_shuffled_null_rel_excess_min_q"], "ERR_KG1")
    )
    kg2 = (
        q_from_str(t2["min_trifurcation_rel_gap_q"], "ERR_KG2") >= q_from_str(th["t2_cubic_trifurcation_exact_gap_min_q"], "ERR_KG2")
        and q_from_str(t2["max_young_amgm_residual_q"], "ERR_KG2") <= q_from_str(th["t2_young_amgm_tightness_residual_max_q"], "ERR_KG2")
        and require_exact_int(t2["euler_binary_cube_witnesses"], "ERR_KG2") <= require_exact_int(th["t2_euler_binary_cube_witness_count_max"], "ERR_KG2")
        and require_exact_int(t2["ramanujan_ternary_primitive_witnesses"], "ERR_KG2") >= require_exact_int(th["t2_ramanujan_ternary_witness_count_min"], "ERR_KG2")
        and q_from_str(t2["murray_15seed_win_rate_q"], "ERR_KG2") >= q_from_str(th["t2_murray_15seed_volume_matched_win_min_q"], "ERR_KG2")
    )
    kg3 = (
        q_from_str(t3["stationary_single_sink_tree_win_rate_q"], "ERR_KG3") >= q_from_str(th["t3_stationary_single_sink_tree_beats_loop_min_q"], "ERR_KG3")
        and q_from_str(t3["single_edge_cut_tree_outage_rate_q"], "ERR_KG3") >= q_from_str(th["t3_single_edge_cut_tree_outage_min_q"], "ERR_KG3")
        and q_from_str(t3["single_edge_cut_loop_outage_rate_q"], "ERR_KG3") <= q_from_str(th["t3_single_edge_cut_loop_outage_max_q"], "ERR_KG3")
        and q_from_str(t3["undamaged_multisink_loop_beats_opt_tree_rate_q"], "ERR_KG3") >= q_from_str(th["t3_undamaged_multisink_loop_beats_opt_tree_min_q"], "ERR_KG3")
        and q_from_str(t3["fluctuating_damaged_loop_win_rate_q"], "ERR_KG3") >= q_from_str(th["t3_fluctuating_damaged_loop_beats_tree_min_q"], "ERR_KG3")
    )
    kg4 = (
        q_from_str(t4["max_dec_d1_d0_residual_q"], "ERR_KG4") <= q_from_str(th["t4_dec_d1_d0_exact_zero_max_q"], "ERR_KG4")
        and q_from_str(t4["max_burgers_cocycle_gauge_drift_q"], "ERR_KG4") <= q_from_str(th["t4_burgers_cocycle_gauge_drift_max_q"], "ERR_KG4")
        and q_from_str(t4["exact_gradient_sourceless_max_flow_q"], "ERR_KG4") <= q_from_str(th["t4_exact_gradient_sourceless_flow_max_q"], "ERR_KG4")
        and t4["subcritical_lyapunov_lhs_le_rhs"] is True
        and q_from_str(t4["subcritical_unfloored_quenched_max_flow_q"], "ERR_KG4") <= q_from_str(th["t4_subcritical_quench_max_q"], "ERR_KG4")
        and q_from_str(t4["critical_b4_stationary_residual_q"], "ERR_KG4") <= q_from_str(th["t4_critical_b4_loop_stationary_residual_max_q"], "ERR_KG4")
        and q_from_str(t4["supercritical_vortex_loop_floor_q"], "ERR_KG4") >= q_from_str(th["t4_supercritical_vortex_floor_min_q"], "ERR_KG4")
        and q_from_str(t4["disjoint_cycle_mass_step0_q"], "ERR_KG4") == Fraction(9, 1)
        and q_from_str(t4["disjoint_cycle_mass_step1_q"], "ERR_KG4") == Fraction(7, 1)
        and q_from_str(t4["disjoint_cycle_mass_step16_q"], "ERR_KG4") > Fraction(20, 1)
        and t4["disjoint_cycle_transient_mass_drop_then_amp"] is True
    )
    kg5 = (
        require_exact_int(t5["min_unrounded_den_bits"], "ERR_KG5") >= require_exact_int(th["t5_unrounded_bit_growth_min"], "ERR_KG5")
        and require_exact_int(t5["al_kashi_conductance_max_den_bits"], "ERR_KG5") <= require_exact_int(th["t5_al_kashi_conductance_max_den_bits"], "ERR_KG5")
        and require_exact_int(t5["al_kashi_flow_cramer_max_den_bits"], "ERR_KG5") <= require_exact_int(th["t5_al_kashi_flow_cramer_max_den_bits"], "ERR_KG5")
        and q_from_str(t5["al_kashi_max_rel_cost_excess_q"], "ERR_KG5") <= q_from_str(th["t5_al_kashi_rel_cost_excess_max_q"], "ERR_KG5")
        and q_from_str(t5["min_coarse_potential_rounding_leak_q"], "ERR_KG5") >= q_from_str(th["t5_coarse_potential_rounding_leak_min_q"], "ERR_KG5")
    )
    kg6 = (
        q_from_str(t6["lesion_regen_win_rate_q"], "ERR_KG6") >= q_from_str(th["t6_r8_lesion_regen_win_min_q"], "ERR_KG6")
        and q_from_str(t6["linear_diffusion_win_rate_q"], "ERR_KG6") <= q_from_str(th["t6_r8_linear_diffusion_win_max_q"], "ERR_KG6")
        and q_from_str(t6["ungated_reaction_diffusion_win_rate_q"], "ERR_KG6") <= q_from_str(th["t6_r8_ungated_reaction_diffusion_win_max_q"], "ERR_KG6")
        and q_from_str(t6["ectopic_full_inversion_trapped_rate_q"], "ERR_KG6") >= q_from_str(th["t6_r8_ectopic_full_inversion_trapped_min_q"], "ERR_KG6")
    )
    kg7 = (
        q_from_str(t7["max_cayley_unitarity_residual_q"], "ERR_KG7") <= q_from_str(th["t7_r9_cayley_unitarity_residual_max_q"], "ERR_KG7")
        and q_from_str(t7["damped_cayley_energy_loss_rate_q"], "ERR_KG7") >= q_from_str(th["t7_r9_damped_cayley_loss_min_q"], "ERR_KG7")
        and q_from_str(t7["ssh_edge_localization_win_rate_q"], "ERR_KG7") >= q_from_str(th["t7_r9_ssh_edge_localization_win_min_q"], "ERR_KG7")
        and q_from_str(t7["ssh_swapped_left_localization_rate_q"], "ERR_KG7") <= q_from_str(th["t7_r9_ssh_swapped_left_loc_max_q"], "ERR_KG7")
        and require_exact_int(t7["ssh_trivial_even_max_nullity"], "ERR_KG7") <= require_exact_int(th["t7_r9_ssh_trivial_even_nullity_max"], "ERR_KG7")
    )
    kg8 = (
        require_exact_int(t8["population_size"], "ERR_KG8") == 6
        and require_exact_int(t8["min_generations_executed"], "ERR_KG8") == 36
        and require_exact_int(t8["matched_eval_budget"], "ERR_KG8") == 648
        and q_from_str(t8["gc_fdc_consumable_win_rate_q"], "ERR_KG8") >= q_from_str(th["t8_r10_gc_fdc_consumable_win_min_q"], "ERR_KG8")
        and q_from_str(t8["noncons_global_oracle_coverage_max_win_rate_q"], "ERR_KG8") >= q_from_str(th["t8_r10_global_oracle_coverage_win_min_q"], "ERR_KG8")
        and q_from_str(t8["dz1_single_mut_fdc_win_rate_q"], "ERR_KG8") <= q_from_str(th["t8_r10_dz1_single_mut_win_max_q"], "ERR_KG8")
        and q_from_str(t8["dz2_noncons_local_sum_win_rate_q"], "ERR_KG8") <= q_from_str(th["t8_r10_noncons_local_sum_win_max_q"], "ERR_KG8")
        and q_from_str(t8["dz2_noncons_local_max_win_rate_q"], "ERR_KG8") <= q_from_str(th["t8_r10_noncons_local_max_win_max_q"], "ERR_KG8")
        and q_from_str(t8["es2_pop_n6_local_win_rate_q"], "ERR_KG8") <= q_from_str(th["t8_r10_es2_pop_n6_local_win_max_q"], "ERR_KG8")
        and q_from_str(t8["cocktail_full_36g_win_rate_q"], "ERR_KG8") <= q_from_str(th["t8_r10_cocktail_full_36g_win_max_q"], "ERR_KG8")
    )
    kg9 = (
        q_from_str(t9["burgers_shock_signed_flux_pos_rate_q"], "ERR_KG9") >= q_from_str(th["t9_r11_burgers_signed_flux_pos_min_q"], "ERR_KG9")
        and q_from_str(t9["min_sub_onsager_a16_w4_over_w8_ratio_q"], "ERR_KG9") >= q_from_str(th["t9_r11_sub_onsager_a16_cet_ratio_min_q"], "ERR_KG9")
        and q_from_str(t9["min_critical_a13_w4_over_w8_ratio_q"], "ERR_KG9") >= q_from_str(th["t9_r11_critical_a13_cet_ratio_min_q"], "ERR_KG9")
        and q_from_str(t9["max_critical_a13_w4_over_w8_ratio_q"], "ERR_KG9") <= q_from_str(th["t9_r11_critical_a13_cet_ratio_max_q"], "ERR_KG9")
        and q_from_str(t9["max_smooth_a1_w4_over_w8_ratio_q"], "ERR_KG9") <= q_from_str(th["t9_r11_smooth_a1_cet_ratio_max_q"], "ERR_KG9")
        and t9["holder_5point_monotone_order"] is True
    )
    kg10 = (
        list(r5_triggered) == list(prereg["required_r5_controls"])
        and all(v == 0 for v in ast_counts.values())
    )
    return {
        "KG1_R13_PHYSARUM_MIRROR_LP_15SEED": kg1,
        "KG2_R13_MURRAY_CUBIC_AND_EULER_WALL": kg2,
        "KG3_R13_KATIFORI_LOOP_VS_TREE_PHASE": kg3,
        "KG4_R12_DEC_BURGERS_HOLONOMY_BIFURCATION": kg4,
        "KG5_BAYT_AL_KASHI_CONDUCTANCE_BRACKET": kg5,
        "KG6_R8_MORPHOGENESIS_BASIN_AND_WALLS": kg6,
        "KG7_R9_CAYLEY_UNITARITY_AND_SSH_RREF": kg7,
        "KG8_R10_GERMINAL_CENTER_PARETO_BREADTH": kg8,
        "KG9_R11_SIGNED_BURGERS_AND_ONSAGER_FLUX": kg9,
        "KG10_R5_AND_AST_PURITY": kg10,
    }


def run_full_stage1_probe() -> dict[str, Any]:
    prereg_raw = read_bytes_safe_nofollow(PREREG_PATH)
    prereg = loads_strict_exact_json(prereg_raw)
    validate_prereg_structure(prereg)
    prereg_sha = hashlib.sha256(prereg_raw).hexdigest()
    verifier_sha = sha256_file_safe(SCRIPT_PATH)

    ast_targets = [SCRIPT_PATH] + ([TEST_PATH] if TEST_PATH.exists() else [])
    ast_counts = audit_source_ast(ast_targets)
    r5_triggered = run_r5_negative_controls(prereg)
    t1 = run_t1_physarum_mirror_lp_15seeds(prereg)
    t2 = run_t2_murray_cubic_optimality(prereg)
    t3 = run_t3_katifori_loop_vs_tree_bifurcation(prereg)
    t4 = run_t4_dec_burgers_curl_obstruction(prereg)
    t5 = run_t5_bayt_al_kashi_vs_galactic_bitwidth(prereg)
    t6 = run_t6_r8_morphogenesis_lesion_repair(prereg)
    t7 = run_t7_r9_unitary_wave_and_ssh_phononics(prereg)
    t8 = run_t8_r10_germinal_center_pareto_breadth(prereg)
    t9 = run_t9_r11_onsager_commutator_flux(prereg)

    gates = evaluate_kill_gates(prereg, t1, t2, t3, t4, t5, t6, t7, t8, t9, r5_triggered, ast_counts)
    overall = all(v is True for v in gates.values())
    status_str = "VERIFIED_STAGE1_EXACT_Q" if overall else "KILL_FALSIFIED"

    payload: dict[str, Any] = {
        "experiment_id": prereg["experiment_id"],
        "prereg_revision": prereg["revision"],
        "status": status_str,
        "overall_pass": overall,
        "prereg_sha256": prereg_sha,
        "verifier_sha256": verifier_sha,
        "ast_purity": ast_counts,
        "r5_controls_triggered": r5_triggered,
        "r5_pass_count": len(r5_triggered),
        "kill_gates": gates,
        "suites": {
            "T1_physarum_mirror_lp": t1,
            "T2_murray_cubic_law": t2,
            "T3_katifori_loop_vs_tree": t3,
            "T4_dec_burgers_curl": t4,
            "T5_al_kashi_galactic_bracket": t5,
            "T6_r8_morphogenesis_lesion": t6,
            "T7_r9_unitary_wave_ssh": t7,
            "T8_r10_germinal_center_breadth": t8,
            "T9_r11_onsager_cet_flux": t9,
        },
    }
    payload_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return {
        "schema": SCHEMA_VERDICT,
        "payload_sha256": payload_sha,
        "payload": payload,
    }


def render_stage1_receipt(verdict: Mapping[str, Any]) -> str:
    pl = verdict["payload"]
    t1 = pl["suites"]["T1_physarum_mirror_lp"]
    t2 = pl["suites"]["T2_murray_cubic_law"]
    t3 = pl["suites"]["T3_katifori_loop_vs_tree"]
    t4 = pl["suites"]["T4_dec_burgers_curl"]
    t5 = pl["suites"]["T5_al_kashi_galactic_bracket"]
    t6 = pl["suites"]["T6_r8_morphogenesis_lesion"]
    t7 = pl["suites"]["T7_r9_unitary_wave_ssh"]
    t8 = pl["suites"]["T8_r10_germinal_center_breadth"]
    t9 = pl["suites"]["T9_r11_onsager_cet_flux"]
    ast_c = pl["ast_purity"]

    lines = [
        f"# Stage-1 Probe Receipt (R3 Honest Reconstruction): `{pl['experiment_id']}`",
        "",
        f"- **Status:** `{pl['status']}` (`overall_pass = {pl['overall_pass']}`, `{pl['prereg_revision']}`)",
        f"- **PREREG SHA-256:** `{pl['prereg_sha256']}`",
        f"- **Verifier SHA-256:** `{pl['verifier_sha256']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        (
            f"- **Compute & Purity:** `$0.00` CPU-only pure stdlib `Fraction`, "
            f"`asserts={ast_c['asserts']}`, `floats={ast_c['floats']}`, "
            f"`ast.Div={ast_c['divs']}`, `ast.Pow={ast_c['pows']}`, "
            f"`bad_calls={ast_c['bad_calls']}`, `bad_imports={ast_c['bad_imports']}`, "
            f"`{pl['r5_pass_count']}/{pl['r5_pass_count']}` `R5` negative controls rejected."
        ),
        "",
        "## Exact-Q 15-Seed Suite Results (`T1..T9` — All 6 Wave-B Domains `R8..R13` + `Bayt`, `N0` Scoped)",
        (
            f"1. **T1 (`R13` 15-Seed Multi-Topology `h=1/2` Physarum Mirror-LP across `{t1['topology_family_count']}` Graph Families):** "
            f"`mu=1` horizon max relative LP excess = `{t1['mu1_step45_max_rel_excess_q']}` (`45` steps), `{t1['mu1_step80_max_rel_excess_q']}` (`80` steps), `{t1['mu1_max_rel_excess_q']}` (`120` steps `<= 1/250`), "
            f"support recovery = `{t1['mu1_support_win_rate_q']}`; falsifies BOTH raw BMV `mu=2` (`{t1['mu2_raw_bmv_decoy_escape_rate_q']}` escape) and normalized `mu=2` (`{t1['mu2_superlinear_decoy_escape_rate_q']}` escape), "
            f"Harmonic `L2` (`{t1['harmonic_l2_mean_rel_excess_q']}` excess), Greedy (`{t1['greedy_myopic_win_rate_q']}` wins), and Shuffled null (`{t1['shuffled_null_mean_rel_excess_q']}` excess)."
        ),
        (
            f"2. **T2 (`R13` 15-Seed Murray Cubic Law `r_0^3 = sum r_i^3` & Euler `n=3` Wall):** "
            f"Independent-volume Ramanujan/Plato trifurcations (`V=231, 512`) Young/AM-GM residual = `{t2['max_young_amgm_residual_q']}`, min gap = `{t2['min_trifurcation_rel_gap_q']}`; "
            f"`{t2['euler_binary_cube_witnesses']}` binary (`k=2`) vs `{t2['ramanujan_ternary_primitive_witnesses']}` primitive ternary (`k=3`) cube witnesses; 15-seed vascular tree win rate = `{t2['murray_15seed_win_rate_q']}`."
        ),
        (
            f"3. **T3 (`R13` 15-Seed Katifori Loop-vs-Tree Phase Bifurcation):** "
            f"Stationary single-sink tree win rate = `{t3['stationary_single_sink_tree_win_rate_q']}`; undamaged 10-step Murray loop update win rate over exact Murray-optimal spanning tree = `{t3['undamaged_multisink_loop_beats_opt_tree_rate_q']}` (`max final step delta = {t3['katifori_max_final_step_linf_delta_q']}`); "
            f"single-cut outage = `{t3['single_edge_cut_tree_outage_rate_q']}` (tree) vs `{t3['single_edge_cut_loop_outage_rate_q']}` (loop); damaged multi-sink loop win rate = `{t3['fluctuating_damaged_loop_win_rate_q']}`."
        ),
        (
            f"4. **T4 (`R8`/`R12` 15-Seed DEC & Dynamic Simple-Cycle Holonomy Bifurcation `rho* = 1`, `N0`):** "
            f"`max |d_1(d_0 p)| = {t4['max_dec_d1_d0_residual_q']}`, gauge drift = `{t4['max_burgers_cocycle_gauge_drift_q']}`, exact-gradient flow = `{t4['exact_gradient_sourceless_max_flow_q']}`; "
            f"planar `3x3` & non-planar `K_{{3,3}}` dynamic `rho*` Lyapunov bound = `{t4['subcritical_lyapunov_lhs_le_rhs']}` (unfloored subcritical quench `<= {t4['subcritical_unfloored_quenched_max_flow_q']}`), "
            f"isolated 4-cycle `rho*=1` residual = `{t4['critical_b4_stationary_residual_q']}` (`3x3` lattice `b=4` leak `max|Q| = {t4['critical_b4_lattice3x3_max_flow_q']}`), "
            f"supercritical `rho*=5/4` floor = `{t4['supercritical_vortex_loop_floor_q']}`, disjoint-cycle transient total-mass trace `{t4['disjoint_cycle_mass_step0_q']} -> {t4['disjoint_cycle_mass_step1_q']} -> {t4['disjoint_cycle_mass_step16_q']}` (`drop_then_amp = {t4['disjoint_cycle_transient_mass_drop_then_amp']}`)."
        ),
        (
            f"5. **T5 (`Bayt` `SOP-16` 15-Seed Multi-Graph Al-Kashi Conductance Quantization, `N0`):** "
            f"Canonical Wheatstone unrounded bits `{t5['unrounded_wheatstone_bit_trace']}` (`15`-seed min unrounded bits = `{t5['min_unrounded_den_bits']}`); "
            f"Al-Kashi `10^9` conductance bracket caps conductance denominator bits at `{t5['al_kashi_conductance_max_den_bits']}` (`<= 32`) and Cramer Kirchhoff flow bits at `{t5['al_kashi_flow_cramer_max_den_bits']}` (`<= 112` at step 120) with dual-certified max LP cost excess `{t5['al_kashi_max_rel_cost_excess_q']}` (`<= 1/500`), "
            f"beating coarse `10^1` conductance radix at win rate = `{t5['coarse_radix10_worse_than_alkashi_rate_q']}` across all `{t5['seed_count']}` seeds while `1/50` potential rounding leaks `>= {t5['min_coarse_potential_rounding_leak_q']}` node mass."
        ),
        (
            f"6. **T6 (`R8` 15-Seed Voltage-Gated Morphogenesis Basin & Ectopic Pinch Walls):** "
            f"Independent ODE equilibrium residual = `{t6['analytical_eq_ode_linf_residual_q']}`; `[-1/2, +1/2]` core-buffered interior recovery = `{t6['lesion_regen_win_rate_q']}` (`max err = {t6['max_lesion_regen_linf_err_q']}`, deterministic `+-1/2` core = `{t6['core_half_inversion_win_rate_q']}`) "
            f"vs ungated `reaction_gain=1` `{t6['ungated_reaction_diffusion_win_rate_q']}` and linear diffusion `{t6['linear_diffusion_win_rate_q']}`; "
            f"**SHARPNESS WALLS:** 1-cell-from-border `+-1/2` sandwich recovery drops to `{t6['subborder_half_inversion_win_rate_q']}`, full ectopic `-1` inversion trapped rate = `{t6['ectopic_full_inversion_trapped_rate_q']}` (`min err = {t6['min_ectopic_full_inversion_linf_err_q']}`), border shift `min err = {t6['min_border_lesion_shift_linf_err_q']}`."
        ),
        (
            f"7. **T7 (`R9` 15-Seed Unitary vs Damped Cayley & Exact RREF SSH Compatibility `R`):** "
            f"`max |S^T S - I_6| = {t7['max_cayley_unitarity_residual_q']}`, real damped Cayley energy decay rate = `{t7['damped_cayley_energy_loss_rate_q']}`; "
            f"exact RREF `dim ker R_odd = 1, dim ker R_odd^T = 0` strict monotone edge localization (`k2 > k1`) = `{t7['ssh_edge_localization_win_rate_q']}` vs `{t7['ssh_swapped_left_localization_rate_q']}` swapped (`k1 > k2`), and `dim ker R_triv = {t7['ssh_trivial_even_max_nullity']}` on 8-site trivial chains."
        ),
        (
            f"8. **T8 (`R10` 15-Seed Antagonistic Germinal-Center `DZ+LZ` at Matched `N={t8['population_size']}`, `{t8['min_generations_executed']}g`, `{t8['matched_eval_budget']}`-Eval Paired Budget):** "
            f"Decentralized consumable `DZ(k<=2)+FDC_LZ` win rate = `{t8['gc_fdc_consumable_win_rate_q']}` (`mean breadth = {t8['gc_fdc_consumable_mean_breadth_q']}`) vs centralized global-oracle ceiling `noncons_global_oracle_coverage_max` = `{t8['noncons_global_oracle_coverage_max_win_rate_q']}` (`mean breadth = {t8['noncons_global_oracle_coverage_max_mean_breadth_q']}`), "
            f"`DZ(k=1)+FDC_LZ` = `{t8['dz1_single_mut_fdc_win_rate_q']}`, decentralized `dz2_noncons_local_sum/max` = (`{t8['dz2_noncons_local_sum_win_rate_q']}`, `{t8['dz2_noncons_local_max_win_rate_q']}`; `ep0 mean = {t8['noncons_local_sum_ep0_mean_q']}` vs `subdom mean = {t8['noncons_local_sum_subdom_mean_q']}`), "
            f"`(6+12)`-ES `es2_pop_n6_local` = `{t8['es2_pop_n6_local_win_rate_q']}`, and non-aborting `cocktail_full_36g` = `{t8['cocktail_full_36g_win_rate_q']}` (`mean breadth = {t8['cocktail_full_36g_mean_breadth_q']}`)."
        ),
        (
            f"9. **T9 (`R11` 15-Seed Signed Burgers CET Flux & 5-Exponent Onsager `C^(1/3)` Bracket):** "
            f"Burgers entropy-shock signed forward flux `Pi_w > 0` rate = `{t9['burgers_shock_signed_flux_pos_rate_q']}` (`min Pi_4 = {t9['min_burgers_shock_signed_pi4_q']}`, random-phase flips sign = `{t9['random_phase_signed_flux_flips_sign']}`); "
            f"5-Holder `w=4/w=8` ratios strictly monotone (`{t9['holder_5point_monotone_order']}`): `alpha=1/6 >= {t9['min_sub_onsager_a16_w4_over_w8_ratio_q']}`, `alpha=1/4` mean `{t9['mean_sub_onsager_a14_w4_over_w8_ratio_q']}`, "
            f"**Onsager `alpha=1/3` in `[{t9['min_critical_a13_w4_over_w8_ratio_q']}, {t9['max_critical_a13_w4_over_w8_ratio_q']}]`**, `alpha=1/2` mean `{t9['mean_smooth_a12_w4_over_w8_ratio_q']}`, `alpha=1 <= {t9['max_smooth_a1_w4_over_w8_ratio_q']}`."
        ),
        "",
    ]
    rendered = "\n".join(lines)
    for needle in FORBIDDEN_HOST_NEEDLES:
        require_true(needle not in rendered, "R5_HOST_PATH_LEAK", "host path in receipt")
    return rendered


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Wave-B Stage-1 Exact-Q Verifier (R3)")
    ap.add_argument("--write", action="store_true", help="Write STAGE1_VERDICT.json and STAGE1_RECEIPT.md")
    ap.add_argument("--check", action="store_true", help="Re-derive and verify exact byte/type parity with disk")
    args = ap.parse_args(list(argv) if argv is not None else None)

    rederived = run_full_stage1_probe()
    verdict_bytes = canonical_json_bytes(rederived)
    receipt_bytes = render_stage1_receipt(rederived).encode("utf-8")

    if args.write:
        write_bytes_atomic_nofollow(VERDICT_PATH, verdict_bytes)
        write_bytes_atomic_nofollow(RECEIPT_PATH, receipt_bytes)

    if args.check or not args.write:
        if VERDICT_PATH.exists() and RECEIPT_PATH.exists():
            disk_verdict_raw = read_bytes_safe_nofollow(VERDICT_PATH)
            disk_verdict = loads_strict_exact_json(disk_verdict_raw)
            require_true(
                strict_json_eq(rederived, disk_verdict),
                "ERR_VERDICT_PARITY_MISMATCH",
                "re-derived verdict differs from STAGE1_VERDICT.json",
            )
            require_true(
                disk_verdict_raw == verdict_bytes,
                "ERR_VERDICT_CANONICAL_BYTES_MISMATCH",
                "non-canonical bytes in STAGE1_VERDICT.json",
            )
            disk_payload_sha = hashlib.sha256(canonical_json_bytes(disk_verdict["payload"])).hexdigest()
            require_true(
                disk_payload_sha == disk_verdict["payload_sha256"] == rederived["payload_sha256"],
                "ERR_PAYLOAD_SHA_MISMATCH",
                "payload_sha256 mismatch",
            )
            disk_receipt_raw = read_bytes_safe_nofollow(RECEIPT_PATH)
            require_true(
                disk_receipt_raw == receipt_bytes,
                "ERR_RECEIPT_PARITY_MISMATCH",
                "STAGE1_RECEIPT.md out of sync with re-derived verdict",
            )
        elif args.check:
            raise ProbeError("ERR_MISSING_ARTIFACTS_FOR_CHECK", "STAGE1_VERDICT.json or STAGE1_RECEIPT.md missing")

    summary = {
        "experiment_id": rederived["payload"]["experiment_id"],
        "status": rederived["payload"]["status"],
        "overall_pass": rederived["payload"]["overall_pass"],
        "payload_sha256": rederived["payload_sha256"],
        "kill_gates": rederived["payload"]["kill_gates"],
        "r5_pass_count": rederived["payload"]["r5_pass_count"],
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
    return 0 if rederived["payload"]["overall_pass"] is True else 1


if __name__ == "__main__":
    raise SystemExit(main())
