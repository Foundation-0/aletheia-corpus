#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed Meta API (https://api.meta.ai/v1) Wave-2 Phase-2b Synthesizer.

Designs, stages, and validates Meta Wave-2 Phase-2b strictly against:
  - 100% `muse-ember-1.0` (`muse-wonder-1.0` and `muse-spark-1.3` hard-blocked)
  - Hard fail-closed `$33.50` budget ceiling (`$1.509188` safety buffer below
    `$35.009188` remaining Meta credit balance expiring `2026-12-09 15:00 PST`)
  - 24 distinct Pure-Init Lean 4.36.0 domains across 8 mathematical pillars
    (720 rows/shard -> 17,280 non-overlapping rows; calibrated expected spend
    ~$32.111631 at Option A1's observed `$0.001858312/row`, expected yield
    ~36,547 `leanchecker --fresh RC=0` theorems)
  - Adaptive worst-case-bounded wave scheduler: every wave satisfies
    `already_committed_actual + wave_theoretical_6144_worst_case <= $33.50`
    (Wave 1 = 14 shards / 10,080 rows across all 8 pillars, $32.173642 wc <= $33.50;
    full 24-shard catalog completes in 5 adaptive waves [14, 6, 2, 1, 1] at A1 rate)
  - Strict zero overlap vs BOTH Phase-1 (`staged/`, 5,604 rows) AND Phase-2
    Option A1 (`staged_phase2/`, 8,800 rows) across `custom_id`, literal prompt,
    normalized skeleton, theorem prefix, and verified Lean output hashes
  - Strict `HOLD_PRIVATE_TOS`: parent directories `0700`, all staged/state/
    raw/verified files `0600` (`NON600=0`), zero external uploads

Leaves verified Option A1 `run_meta_wave2.py` (`89125640...`), `staged/`, and
`staged_phase2/` raw files 100% untouched. Pure Python stdlib; 0 bare asserts;
0 `__pycache__`; bit-exact across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import sys

# Guarantee PYCACHE=0 even when invoked under `python3 -I` without `-B`.
sys.dont_write_bytecode = True

import argparse
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
import errno
import fcntl
from fractions import Fraction
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import threading
from typing import Any

_HERE = Path(__file__).resolve().parent
_BASE_RUNNER_PATH = _HERE / "run_meta_wave2.py"


def _load_base_runner() -> Any:
    spec = importlib.util.spec_from_file_location("run_meta_wave2", _BASE_RUNNER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError("ERR_IMPORT_BASE_RUNNER: unable to load run_meta_wave2.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["run_meta_wave2"] = mod
    spec.loader.exec_module(mod)
    return mod


W2 = _load_base_runner()

# ---------------------------------------------------------------------------
# Phase-2b Ground-Truth Constants & Guardrails
# ---------------------------------------------------------------------------

PHASE2B_SCHEMA_VERSION = "meta_wave2_phase2b.v1"
DEFAULT_PHASE2B_OUTPUT_DIR = _HERE / "staged_phase2b"
DEFAULT_PHASE1_DIR = W2.DEFAULT_OUTPUT_DIR
DEFAULT_PHASE2A1_DIR = W2.DEFAULT_PHASE2_OUTPUT_DIR

PHASE2B_REMAINING_CREDIT_USD = Fraction(35_009_188, 1_000_000)      # $35.009188 remaining
PHASE2B_HARD_BUDGET_CEILING_USD = Fraction(3350, 100)             # $33.50 hard fail-closed cap
PHASE2B_CREDIT_SAFETY_BUFFER_USD = (
    PHASE2B_REMAINING_CREDIT_USD - PHASE2B_HARD_BUDGET_CEILING_USD  # $1.509188 buffer
)
PHASE2B_CANARY_HARD_BUDGET_CAP_USD = Fraction(1, 10)              # $0.10 hard canary cap
PHASE2B_ALLOWED_MODEL = "muse-ember-1.0"
PHASE2B_ALLOWED_MODELS: frozenset[str] = frozenset({PHASE2B_ALLOWED_MODEL})
PHASE2B_EXCLUDED_MODELS: tuple[str, ...] = ("muse-spark-1.3", "muse-wonder-1.0")
PHASE2B_REASONING_EFFORT = "low"
PHASE2B_MAX_COMPLETION_TOKENS = 6144
PHASE2B_SHARD_ROW_COUNT = 720
PHASE2B_SEED_OFFSET_BASE = 10_000

# Option A1 empirical calibration on `muse-ember-1.0` (`#7051`, 8,000 rows):
# $14.866496 / 8,000 = $0.001858312/row; 16,920 unique thms / 8,000 = 2.115 thms/row (1,138.13 thms/USD).
PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW = Fraction(14_866_496, 8_000_000_000)
PHASE2B_OBSERVED_THMS_PER_ROW = Fraction(16_920, 8_000)
PHASE2B_OBSERVED_FILES_PASS_RATE = Fraction(3_766, 8_000)

PHASE2B_JSONL_SAFETY_MAX_BYTES = 2_097_152
PHASE2B_LOCK_FILENAME = "meta_wave2_p2b.lock"
PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS = "partial_verification_failed"
PHASE2B_POST_CANARY_RESUMABLE_STATUSES: frozenset[str] = frozenset(
    {"in_progress", "complete", "halted_ambiguous", "halted_incomplete", "halted_budget"}
)
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_W2_WRITE_HOOK_LOCK = threading.Lock()
_W2_WRITE_HOOK_ORIG: Any = None
_W2_WRITE_HOOK_DIRS: dict[Path, int] = {}

# ---------------------------------------------------------------------------
# Phase-2b 8 Pillars x 3 Sub-Domains = 24 Clean Pure-Init Lean 4.36.0 Shards
# ---------------------------------------------------------------------------

PHASE2B_PILLAR_ORDER: tuple[str, ...] = (
    "discrete_math_algebra",
    "number_theory_crt",
    "coding_constant_weight",
    "rational_ineq_contractions",
    "matrix_subspace_gram",
    "spectral_hadamard_feistel",
    "dag_cas_concurrency",
    "combinatorics_bijections",
)

# Each entry: (shard_suffix, domain_slug, domain_description)
PHASE2B_PILLAR_DOMAINS: dict[str, tuple[tuple[str, str, str], ...]] = {
    "discrete_math_algebra": (
        (
            "discrete_group_ring",
            "p2b_finite_group_ring_cancellations",
            "Finite cyclic/dihedral group actions, inverse cancellations, and Boolean/semiring distributive identities",
        ),
        (
            "discrete_poset_galois",
            "p2b_poset_closure_galois",
            "Finite poset order ideals, Dedekind modular lattice laws, monotone Galois adjunctions, and fixed-point bounds",
        ),
        (
            "discrete_poly_horner",
            "p2b_polynomial_eval_horner",
            "Exact integer polynomial evaluation, Horner factorization correctness, finite difference operators, and degree bounds",
        ),
    ),
    "number_theory_crt": (
        (
            "nt_bezout_gcd",
            "p2b_bezout_euclidean_gcd",
            "Extended Euclidean Bezout certificates, Nat.gcd/lcm product laws, and coprime divisibility cancellation",
        ),
        (
            "nt_crt_inverses",
            "p2b_crt_modular_inverses",
            "Multi-modulus Chinese Remainder Theorem reconstruction uniqueness, modular inverses, and residue bijection bounds",
        ),
        (
            "nt_totient_padic",
            "p2b_totient_fermat_divisibility",
            "Prime-power p-adic divisibility valuation, small-modulus Fermat/Wilson witnesses, and integer Diophantine bounds",
        ),
    ),
    "coding_constant_weight": (
        (
            "coding_const_weight",
            "p2b_constant_weight_hamming",
            "Constant-weight binary/ternary Hamming distance evenness, cleared-denominator Johnson bounds, and weight invariants",
        ),
        (
            "coding_syndrome_gf",
            "p2b_linear_parity_syndrome",
            "Linear GF(2)/GF(3) generator-parity orthogonality (H*G^T=0), syndrome linearity, and single-error detection",
        ),
        (
            "coding_gray_cyclic",
            "p2b_gray_cyclic_crc_codes",
            "Binary reflected Gray code unit-Hamming step bijection, cyclic rotation invariance, and CRC remainder divisibility",
        ),
    ),
    "rational_ineq_contractions": (
        (
            "ineq_cauchy_amgm",
            "p2b_cauchy_holder_amgm",
            "Cleared-denominator integer/natural Cauchy-Schwarz, discrete AM-GM/Chebyshev, and finite Jensen convexity inequalities",
        ),
        (
            "ineq_banach_contr",
            "p2b_banach_contraction_iter",
            "Cleared-denominator Lipschitz contraction (q*d(f x,f y)<=p*d(x,y)), geometric tail bounds, and fixed-point uniqueness",
        ),
        (
            "ineq_interval_mono",
            "p2b_interval_newton_monotone",
            "Exact integer-endpoint interval enclosure soundness, bisection width halving, and monotone bracket preservation",
        ),
    ),
    "matrix_subspace_gram": (
        (
            "matrix_trace_transp",
            "p2b_matrix_trace_transpose",
            "Small-rank integer matrix multiplication associativity, transpose reversal (A*B)^T=B^T*A^T, and cyclic trace identity",
        ),
        (
            "matrix_gram_psd",
            "p2b_gram_psd_orthogonality",
            "Gram matrix G=A^T*A symmetry and PSD non-negativity (v^T G v >= 0), Lagrange identity, and orthogonal splits",
        ),
        (
            "matrix_nullspace_schur",
            "p2b_nullspace_rank_kernel",
            "Linear kernel subspace closure, idempotent projection split (x=Px+(x-Px)), and cleared-denominator Schur identities",
        ),
    ),
    "spectral_hadamard_feistel": (
        (
            "spectral_walsh_hadamard",
            "p2b_walsh_hadamard_parseval",
            "Discrete Walsh-Hadamard transform involution (H^2=N*I), Parseval energy conservation, and orthogonal row inner products",
        ),
        (
            "spectral_feistel_arx",
            "p2b_feistel_arx_bijection",
            "Multi-round balanced Feistel and ARX BitVec/modular add-rotate-xor invertible roundtrip bijections for arbitrary keys",
        ),
        (
            "spectral_bitpack_morton",
            "p2b_bitpack_morton_varint",
            "Bit-field pack/unpack roundtrips, Morton Z-order interleaving bijections, and prefix-free zigzag/varint invertibility",
        ),
    ),
    "dag_cas_concurrency": (
        (
            "conc_dag_toposort",
            "p2b_dag_toposort_acyclic",
            "Finite DAG edge orientation soundness, topological rank strict monotonicity (u->v => r(u)<r(v)), and path acyclicity",
        ),
        (
            "conc_cas_epoch",
            "p2b_cas_linearizability_aba",
            "CAS version-tagged ABA-prevention invariants, monotonic epoch counters, and bounded lock-free ring-buffer indices",
        ),
        (
            "conc_merkle_mvcc",
            "p2b_merkle_mvcc_snapshot",
            "Deterministic Merkle tree inclusion/tamper sensitivity, MVCC snapshot visibility monotonicity, and vector-clock causality",
        ),
    ),
    "combinatorics_bijections": (
        (
            "comb_catalan_dyck",
            "p2b_catalan_dyck_bijections",
            "Dyck path non-negativity, balanced parenthesis prefix bounds, and binary-tree-to-Dyck Catalan structural bijections",
        ),
        (
            "comb_stirling_derang",
            "p2b_stirling_derangement_rec",
            "Pascal/Vandermonde/Hockey-stick binomial identities, derangement recurrences, and sign-reversing involution cancellations",
        ),
        (
            "comb_hall_matching",
            "p2b_hall_pigeonhole_matching",
            "Finite pigeonhole counting bounds, bipartite degree-regularity/Hall neighborhood witnesses, and partition conjugate involutions",
        ),
    ),
}

# 13 coprime proof angles ensuring diverse theorem families across every domain.
PHASE2B_PROOF_ANGLES: tuple[tuple[str, str], ...] = (
    ("exact_conservation_sum", "prove an exact structural-induction sum or weight conservation invariant"),
    ("cleared_denom_ineq", "prove a cleared-denominator Int/Nat inequality without floating-point division"),
    ("bijective_roundtrip", "define explicit encode/decode maps and prove exact roundtrip invertibility"),
    ("sharp_monotonicity_bound", "prove monotone order preservation and an explicit sharp upper/lower bound"),
    ("idempotent_projection_kernel", "prove projection idempotence, kernel closure, or orthogonal complement split"),
    ("constructive_witness_repair", "exhibit a concrete counterexample witness refuting an unguarded claim and prove the repaired statement"),
    ("homomorphic_composition", "prove an algebraic, matrix, or transition homomorphism composition law"),
    ("decidable_cert_soundness", "define a computable Bool checker and prove soundness (checker x = true -> Prop)"),
    ("inductive_step_invariant", "define a deterministic transition step and prove invariant preservation over traces"),
    ("primal_dual_tight_bound", "prove a weak primal-vs-dual bound paired with a concrete tightness witness"),
    ("modular_coprime_cancel", "prove a modular congruence, Bezout cancellation, or parity preservation theorem"),
    ("spectral_energy_orthogonality", "prove an orthogonal inner-product cancellation or Parseval energy-conservation law"),
    ("acyclic_monotone_rank", "prove strict rank/epoch monotonicity or tamper sensitivity over finite DAGs or logs"),
)


def _build_phase2b_specs() -> tuple[W2.BatchSpec, ...]:
    """Build 24 round-robin pillar-interleaved Phase-2b BatchSpecs (17,280 rows, 100% muse-ember-1.0)."""
    specs: list[W2.BatchSpec] = []
    seed_cursor = PHASE2B_SEED_OFFSET_BASE
    max_per_pillar = max(len(PHASE2B_PILLAR_DOMAINS[p]) for p in PHASE2B_PILLAR_ORDER)
    for round_idx in range(max_per_pillar):
        for pillar in PHASE2B_PILLAR_ORDER:
            dom_list = PHASE2B_PILLAR_DOMAINS[pillar]
            if round_idx >= len(dom_list):
                continue
            shard_suffix, dom_slug, dom_desc = dom_list[round_idx]
            specs.append(
                W2.BatchSpec(
                    batch_key=f"track_b_p2b_ember_{shard_suffix}",
                    track="track_b",
                    model=PHASE2B_ALLOWED_MODEL,
                    reasoning_effort=PHASE2B_REASONING_EFFORT,
                    max_completion_tokens=PHASE2B_MAX_COMPLETION_TOKENS,
                    count=PHASE2B_SHARD_ROW_COUNT,
                    purpose_summary=f"Phase-2b Ember (low@6144) {pillar}: {dom_desc}",
                    seed_offset=seed_cursor,
                    track_b_mode="lean",
                    phase=2,
                    pillar=pillar,
                )
            )
            seed_cursor += PHASE2B_SHARD_ROW_COUNT
    return tuple(specs)


PHASE2B_BATCH_SPECS: tuple[W2.BatchSpec, ...] = _build_phase2b_specs()
PHASE2B_SHARD_KEY_SET: frozenset[str] = frozenset(s.batch_key for s in PHASE2B_BATCH_SPECS)
_SPEC_DOMAIN_MAP: dict[str, tuple[str, str, str]] = {
    f"track_b_p2b_ember_{suffix}": (pillar, dom_slug, dom_desc)
    for pillar in PHASE2B_PILLAR_ORDER
    for suffix, dom_slug, dom_desc in PHASE2B_PILLAR_DOMAINS[pillar]
}

TRACK_B_PHASE2B_LEAN_SYSTEM_PROMPT = (
    "You are a Lean 4.36.0 formal verification teacher synthesizing standalone Pure-Init "
    "theorems for clean-room `leanchecker --fresh` (zero custom axioms; target `[]`). "
    "Output ONLY valid JSON matching the schema with `kind=\"lean4_pure_init\"`. "
    "HARD KERNEL RULES for `lean4_code`: ZERO `import` (Pure Init ONLY — NO Mathlib/Std/Batteries/"
    "`ring`/`linarith`/`norm_num`/`Finset`/`Real`), ZERO `sorry`/`admit`/`axiom`/`native_decide`/"
    "`bv_decide`/`#eval`/`#reduce`/`unsafe`/`implemented_by`/`extern`/`run_cmd`/`elab`/`macro`/"
    "`syntax`/`set_option`/`partial`/`opaque`, and NO vacuous `: True`. "
    "Use ONLY Lean 4.36.0 Init types (`Nat`, `Int`, `Bool`, `List`, `Array`, `BitVec`, `Fin`, "
    "custom `inductive`/`structure`) and core tactics (`omega`, `simp`, `decide`, `rfl`, "
    "`induction`, `cases`, `rw`, `exact`, `constructor`). Every `target_theorems` entry must be a "
    "complete `theorem` in `lean4_code`. Keep `reasoning_trace` <= 80 words so JSON never truncates."
)

# ---------------------------------------------------------------------------
# Strict HOLD_PRIVATE_TOS 0700/0600 I/O & Permission Auditors
# ---------------------------------------------------------------------------


def _fchmod_nofollow(path: Path, mode: int, *, is_dir: bool) -> None:
    """Apply fchmod without following symlinks to eliminate chmod TOCTOU races."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
    if is_dir:
        flags |= os.O_DIRECTORY
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if is_dir and not stat.S_ISDIR(st.st_mode):
            raise W2.SecurityGuardError("ERR_PHASE2B_DIR_INVALID", f"not a directory: {path.name}")
        if (not is_dir) and not stat.S_ISREG(st.st_mode):
            raise W2.SecurityGuardError("ERR_PHASE2B_NON_REGULAR", f"not a regular file: {path.name}")
        os.fchmod(fd, mode)
    finally:
        os.close(fd)


def ensure_private_dir_0700(dir_path: Path) -> None:
    """Create dir_path atomically at mode 0700 without following symlinks."""
    leaf = dir_path.name
    if not leaf or leaf in (".", ".."):
        fd = W2._ensure_dirs_nofollow(dir_path)
        try:
            os.fchmod(fd, 0o700)
        finally:
            os.close(fd)
        return
    parent_fd = W2._ensure_dirs_nofollow(dir_path.parent)
    fd = -1
    try:
        try:
            os.mkdir(leaf, 0o700, dir_fd=parent_fd)
        except FileExistsError:
            pass
        fd = os.open(
            leaf,
            os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC,
            dir_fd=parent_fd,
        )
        st = os.fstat(fd)
        if not stat.S_ISDIR(st.st_mode):
            raise W2.SecurityGuardError("ERR_PHASE2B_DIR_INVALID", f"not a directory: {leaf}")
        os.fchmod(fd, 0o700)
    except OSError as exc:
        raise W2.SafeIOError(
            "ERR_DIR_CREATE_FAILED",
            f"cannot safely create private directory {leaf}: {exc.strerror}",
        ) from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(parent_fd)


def _path_is_under_private_roots(path: Path, roots: Sequence[Path]) -> bool:
    try:
        p_res = path.expanduser().resolve()
    except OSError:
        return False
    return any(p_res == r or r in p_res.parents for r in roots)


@contextmanager
def _enforce_private_0600_w2_writes(output_dir: Path) -> Iterator[None]:
    """Force mode=0o600 directly into os.open/fchmod for ALL W2 atomic writes inside output_dir (P2-6R)."""
    global _W2_WRITE_HOOK_ORIG
    out_res = output_dir.expanduser().resolve()
    with _W2_WRITE_HOOK_LOCK:
        if _W2_WRITE_HOOK_ORIG is None:
            orig_fn = W2.write_lf_file_atomic
            _W2_WRITE_HOOK_ORIG = orig_fn

            def _private_0600_write_lf_file_atomic(path: Path, data: bytes, *, mode: int = 0o644) -> None:
                with _W2_WRITE_HOOK_LOCK:
                    roots = tuple(_W2_WRITE_HOOK_DIRS.keys())
                eff_mode = 0o600 if _path_is_under_private_roots(path, roots) else mode
                orig_fn(path, data, mode=eff_mode)

            W2.write_lf_file_atomic = _private_0600_write_lf_file_atomic
        _W2_WRITE_HOOK_DIRS[out_res] = _W2_WRITE_HOOK_DIRS.get(out_res, 0) + 1
    try:
        yield
    finally:
        with _W2_WRITE_HOOK_LOCK:
            rem = _W2_WRITE_HOOK_DIRS.get(out_res, 1) - 1
            if rem <= 0:
                _W2_WRITE_HOOK_DIRS.pop(out_res, None)
            else:
                _W2_WRITE_HOOK_DIRS[out_res] = rem
            if not _W2_WRITE_HOOK_DIRS and _W2_WRITE_HOOK_ORIG is not None:
                W2.write_lf_file_atomic = _W2_WRITE_HOOK_ORIG
                _W2_WRITE_HOOK_ORIG = None


def write_private_0600_atomic(path: Path, data: bytes) -> None:
    """Atomically write LF-only file at mode 0600 via os.open(..., 0o600) inside a 0700 parent dir."""
    ensure_private_dir_0700(path.parent)
    try:
        W2.write_lf_file_atomic(path, data, mode=0o600)
    finally:
        try:
            st = os.lstat(path)
        except OSError:
            st = None
        if st is not None and stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode) != 0o600:
            try:
                _fchmod_nofollow(path, 0o600, is_dir=False)
            except (OSError, W2.Wave2Error):
                pass


def save_private_0600_json(path: Path, obj: Any) -> None:
    """Atomically write pretty canonical LF-only JSON at mode 0600."""
    ensure_private_dir_0700(path.parent)
    try:
        W2.save_json_pretty_lf(path, obj, mode=0o600)
    finally:
        try:
            st = os.lstat(path)
        except OSError:
            st = None
        if st is not None and stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode) != 0o600:
            try:
                _fchmod_nofollow(path, 0o600, is_dir=False)
            except (OSError, W2.Wave2Error):
                pass


def repair_private_tree_0600_nofollow(output_dir: Path) -> tuple[int, int]:
    """Best-effort no-symlink chmod repair (0700 dirs, 0600 regular files) for try/finally guards."""
    dirs_tightened = 0
    files_tightened = 0
    try:
        root_st = os.lstat(output_dir)
    except OSError:
        return 0, 0
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        return 0, 0
    if stat.S_IMODE(root_st.st_mode) != 0o700:
        try:
            _fchmod_nofollow(output_dir, 0o700, is_dir=True)
            dirs_tightened += 1
        except (OSError, W2.Wave2Error):
            pass

    stack: list[Path] = [output_dir]
    while stack:
        cur_dir = stack.pop()
        try:
            entries = sorted(cur_dir.iterdir(), key=lambda p: p.name)
        except OSError:
            continue
        for entry in entries:
            try:
                st = os.lstat(entry)
            except OSError:
                continue
            if stat.S_ISLNK(st.st_mode):
                continue
            if stat.S_ISDIR(st.st_mode):
                if stat.S_IMODE(st.st_mode) != 0o700:
                    try:
                        _fchmod_nofollow(entry, 0o700, is_dir=True)
                        dirs_tightened += 1
                    except (OSError, W2.Wave2Error):
                        pass
                stack.append(entry)
            elif stat.S_ISREG(st.st_mode):
                if stat.S_IMODE(st.st_mode) != 0o600:
                    try:
                        _fchmod_nofollow(entry, 0o600, is_dir=False)
                        files_tightened += 1
                    except (OSError, W2.Wave2Error):
                        pass
    return dirs_tightened, files_tightened


def enforce_and_verify_private_0600(
    output_dir: Path,
    *,
    fix_created_files: bool = False,
) -> dict[str, Any]:
    """Enforce/verify strict HOLD_PRIVATE_TOS permissions: 0700 dirs, 0600 regular files, 0 symlinks."""
    W2.require(
        output_dir.exists() and output_dir.is_dir() and (not output_dir.is_symlink()),
        "ERR_PHASE2B_DIR_INVALID",
        f"Phase-2b output directory {output_dir.name!r} missing or invalid",
        W2.SecurityGuardError,
    )
    dirs_tightened = 0
    files_tightened = 0
    root_mode = stat.S_IMODE(os.lstat(output_dir).st_mode)
    if fix_created_files and root_mode != 0o700:
        _fchmod_nofollow(output_dir, 0o700, is_dir=True)
        dirs_tightened += 1
        root_mode = stat.S_IMODE(os.lstat(output_dir).st_mode)
    W2.require(
        root_mode == 0o700,
        "ERR_PHASE2B_DIR_MODE",
        f"Phase-2b directory {output_dir.name} must have mode 0700, got {oct(root_mode)}",
        W2.SecurityGuardError,
    )

    dirs_checked = 1
    files_checked = 0
    non600_files: list[str] = []
    non700_dirs: list[str] = []
    stack: list[tuple[Path, str]] = [(output_dir, ".")]
    while stack:
        cur_dir, rel_dir = stack.pop()
        for entry in sorted(cur_dir.iterdir(), key=lambda p: p.name):
            rel = entry.name if rel_dir == "." else f"{rel_dir}/{entry.name}"
            st = os.lstat(entry)
            if stat.S_ISLNK(st.st_mode):
                raise W2.SecurityGuardError(
                    "ERR_PHASE2B_SYMLINK",
                    f"symlink forbidden in Phase-2b directory: {rel}",
                )
            if stat.S_ISDIR(st.st_mode):
                if fix_created_files and stat.S_IMODE(st.st_mode) != 0o700:
                    _fchmod_nofollow(entry, 0o700, is_dir=True)
                    dirs_tightened += 1
                    st = os.lstat(entry)
                dirs_checked += 1
                if stat.S_IMODE(st.st_mode) != 0o700:
                    non700_dirs.append(f"{rel}:{oct(stat.S_IMODE(st.st_mode))}")
                stack.append((entry, rel))
            elif stat.S_ISREG(st.st_mode):
                if fix_created_files and stat.S_IMODE(st.st_mode) != 0o600:
                    _fchmod_nofollow(entry, 0o600, is_dir=False)
                    files_tightened += 1
                    st = os.lstat(entry)
                files_checked += 1
                if stat.S_IMODE(st.st_mode) != 0o600:
                    non600_files.append(f"{rel}:{oct(stat.S_IMODE(st.st_mode))}")
            else:
                raise W2.SecurityGuardError(
                    "ERR_PHASE2B_NON_REGULAR",
                    f"non-regular file forbidden in Phase-2b directory: {rel}",
                )

    W2.require(
        len(non700_dirs) == 0,
        "ERR_PHASE2B_NON700_DIR",
        f"Phase-2b subdirs must be mode 0700: {', '.join(non700_dirs[:5])}",
        W2.SecurityGuardError,
    )
    W2.require(
        len(non600_files) == 0,
        "ERR_PHASE2B_NON600_PERMISSIONS",
        f"Phase-2b files must be mode 0600 (HOLD_PRIVATE_TOS): {', '.join(non600_files[:5])}",
        W2.SecurityGuardError,
    )
    out: dict[str, Any] = {
        "output_dir_mode": "0700",
        "dirs_checked": dirs_checked,
        "files_checked": files_checked,
        "non_700_dirs": 0,
        "non_600_files": 0,
    }
    if fix_created_files:
        out["dirs_tightened_to_0700"] = dirs_tightened
        out["files_tightened_to_0600"] = files_tightened
    return out


def _ensure_phase2b_tree_0700(output_dir: Path) -> None:
    for sub in (
        output_dir,
        output_dir / "inputs",
        output_dir / "results_chat",
        output_dir / "verified_outputs",
    ):
        ensure_private_dir_0700(sub)


# ---------------------------------------------------------------------------
# Phase-2b Request Generation & Model / Budget / Isolation Guards
# ---------------------------------------------------------------------------


def generate_phase2b_requests(spec: W2.BatchSpec) -> list[dict[str, Any]]:
    """Deterministically generate Lean 4.36.0 Phase-2b requests for one 100% ember shard."""
    W2.require(
        spec.phase == 2
        and spec.track == "track_b"
        and spec.track_b_mode == "lean"
        and spec.model == PHASE2B_ALLOWED_MODEL
        and spec.reasoning_effort == PHASE2B_REASONING_EFFORT
        and spec.max_completion_tokens == PHASE2B_MAX_COMPLETION_TOKENS,
        "ERR_PHASE2B_SPEC_PARAMS",
        f"invalid Phase-2b spec {spec.batch_key!r}: must be 100% {PHASE2B_ALLOWED_MODEL} low@{PHASE2B_MAX_COMPLETION_TOKENS}",
        W2.SchemaValidationError,
    )
    W2.require(
        spec.batch_key in _SPEC_DOMAIN_MAP,
        "ERR_PHASE2B_UNKNOWN_SHARD",
        f"unknown Phase-2b shard {spec.batch_key!r}",
        W2.SchemaValidationError,
    )
    pillar_slug, dom_slug, dom_desc = _SPEC_DOMAIN_MAP[spec.batch_key]
    short_slug = dom_slug[4:13] if dom_slug.startswith("p2b_") else dom_slug[:9]
    n_angles = len(PHASE2B_PROOF_ANGLES)
    rows: list[dict[str, Any]] = []
    for local_idx in range(spec.count):
        g_idx = spec.seed_offset + local_idx
        variant = g_idx // PHASE2B_SHARD_ROW_COUNT
        angle_slug, angle_desc = PHASE2B_PROOF_ANGLES[(g_idx + local_idx) % n_angles]
        param_k = 2 + (g_idx % 19)
        param_m = 3 + ((g_idx // 19) % 17)
        rec_id = f"{spec.batch_key}:{g_idx:05d}"
        thm_prefix = f"w2p2b_{short_slug}_{g_idx:05d}"
        user_msg = (
            f"Synthesize Phase-2b Pure-Init Lean 4.36.0 record `{rec_id}`.\n"
            f"- Kind: `lean4_pure_init`, difficulty: `foundation`, pillar: `{pillar_slug}`, "
            f"domain: `{dom_slug}` ({dom_desc})\n"
            f"- Angle: `{angle_slug}` ({angle_desc}); seed #{g_idx:05d}, variant #{variant}, "
            f"parameters (k={param_k}, m={param_m})\n"
            f"- Name primary theorem `{thm_prefix}_main` (optional helpers `{thm_prefix}_aux*`).\n"
            f"- Prove a non-trivial, non-vacuous, zero-import Lean 4.36.0 theorem (never `a = a` or "
            f"`a + 0 = a`; target `[]` axioms) passing `lean` and `leanchecker --fresh`."
        )
        rows.append(
            {
                "custom_id": rec_id,
                "method": "POST",
                "url": "/v1/chat/completions",
                "body": {
                    "model": spec.model,
                    "reasoning_effort": spec.reasoning_effort,
                    "max_completion_tokens": spec.max_completion_tokens,
                    "response_format": W2.TRACK_B_RESPONSE_SCHEMA,
                    "messages": [
                        {"role": "system", "content": TRACK_B_PHASE2B_LEAN_SYSTEM_PROMPT},
                        {"role": "user", "content": user_msg},
                    ],
                },
            }
        )
    return rows


def validate_phase2b_model_lock(
    specs: Sequence[W2.BatchSpec],
    exclude_models: Sequence[str] | str | None = None,
) -> tuple[str, ...]:
    """Fail-closed lock ensuring 100% muse-ember-1.0 with wonder and spark blocked."""
    eff_exclude = PHASE2B_EXCLUDED_MODELS if exclude_models is None else exclude_models
    excluded = W2.parse_exclude_models(eff_exclude)
    excluded_set = frozenset(excluded)
    if PHASE2B_ALLOWED_MODEL in excluded_set:
        raise W2.SchemaValidationError(
            "ERR_NO_ACTIVE_SHARDS",
            f"excluding {PHASE2B_ALLOWED_MODEL} leaves 0 active Phase-2b shards",
        )
    for blocked in PHASE2B_EXCLUDED_MODELS:
        W2.require(
            blocked in excluded_set,
            "ERR_PHASE2B_MODEL_LOCK",
            f"Phase-2b is locked to 100% {PHASE2B_ALLOWED_MODEL}; {blocked} must remain excluded",
            W2.SecurityGuardError,
        )
    W2.require(
        len(specs) > 0,
        "ERR_NO_ACTIVE_SHARDS",
        "at least one Phase-2b shard is required",
        W2.SchemaValidationError,
    )
    for spec in specs:
        W2.require(
            spec.model == PHASE2B_ALLOWED_MODEL,
            "ERR_PHASE2B_MODEL_LOCK",
            f"Phase-2b shard {spec.batch_key!r} has model {spec.model!r}; only {PHASE2B_ALLOWED_MODEL!r} allowed",
            W2.SecurityGuardError,
        )
    return excluded


def validate_phase2b_budget_caps(
    *,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    canary_mode: bool = False,
) -> None:
    """Enforce fail-closed $33.50 hard ceiling (<= $35.009188 balance) and $0 Track A."""
    W2.require(
        max_budget_usd > 0,
        "ERR_NONPOSITIVE_BUDGET",
        "max_budget_usd must be positive",
        W2.BudgetCapExceededError,
    )
    W2.require(
        max_budget_usd <= PHASE2B_HARD_BUDGET_CEILING_USD,
        "ERR_PHASE2B_BUDGET_CEILING",
        (
            f"Phase-2b max budget (${W2.fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
            f"hard ceiling ${W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 2)} "
            f"(credit remaining ${W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6)})"
        ),
        W2.BudgetCapExceededError,
    )
    W2.require(
        max_budget_usd <= PHASE2B_REMAINING_CREDIT_USD,
        "ERR_BUDGET_EXCEEDS_CREDIT",
        (
            f"Phase-2b max budget (${W2.fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
            f"remaining Meta credit (${W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6)})"
        ),
        W2.BudgetCapExceededError,
    )
    W2.require(
        track_a_cap_usd == Fraction(0),
        "ERR_PHASE2B_TRACK_A_FORBIDDEN",
        f"Phase-2b Track A cap must be $0.00 (got ${W2.fraction_to_usd_str(track_a_cap_usd, 6)})",
        W2.BudgetCapExceededError,
    )
    W2.require(
        track_b_cap_usd <= PHASE2B_HARD_BUDGET_CEILING_USD,
        "ERR_PHASE2B_BUDGET_CEILING",
        (
            f"Phase-2b track_b_cap (${W2.fraction_to_usd_str(track_b_cap_usd, 6)}) exceeds "
            f"hard ceiling ${W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 2)}"
        ),
        W2.BudgetCapExceededError,
    )
    W2.require(
        track_b_cap_usd <= max_budget_usd,
        "ERR_PHASE2B_TRACK_B_EXCEEDS_MAX_BUDGET",
        (
            f"Phase-2b track_b_cap (${W2.fraction_to_usd_str(track_b_cap_usd, 6)}) exceeds "
            f"max_budget_usd (${W2.fraction_to_usd_str(max_budget_usd, 6)})"
        ),
        W2.BudgetCapExceededError,
    )
    if canary_mode:
        W2.require(
            max_budget_usd <= PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
            "ERR_PHASE2B_CANARY_BUDGET_CEILING",
            (
                f"Phase-2b canary max budget (${W2.fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
                f"hard canary ceiling ${W2.fraction_to_usd_str(PHASE2B_CANARY_HARD_BUDGET_CAP_USD, 2)}"
            ),
            W2.BudgetCapExceededError,
        )


def require_phase2b_dirs_disjoint(
    output_dir: Path,
    phase1_dir: Path,
    phase2a1_dir: Path,
) -> None:
    """Fail-closed guard ensuring staged_phase2b is strictly disjoint from Phase-1 and Phase-2 A1."""
    out_res = output_dir.expanduser().resolve()
    for label, prior_dir in (("Phase-1", phase1_dir), ("Phase-2 A1", phase2a1_dir)):
        prior_res = prior_dir.expanduser().resolve()
        W2.require(
            out_res != prior_res
            and (not out_res.is_relative_to(prior_res))
            and (not prior_res.is_relative_to(out_res)),
            "ERR_PHASE2B_OUTPUT_DIR_COLLISION",
            f"Phase-2b output_dir must be strictly disjoint from {label} dir",
            W2.SecurityGuardError,
        )


# ---------------------------------------------------------------------------
# Strict Dual-Phase Zero-Overlap Proof (Phase-1 + Phase-2 Option A1)
# ---------------------------------------------------------------------------

_THM_PREFIX_RE = re.compile(r"`(w2(?:p2b?)?_[A-Za-z0-9_]+?)_main`")
_P2B_SKEL_THM_RE = re.compile(r"`w2(?:p2b?)?_[A-Za-z0-9_*]+`")


def compute_phase2b_domain_angle_skeleton_sha256(req: Mapping[str, Any]) -> str:
    """Hash domain/pillar/angle skeleton after stripping per-row seed/variant/params and theorem prefix."""
    body = req.get("body")
    W2.require(isinstance(body, Mapping), "ERR_REQ_BODY", "request missing body object", W2.SchemaValidationError)
    msgs = body.get("messages")
    W2.require(isinstance(msgs, list) and len(msgs) > 0, "ERR_EMPTY_MESSAGES", "request missing messages", W2.SchemaValidationError)
    last_msg = msgs[-1]
    W2.require(isinstance(last_msg, Mapping), "ERR_EMPTY_MESSAGES", "last message must be object", W2.SchemaValidationError)
    user_text = str(last_msg.get("content", ""))
    user_lines = user_text.splitlines()
    skel = "\n".join(user_lines[1:]) if len(user_lines) > 1 else user_text
    for pat, repl in W2._SKELETON_STRIP_PATTERNS:
        skel = pat.sub(repl, skel)
    skel = _P2B_SKEL_THM_RE.sub("`<THM>`", skel)
    return W2.sha256_bytes(W2.canonical_json_bytes({"user_skeleton_norm": " ".join(skel.split())}))


def _extract_thm_prefix(req: Mapping[str, Any]) -> str | None:
    body = req.get("body")
    if not isinstance(body, Mapping):
        return None
    msgs = body.get("messages")
    if not isinstance(msgs, list) or not msgs:
        return None
    last = msgs[-1]
    if not isinstance(last, Mapping):
        return None
    text = str(last.get("content", ""))
    m = _THM_PREFIX_RE.search(text)
    return m.group(1) if m else None


def _ingest_spec_and_disk_inputs(
    *,
    canonical_specs: Sequence[W2.BatchSpec],
    inputs_dir: Path,
    require_disk_inputs: bool,
    dir_label: str,
    cids: set[str],
    raw_hashes: set[str],
    norm_hashes: set[str],
    user_body_hashes: set[str],
    skeleton_hashes: set[str],
    thm_prefixes: set[str],
) -> tuple[int, int, int]:
    canonical_cnt = 0
    for spec in canonical_specs:
        for req in W2.generate_batch_requests(spec):
            canonical_cnt += 1
            cids.add(str(req["custom_id"]))
            rh, nh, uh = W2.compute_request_prompt_hashes(req)
            raw_hashes.add(rh)
            norm_hashes.add(nh)
            user_body_hashes.add(uh)
            skeleton_hashes.add(W2.compute_request_prompt_skeleton_sha256(req))
            tp = _extract_thm_prefix(req)
            if tp is not None:
                thm_prefixes.add(tp)

    disk_files = 0
    disk_rows = 0
    if inputs_dir.is_dir():
        jsonl_paths = sorted(p for p in inputs_dir.iterdir() if p.is_file() and p.name.endswith(".jsonl"))
        if require_disk_inputs:
            W2.require(
                len(jsonl_paths) > 0,
                "ERR_PRIOR_DIR_INVALID",
                f"{dir_label} inputs directory {inputs_dir.name} contains 0 .jsonl files",
                W2.StateResumeError,
            )
        for jp in jsonl_paths:
            raw_bytes = W2.read_regular_file_bytes(jp)
            W2.require(b"\r" not in raw_bytes, "ERR_CRLF", f"{dir_label} input {jp.name} contains CR", W2.SafeIOError)
            try:
                text = raw_bytes.decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                raise W2.SafeIOError("ERR_FILE_NON_UTF8", f"{dir_label} input {jp.name} invalid UTF-8") from exc
            disk_files += 1
            for ln in text.splitlines():
                s = ln.strip()
                if not s:
                    continue
                parsed = W2.parse_json_strict_text(s)
                W2.require(isinstance(parsed, Mapping), "ERR_REQ_TYPE", f"non-object row in {jp.name}", W2.SchemaValidationError)
                cid = str(parsed.get("custom_id", ""))
                if cid:
                    cids.add(cid)
                rh, nh, uh = W2.compute_request_prompt_hashes(parsed)
                raw_hashes.add(rh)
                norm_hashes.add(nh)
                user_body_hashes.add(uh)
                skeleton_hashes.add(W2.compute_request_prompt_skeleton_sha256(parsed))
                tp = _extract_thm_prefix(parsed)
                if tp is not None:
                    thm_prefixes.add(tp)
                disk_rows += 1
    elif require_disk_inputs:
        raise W2.StateResumeError("ERR_PRIOR_DIR_INVALID", f"{dir_label} inputs directory missing")
    return canonical_cnt, disk_files, disk_rows


def load_prior_wave_prompt_index(
    *,
    phase1_dir: Path,
    phase2a1_dir: Path,
    require_disk_inputs: bool = True,
) -> dict[str, Any]:
    """Read-only index of ALL Phase-1 (`staged/inputs`) and Phase-2 A1 (`staged_phase2/inputs`) prompts."""
    cids: set[str] = set()
    raw_hashes: set[str] = set()
    norm_hashes: set[str] = set()
    user_body_hashes: set[str] = set()
    skeleton_hashes: set[str] = set()
    thm_prefixes: set[str] = set()

    p1_can, p1_files, p1_disk = _ingest_spec_and_disk_inputs(
        canonical_specs=W2.ALL_BATCH_SPECS,
        inputs_dir=phase1_dir / "inputs",
        require_disk_inputs=require_disk_inputs,
        dir_label="Phase-1",
        cids=cids,
        raw_hashes=raw_hashes,
        norm_hashes=norm_hashes,
        user_body_hashes=user_body_hashes,
        skeleton_hashes=skeleton_hashes,
        thm_prefixes=thm_prefixes,
    )
    p2_can, p2_files, p2_disk = _ingest_spec_and_disk_inputs(
        canonical_specs=W2.PHASE2_BATCH_SPECS,
        inputs_dir=phase2a1_dir / "inputs",
        require_disk_inputs=require_disk_inputs,
        dir_label="Phase-2 A1",
        cids=cids,
        raw_hashes=raw_hashes,
        norm_hashes=norm_hashes,
        user_body_hashes=user_body_hashes,
        skeleton_hashes=skeleton_hashes,
        thm_prefixes=thm_prefixes,
    )
    set_digest = W2.sha256_bytes(W2.canonical_json_bytes(sorted(norm_hashes)))
    return {
        "custom_ids": frozenset(cids),
        "raw_hashes": frozenset(raw_hashes),
        "norm_hashes": frozenset(norm_hashes),
        "user_body_hashes": frozenset(user_body_hashes),
        "skeleton_hashes": frozenset(skeleton_hashes),
        "thm_prefixes": frozenset(thm_prefixes),
        "phase1_canonical_count": p1_can,
        "phase1_disk_files_loaded": p1_files,
        "phase1_disk_rows_loaded": p1_disk,
        "phase2_a1_canonical_count": p2_can,
        "phase2_a1_disk_files_loaded": p2_files,
        "phase2_a1_disk_rows_loaded": p2_disk,
        "prior_total_unique_custom_ids": len(cids),
        "prior_total_unique_norm_hashes": len(norm_hashes),
        "prior_total_unique_skeleton_hashes": len(skeleton_hashes),
        "prior_total_unique_thm_prefixes": len(thm_prefixes),
        "prior_prompt_set_sha256": set_digest,
    }


def assert_zero_phase2b_prior_overlap(
    reqs_by_shard: Mapping[str, Sequence[Mapping[str, Any]]],
    prior_index: Mapping[str, Any],
) -> dict[str, Any]:
    """Fail-closed proof of 0 overlap across custom_id, prompt body, skeleton, and theorem prefix vs Phase-1 & A1."""
    prior_cids: frozenset[str] = prior_index["custom_ids"]
    prior_raw: frozenset[str] = prior_index["raw_hashes"]
    prior_norm: frozenset[str] = prior_index["norm_hashes"]
    prior_user: frozenset[str] = prior_index["user_body_hashes"]
    prior_skel: frozenset[str] = prior_index["skeleton_hashes"]
    prior_thms: frozenset[str] = prior_index["thm_prefixes"]

    p2b_cids: set[str] = set()
    p2b_norm: set[str] = set()
    p2b_user: set[str] = set()
    p2b_skel: set[str] = set()
    p2b_da_skel: set[str] = set()
    p2b_thms: set[str] = set()
    p2b_total = 0

    for shard_name in sorted(reqs_by_shard.keys()):
        for req in reqs_by_shard[shard_name]:
            p2b_total += 1
            cid = str(req.get("custom_id", ""))
            W2.require(
                cid not in prior_cids,
                "ERR_PHASE2B_PRIOR_CUSTOM_ID_OVERLAP",
                f"Phase-2b custom_id {cid!r} collides with Phase-1 or Phase-2 A1",
                W2.SchemaValidationError,
            )
            W2.require(
                cid not in p2b_cids,
                "ERR_CROSS_SHARD_DUP_CUSTOM_ID",
                f"duplicate Phase-2b custom_id {cid!r} across shards",
                W2.SchemaValidationError,
            )
            p2b_cids.add(cid)

            rh, nh, uh = W2.compute_request_prompt_hashes(req)
            W2.require(
                rh not in prior_raw and nh not in prior_norm and uh not in prior_user,
                "ERR_PHASE2B_PRIOR_PROMPT_OVERLAP",
                f"Phase-2b prompt for {cid!r} collides with Phase-1 or Phase-2 A1",
                W2.SchemaValidationError,
            )
            sk_h = W2.compute_request_prompt_skeleton_sha256(req)
            da_sk_h = compute_phase2b_domain_angle_skeleton_sha256(req)
            W2.require(
                sk_h not in prior_skel and da_sk_h not in prior_skel,
                "ERR_PHASE2B_PRIOR_SKELETON_OVERLAP",
                f"Phase-2b skeleton for {cid!r} collides with Phase-1 or Phase-2 A1",
                W2.SchemaValidationError,
            )
            W2.require(
                nh not in p2b_norm and uh not in p2b_user,
                "ERR_CROSS_SHARD_DUP_PROMPT",
                f"duplicate Phase-2b prompt body for {cid!r} across shards",
                W2.SchemaValidationError,
            )

            tp = _extract_thm_prefix(req)
            if tp is not None:
                W2.require(
                    tp not in prior_thms,
                    "ERR_PHASE2B_PRIOR_THM_PREFIX_OVERLAP",
                    f"Phase-2b theorem prefix {tp!r} collides with Phase-1 or Phase-2 A1",
                    W2.SchemaValidationError,
                )
                W2.require(
                    tp not in p2b_thms,
                    "ERR_PHASE2B_DUP_THM_PREFIX",
                    f"duplicate Phase-2b theorem prefix {tp!r} across shards",
                    W2.SchemaValidationError,
                )
                p2b_thms.add(tp)

            p2b_norm.add(nh)
            p2b_user.add(uh)
            p2b_skel.add(sk_h)
            p2b_da_skel.add(da_sk_h)

    p2b_digest = W2.sha256_bytes(W2.canonical_json_bytes(sorted(p2b_norm)))
    return {
        "phase1_canonical_count": int(prior_index["phase1_canonical_count"]),
        "phase1_disk_files_loaded": int(prior_index["phase1_disk_files_loaded"]),
        "phase1_disk_rows_loaded": int(prior_index["phase1_disk_rows_loaded"]),
        "phase2_a1_canonical_count": int(prior_index["phase2_a1_canonical_count"]),
        "phase2_a1_disk_files_loaded": int(prior_index["phase2_a1_disk_files_loaded"]),
        "phase2_a1_disk_rows_loaded": int(prior_index["phase2_a1_disk_rows_loaded"]),
        "prior_total_unique_custom_ids": int(prior_index["prior_total_unique_custom_ids"]),
        "prior_total_unique_norm_hashes": int(prior_index["prior_total_unique_norm_hashes"]),
        "prior_total_unique_skeleton_hashes": int(prior_index["prior_total_unique_skeleton_hashes"]),
        "prior_total_unique_thm_prefixes": int(prior_index["prior_total_unique_thm_prefixes"]),
        "prior_prompt_set_sha256": str(prior_index["prior_prompt_set_sha256"]),
        "phase2b_total_prompts": p2b_total,
        "phase2b_unique_custom_ids": len(p2b_cids),
        "phase2b_unique_norm_hashes": len(p2b_norm),
        "phase2b_unique_skeleton_hashes": len(p2b_skel),
        "phase2b_unique_domain_angle_skeleton_hashes": len(p2b_da_skel),
        "phase2b_unique_thm_prefixes": len(p2b_thms),
        "phase2b_prompt_set_sha256": p2b_digest,
        "custom_id_overlap_count": 0,
        "literal_prompt_overlap_count": 0,
        "skeleton_overlap_count": 0,
        "thm_prefix_overlap_count": 0,
        "intra_phase2b_duplicate_count": 0,
        "total_overlap_count": 0,
    }


# ---------------------------------------------------------------------------
# Phase-2b Canary Gate (100% Ember, Unconditional Checks) & SHA256SUMS Audit
# ---------------------------------------------------------------------------


def _classify_verification_failed_shards(
    state: Mapping[str, Any],
    *,
    output_dir: Path | None = None,
) -> tuple[list[str], dict[str, int]]:
    """Classify failed verification shards into (full_failed, partial_failed_completed_counts) (P1-1R4, P2-2R5).

    A shard is classified as partial ONLY if status is 'verification_failed' or
    'partial_verification_failed' AND 0 < completed_count < total_shard_rows in state.json,
    AND (when output_dir is provided) the on-disk shard ledger confirms 0 < len(completed_rows)
    < total_shard_rows using max(state_comp, disk_comp) so lowering state.json counts can NEVER
    downgrade a full-shard failure. All full-shard failures, malformed state/shard entries,
    malformed counts, missing/unreadable ledgers, or unknown shard keys fail closed into full_failed.
    """
    if not isinstance(state, Mapping):
        return ["<malformed_state>"], {}
    if "chat" not in state or state.get("chat") is None:
        return [], {}
    chat_obj = state.get("chat")
    if not isinstance(chat_obj, Mapping):
        return ["<malformed_chat_obj>"], {}
    if "shards" not in chat_obj or chat_obj.get("shards") is None:
        return [], {}
    shards_map = chat_obj.get("shards")
    if not isinstance(shards_map, Mapping):
        return ["<malformed_shards_map>"], {}
    full_failed: list[str] = []
    partial_failed: dict[str, int] = {}
    for sname, ent in shards_map.items():
        if not isinstance(sname, str) or not sname:
            full_failed.append(f"<malformed_shard_key:{sname!r}>")
            continue
        if not isinstance(ent, Mapping):
            full_failed.append(f"<malformed_shard_entry:{sname}>")
            continue
        raw_st = ent.get("status", "")
        if not isinstance(raw_st, str):
            full_failed.append(f"<malformed_shard_status:{sname}>")
            continue
        st = raw_st
        if st not in ("verification_failed", PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS):
            continue
        comp = ent.get("completed_count")
        tot = ent.get("total_shard_rows")
        is_partial = (type(comp) is int) and (type(tot) is int) and (0 < comp < tot)
        eff_comp = comp if is_partial else -1
        if is_partial and output_dir is not None:
            if sname not in PHASE2B_SHARD_KEY_SET:
                is_partial = False
            else:
                led_path = output_dir / "results_chat" / f"{sname}.ledger.json"
                if led_path.exists():
                    try:
                        led_obj = W2.load_json_strict(led_path)
                        comp_rows = led_obj.get("completed_rows") if isinstance(led_obj, Mapping) else None
                        if isinstance(comp_rows, Mapping):
                            disk_comp = len(comp_rows)
                            eff_comp = max(comp, disk_comp)
                            if not (0 < eff_comp < tot):
                                is_partial = False
                        else:
                            is_partial = False
                    except (W2.SafeIOError, W2.SchemaValidationError, OSError):
                        is_partial = False
                else:
                    is_partial = False
        if is_partial:
            partial_failed[sname] = eff_comp
        else:
            full_failed.append(sname)
    return sorted(set(full_failed)), partial_failed


def _find_verification_failed_shards(
    state: Mapping[str, Any],
    *,
    output_dir: Path | None = None,
    include_partial: bool = True,
) -> list[str]:
    """Return sorted shard names in state.chat.shards with failed verification status."""
    full_failed, partial_failed = _classify_verification_failed_shards(state, output_dir=output_dir)
    if include_partial:
        return sorted(set(full_failed) | set(partial_failed.keys()))
    return full_failed


def _compute_slice_limits(
    specs: Sequence[W2.BatchSpec],
    *,
    loaded_rows: Mapping[str, Sequence[Any]] | None = None,
    canary_rows_per_model: int | None = None,
    max_rows: int | None = None,
) -> dict[str, int]:
    """Compute per-shard prefix row limits for --phase2b-canary or --max-rows anti-shrink checks."""
    if not specs:
        return {}
    if canary_rows_per_model is not None:
        return {specs[0].batch_key: int(canary_rows_per_model)}
    if max_rows is not None:
        rem = int(max_rows)
        limits: dict[str, int] = {}
        for sp in specs:
            if rem <= 0:
                break
            row_cnt = len(loaded_rows[sp.batch_key]) if (loaded_rows is not None and sp.batch_key in loaded_rows) else int(sp.count)
            take = min(row_cnt, rem)
            limits[sp.batch_key] = take
            rem -= take
        return limits
    return {}


def _require_no_verification_failed_shards(
    state: Mapping[str, Any],
    *,
    output_dir: Path | None = None,
    allow_reverify_shards: frozenset[str] = frozenset(),
    allow_partial_shards: bool = False,
    shard_slice_limits: Mapping[str, int] | None = None,
) -> None:
    """Fail closed on full-shard verification_failed (P1-3R / REPRO2) and enforce anti-shrink
    recovery scoping on partial-prefix failures (P1-1R4 / REPRO_M1_1A/1B).
    """
    full_failed, partial_failed = _classify_verification_failed_shards(state, output_dir=output_dir)
    blocking_full = [s for s in full_failed if s not in allow_reverify_shards]
    W2.require(
        len(blocking_full) == 0,
        "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
        (
            f"Prior Phase-2b shard(s) have status='verification_failed': {', '.join(blocking_full)}; "
            f"resolve or re-verify offline before dispatching new waves"
        ),
        W2.StateResumeError,
    )
    if not partial_failed:
        return
    if not allow_partial_shards:
        blocking_partial: list[str] = []
        for sname in sorted(partial_failed):
            eff_comp = partial_failed[sname]
            if sname not in allow_reverify_shards:
                blocking_partial.append(sname)
            elif shard_slice_limits is not None and sname in shard_slice_limits and shard_slice_limits[sname] < eff_comp:
                blocking_partial.append(f"{sname}(completed={eff_comp}>slice={shard_slice_limits[sname]})")
        W2.require(
            len(blocking_partial) == 0,
            "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
            (
                f"Prior Phase-2b partial shard(s) failed verification: {', '.join(blocking_partial)}; "
                f"re-verify all completed rows via --verify-chat-offline --only-shard <shard> --max-rows <completed> "
                f"or pass a fresh --live --phase2b-canary on another shard"
            ),
            W2.StateResumeError,
        )
    elif shard_slice_limits is not None:
        shrunk: list[str] = []
        for sname in sorted(partial_failed):
            eff_comp = partial_failed[sname]
            if sname in shard_slice_limits and shard_slice_limits[sname] < eff_comp:
                shrunk.append(f"{sname}(completed={eff_comp}>slice={shard_slice_limits[sname]})")
        W2.require(
            len(shrunk) == 0,
            "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
            (
                f"Cannot verify/run a smaller prefix than already-completed rows on failed partial shard(s): "
                f"{', '.join(shrunk)}; pass --max-rows >= completed_count or run a fresh canary via --only-shard <other>"
            ),
            W2.StateResumeError,
        )


def _is_valid_canary_gate_obj(cg: Any, *, require_model: bool) -> bool:
    if not isinstance(cg, Mapping):
        return False
    hfat = cg.get("http_fatal_error_count")
    if cg.get("passed") is not True or type(hfat) is not int or hfat != 0:
        return False
    if require_model:
        models_passed = cg.get("models_passed")
        if not isinstance(models_passed, list) or PHASE2B_ALLOWED_MODEL not in models_passed:
            return False
    return True


def validate_phase2b_canary_receipt(
    state: Mapping[str, Any],
    *,
    output_dir: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed Phase-2b canary receipt gate for 100% muse-ember-1.0 across Wave 1..K & halt resumes."""
    W2.require(
        isinstance(state, Mapping),
        "ERR_PHASE2B_CANARY_REQUIRED",
        "Phase-2b live dispatch blocked: state.json missing; run --phase2b-canary first",
        W2.SecurityGuardError,
    )
    chat_obj = state.get("chat")
    W2.require(
        isinstance(chat_obj, Mapping),
        "ERR_PHASE2B_CANARY_REQUIRED",
        "Phase-2b live dispatch blocked: missing state.chat; run --phase2b-canary first",
        W2.SecurityGuardError,
    )
    passed_map = chat_obj.get("canary_passed_models")
    shards_map = chat_obj.get("shards")
    W2.require(
        isinstance(passed_map, Mapping) and isinstance(shards_map, Mapping),
        "ERR_PHASE2B_CANARY_REQUIRED",
        "Phase-2b live dispatch blocked: missing canary_passed_models; run --phase2b-canary first",
        W2.SecurityGuardError,
    )
    rec = passed_map.get(PHASE2B_ALLOWED_MODEL)
    W2.require(
        isinstance(rec, Mapping),
        "ERR_PHASE2B_CANARY_REQUIRED",
        f"Phase-2b live dispatch blocked: missing canary receipt for {PHASE2B_ALLOWED_MODEL}",
        W2.SecurityGuardError,
    )
    rows_chk = rec.get("rows_checked")
    vjson = rec.get("valid_json_count")
    flen = rec.get("finish_reason_length_count")
    hfat = rec.get("http_fatal_error_count")
    acc_cnt = rec.get("accepted_unique_count")
    sname = rec.get("shard_name")
    rec_sha = rec.get("input_sha256")
    can_rel = rec.get("canary_verified_path")
    valid_can_rel = (
        isinstance(sname, str)
        and type(rows_chk) is int
        and isinstance(can_rel, str)
        and can_rel
        in (
            f"results_chat/{sname}_canary_{rows_chk}_verified.jsonl",
            f"verified_outputs/{sname}_verified.jsonl",
        )
    )
    valid_fields = (
        rec.get("passed") is True
        and rec.get("reason_code") == "OK"
        and rec.get("model") == PHASE2B_ALLOWED_MODEL
        and rec.get("reasoning_effort") == PHASE2B_REASONING_EFFORT
        and rec.get("max_completion_tokens") == PHASE2B_MAX_COMPLETION_TOKENS
        and type(rows_chk) is int
        and (1 <= rows_chk <= W2.PHASE2_CANARY_MAX_ROWS_PER_MODEL)
        and type(vjson) is int
        and (0 <= vjson <= rows_chk)
        and (vjson * 5 >= rows_chk * 4)
        and type(flen) is int
        and (0 <= flen <= rows_chk)
        and (flen * 5 <= rows_chk)
        and type(hfat) is int
        and hfat == 0
        and type(acc_cnt) is int
        and (1 <= acc_cnt <= vjson)
        and isinstance(sname, str)
        and sname in PHASE2B_SHARD_KEY_SET
        and isinstance(rec_sha, str)
        and bool(_HEX64_RE.fullmatch(rec_sha))
        and valid_can_rel
    )
    W2.require(
        valid_fields,
        "ERR_PHASE2B_CANARY_REQUIRED",
        f"Phase-2b canary receipt invalid for {PHASE2B_ALLOWED_MODEL}",
        W2.SecurityGuardError,
    )
    shard_ent = shards_map.get(sname)
    W2.require(
        isinstance(shard_ent, Mapping),
        "ERR_PHASE2B_CANARY_REQUIRED",
        f"Phase-2b canary shard {sname!r} missing from state.chat.shards",
        W2.SecurityGuardError,
    )
    W2.require(
        rec_sha == shard_ent.get("input_sha256"),
        "ERR_PHASE2B_CANARY_REQUIRED",
        f"Phase-2b canary input_sha256 mismatch for {sname!r}",
        W2.SecurityGuardError,
    )
    shard_st_raw = shard_ent.get("status")
    shard_st = shard_st_raw if isinstance(shard_st_raw, str) else ""
    shard_amb = shard_ent.get("ambiguous_count", 0)
    shard_comp = shard_ent.get("completed_count", 0)
    verified_statuses = set(W2.VERIFIED_SHARD_STATUSES)
    is_partial_canary = shard_st == "partial_canary"
    is_verified_shard = shard_st in verified_statuses
    is_post_canary_resumable = shard_st in PHASE2B_POST_CANARY_RESUMABLE_STATUSES
    W2.require(
        shard_ent.get("model") == PHASE2B_ALLOWED_MODEL
        and bool(shard_st)
        and shard_st != "verification_failed"
        and (is_partial_canary or is_verified_shard or is_post_canary_resumable)
        and type(shard_amb) is int
        and shard_amb >= 0
        and ((not is_partial_canary) or shard_amb == 0)
        and type(shard_comp) is int
        and shard_comp >= rows_chk,
        "ERR_PHASE2B_CANARY_REQUIRED",
        f"Phase-2b canary shard state mismatch for {sname!r} (status={shard_st!r})",
        W2.SecurityGuardError,
    )

    vs = shard_ent.get("verification_summary")
    has_vs_cg = isinstance(vs, Mapping) and ("canary_quality_gate" in vs)
    if has_vs_cg:
        W2.require(
            _is_valid_canary_gate_obj(vs.get("canary_quality_gate"), require_model=False),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canary quality gate failed on shard {sname!r}",
            W2.SecurityGuardError,
        )

    has_p2b_cg = "phase2b_canary_gate" in chat_obj
    p2b_cg_obj = chat_obj.get("phase2b_canary_gate") if has_p2b_cg else None
    if has_p2b_cg:
        W2.require(
            _is_valid_canary_gate_obj(p2b_cg_obj, require_model=True),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canonical canary gate failed in state.chat.phase2b_canary_gate for {sname!r}",
            W2.SecurityGuardError,
        )

    has_chat_cg = "canary_quality_gate" in chat_obj
    if has_chat_cg:
        W2.require(
            _is_valid_canary_gate_obj(chat_obj.get("canary_quality_gate"), require_model=True),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b chat canary quality gate failed in state.chat.canary_quality_gate for {sname!r}",
            W2.SecurityGuardError,
        )

    if is_partial_canary:
        W2.require(
            has_vs_cg,
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canary quality gate missing on partial_canary shard {sname!r}",
            W2.SecurityGuardError,
        )
    else:
        # After Wave 1 completes or halts (halted_ambiguous / halted_incomplete / halted_budget /
        # in_progress / complete) on shard 1, W2 replaces shard_ent without "canary_quality_gate".
        # Require a genuinely passing canonical chat-level canary gate (or shard-level gate if still present).
        W2.require(
            has_vs_cg or has_p2b_cg or has_chat_cg,
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canonical canary quality gate missing for multi-wave handoff on {sname!r}",
            W2.SecurityGuardError,
        )

    rec_can_sha = rec.get("canary_verified_sha256")
    if rec_can_sha is not None:
        W2.require(
            isinstance(rec_can_sha, str) and bool(_HEX64_RE.fullmatch(rec_can_sha)),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b invalid canary_verified_sha256 in canary_passed_models for {sname!r}",
            W2.SecurityGuardError,
        )
    p2b_can_sha = p2b_cg_obj.get("canary_verified_sha256") if isinstance(p2b_cg_obj, Mapping) else None
    if p2b_can_sha is not None:
        W2.require(
            isinstance(p2b_can_sha, str) and bool(_HEX64_RE.fullmatch(p2b_can_sha)),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b invalid canary_verified_sha256 in phase2b_canary_gate for {sname!r}",
            W2.SecurityGuardError,
        )
    if rec_can_sha is not None and p2b_can_sha is not None:
        W2.require(
            rec_can_sha == p2b_can_sha,
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canary_verified_sha256 mismatch between receipt and canonical gate for {sname!r}",
            W2.SecurityGuardError,
        )
    exp_can_sha = rec_can_sha or p2b_can_sha
    canon_rcpt_rel = f"results_chat/{sname}_canary_receipt.jsonl"
    rec_rcpt_rel = rec.get("canary_receipt_path")
    if rec_rcpt_rel is not None:
        W2.require(
            rec_rcpt_rel == canon_rcpt_rel,
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b invalid canary_receipt_path in canary_passed_models for {sname!r}",
            W2.SecurityGuardError,
        )
    p2b_rcpt_rel = p2b_cg_obj.get("canary_receipt_path") if isinstance(p2b_cg_obj, Mapping) else None
    if p2b_rcpt_rel is not None:
        W2.require(
            p2b_rcpt_rel == canon_rcpt_rel,
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b invalid canary_receipt_path in phase2b_canary_gate for {sname!r}",
            W2.SecurityGuardError,
        )
    has_rcpt_ref = (rec_rcpt_rel is not None) or (p2b_rcpt_rel is not None)

    if output_dir is not None:
        # Verify canary rows are genuinely a completed prefix of the on-disk shard ledger (P0-1R / MINOR-2).
        led_path = output_dir / "results_chat" / f"{sname}.ledger.json"
        try:
            W2.require(
                led_path.exists(),
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b canary ledger missing on disk for {sname!r}",
                W2.SecurityGuardError,
            )
            led_obj = W2.load_json_strict(led_path)
        except (W2.SafeIOError, W2.SchemaValidationError, OSError) as exc:
            raise W2.SecurityGuardError(
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b canary ledger unreadable for {sname!r}: {exc}",
            ) from exc
        comp_rows = led_obj.get("completed_rows") if isinstance(led_obj, Mapping) else None
        comp_indices = (
            {
                ent.get("row_index")
                for ent in comp_rows.values()
                if isinstance(ent, Mapping) and type(ent.get("row_index")) is int
            }
            if isinstance(comp_rows, Mapping)
            else set()
        )
        W2.require(
            isinstance(led_obj, Mapping)
            and led_obj.get("input_sha256") == rec_sha
            and isinstance(comp_rows, Mapping)
            and len(comp_rows) >= rows_chk
            and set(range(rows_chk)).issubset(comp_indices),
            "ERR_PHASE2B_CANARY_REQUIRED",
            f"Phase-2b canary rows [0..{rows_chk - 1}] missing from on-disk ledger for {sname!r}",
            W2.SecurityGuardError,
        )

        # Verify canary/verified JSONL artifact exists on disk and matches recorded SHA-256 & count (P2-6R / P1-4R).
        can_path = output_dir / can_rel
        rcpt_path = output_dir / canon_rcpt_rel
        ver_path = output_dir / "verified_outputs" / f"{sname}_verified.jsonl"

        def _check_canary_file_disk(
            fpath: Path,
            expected_sha: str | None,
            *,
            expected_lines: int = acc_cnt,
            rel_label: str = can_rel,
        ) -> None:
            try:
                W2.require(
                    fpath.exists(),
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b canary artifact missing on disk: {rel_label}",
                    W2.SecurityGuardError,
                )
                raw_b = W2.read_regular_file_bytes(fpath)
            except (W2.SafeIOError, OSError) as exc:
                raise W2.SecurityGuardError(
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b canary artifact unreadable ({rel_label}): {exc}",
                ) from exc
            W2.require(
                len(raw_b) > 0,
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b canary artifact empty on disk: {rel_label}",
                W2.SecurityGuardError,
            )
            line_cnt = sum(1 for ln in raw_b.splitlines() if ln.strip())
            W2.require(
                line_cnt == expected_lines,
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b canary artifact line count ({line_cnt}) != expected accepted count ({expected_lines})",
                W2.SecurityGuardError,
            )
            if expected_sha is not None:
                disk_sha = W2.sha256_bytes(raw_b)
                W2.require(
                    disk_sha == expected_sha,
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b canary artifact SHA-256 mismatch on disk for {sname!r} ({rel_label})",
                    W2.SecurityGuardError,
                )

        def _check_full_verified_file_disk(fpath: Path) -> None:
            try:
                W2.require(
                    fpath.exists(),
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b verified shard artifact missing on disk for {sname!r}",
                    W2.SecurityGuardError,
                )
                raw_b = W2.read_regular_file_bytes(fpath)
            except (W2.SafeIOError, OSError) as exc:
                raise W2.SecurityGuardError(
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b verified shard artifact unreadable for {sname!r}: {exc}",
                ) from exc
            W2.require(
                len(raw_b) > 0,
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b verified shard artifact empty on disk for {sname!r}",
                W2.SecurityGuardError,
            )
            vs_sha = vs.get("verified_jsonl_sha256") if isinstance(vs, Mapping) else None
            W2.require(
                isinstance(vs_sha, str) and bool(_HEX64_RE.fullmatch(vs_sha)),
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b verified shard missing verified_jsonl_sha256 for {sname!r}",
                W2.SecurityGuardError,
            )
            W2.require(
                W2.sha256_bytes(raw_b) == vs_sha,
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b verified shard SHA-256 mismatch on disk for {sname!r}",
                W2.SecurityGuardError,
            )

        if has_rcpt_ref:
            W2.require(
                exp_can_sha is not None,
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b canary receipt missing canonical canary_verified_sha256 for {sname!r}",
                W2.SecurityGuardError,
            )
            _check_canary_file_disk(rcpt_path, exp_can_sha, expected_lines=acc_cnt, rel_label=canon_rcpt_rel)

        if is_partial_canary:
            vs_sha = vs.get("verified_jsonl_sha256") if isinstance(vs, Mapping) else None
            W2.require(
                isinstance(vs_sha, str) and bool(_HEX64_RE.fullmatch(vs_sha)),
                "ERR_PHASE2B_CANARY_REQUIRED",
                f"Phase-2b partial_canary missing verified_jsonl_sha256 for {sname!r}",
                W2.SecurityGuardError,
            )
            shard_can_rel = shard_ent.get("canary_verified_path")
            if shard_can_rel is None or shard_can_rel == can_rel:
                if exp_can_sha is not None:
                    W2.require(
                        vs_sha == exp_can_sha,
                        "ERR_PHASE2B_CANARY_REQUIRED",
                        f"Phase-2b partial_canary verified_jsonl_sha256 diverges from canonical canary SHA for {sname!r}",
                        W2.SecurityGuardError,
                    )
                _check_canary_file_disk(can_path, vs_sha)
            else:
                # P1-4R: Bounded post-canary partial slice (e.g. --live --max-rows 40) rewrote shard_ent's
                # canary_verified_path and unlinked _canary_<rows_chk>_verified.jsonl via W2; immutable
                # canary receipt (verified above) preserves canary proof, and active partial slice is verified.
                vs_cg = vs.get("canary_quality_gate") if isinstance(vs, Mapping) else None
                slice_rows = vs_cg.get("total_rows") if isinstance(vs_cg, Mapping) else None
                slice_vjson = vs_cg.get("valid_json_count") if isinstance(vs_cg, Mapping) else None
                slice_acc = vs.get("accepted_unique_count") if isinstance(vs, Mapping) else None
                W2.require(
                    has_p2b_cg
                    and has_rcpt_ref
                    and exp_can_sha is not None
                    and isinstance(shard_can_rel, str)
                    and type(slice_rows) is int
                    and (1 <= slice_rows <= shard_comp)
                    and shard_can_rel == f"results_chat/{sname}_canary_{slice_rows}_verified.jsonl"
                    and type(slice_vjson) is int
                    and (0 <= slice_vjson <= slice_rows)
                    and type(slice_acc) is int
                    and (1 <= slice_acc <= slice_vjson),
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b post-canary partial slice state invalid for {sname!r}",
                    W2.SecurityGuardError,
                )
                _check_canary_file_disk(
                    output_dir / shard_can_rel,
                    vs_sha,
                    expected_lines=slice_acc,
                    rel_label=shard_can_rel,
                )
        elif is_verified_shard:
            _check_full_verified_file_disk(ver_path)
        else:
            if can_path.exists():
                _check_canary_file_disk(can_path, exp_can_sha)
            elif ver_path.exists():
                _check_full_verified_file_disk(ver_path)
            elif has_rcpt_ref:
                pass
            else:
                raise W2.SecurityGuardError(
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    f"Phase-2b canary/verified artifact missing on disk for resumable shard {sname!r}",
                )

    return {
        "passed": True,
        "model": PHASE2B_ALLOWED_MODEL,
        "shard_name": sname,
        "shard_status": shard_st,
        "rows_checked": rows_chk,
        "accepted_unique_count": acc_cnt,
        "input_sha256": rec_sha,
    }


def verify_phase2b_sha256sums(
    output_dir: Path,
    specs: Sequence[W2.BatchSpec],
    *,
    loaded_shas: Mapping[str, str] | None = None,
) -> dict[str, Any] | None:
    """Fail-closed verify ALL entries in output_dir/SHA256SUMS plus all active Phase-2b shards."""
    sums_path = output_dir / "SHA256SUMS"
    if not sums_path.exists():
        return None
    raw = W2.read_regular_file_bytes(sums_path)
    if b"\r" in raw:
        raise W2.SafeIOError("ERR_CRLF", "SHA256SUMS contains CR byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise W2.SafeIOError("ERR_FILE_NON_UTF8", "SHA256SUMS invalid UTF-8") from exc

    sums_map: dict[str, str] = {}
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        if not raw_line.strip():
            continue
        m = W2._SHA256SUMS_LINE_RE.fullmatch(raw_line)
        W2.require(
            m is not None,
            "ERR_SHA256SUMS_FORMAT",
            f"malformed line {line_no} in SHA256SUMS",
            W2.StateResumeError,
        )
        digest, rel = m.group(1), m.group(2)
        rel_p = Path(rel)
        W2.require(
            not rel_p.is_absolute() and ".." not in rel_p.parts and rel not in sums_map,
            "ERR_SHA256SUMS_FORMAT",
            f"invalid or duplicate path {rel!r} in SHA256SUMS",
            W2.StateResumeError,
        )
        sums_map[rel] = digest

    # P2-2: Verify EVERY entry listed in SHA256SUMS against disk (including phase2b_manifest.json).
    disk_shas_by_rel: dict[str, str] = {}
    for rel, expected in sorted(sums_map.items()):
        disk_path = output_dir / rel
        W2.require(
            disk_path.exists(),
            "ERR_STAGED_SHA256SUMS_MISSING",
            f"SHA256SUMS entry {rel!r} missing from disk",
            W2.StateResumeError,
        )
        disk_sha = W2.sha256_bytes(W2.read_regular_file_bytes(disk_path))
        W2.require(
            disk_sha == expected,
            "ERR_STAGED_SHA256SUMS_MISMATCH",
            f"on-disk {rel} SHA-256 mismatch vs SHA256SUMS",
            W2.StateResumeError,
        )
        disk_shas_by_rel[rel] = disk_sha

    W2.require(
        "phase2b_manifest.json" in sums_map,
        "ERR_STAGED_SHA256SUMS_MISSING",
        "phase2b_manifest.json missing from SHA256SUMS",
        W2.StateResumeError,
    )
    verified_active = 0
    for spec in specs:
        rel = f"inputs/{spec.batch_key}.jsonl"
        W2.require(
            rel in sums_map,
            "ERR_STAGED_SHA256SUMS_MISSING",
            f"active Phase-2b shard {rel} missing from SHA256SUMS",
            W2.StateResumeError,
        )
        expected = sums_map[rel]
        if loaded_shas is not None and spec.batch_key in loaded_shas:
            W2.require(
                loaded_shas[spec.batch_key] == expected,
                "ERR_STAGED_SHA256SUMS_MISMATCH",
                f"shard {rel} SHA-256 mismatch vs SHA256SUMS",
                W2.StateResumeError,
            )
        verified_active += 1
    return {
        "sha256sums_present": True,
        "active_shards_verified": verified_active,
        "entries_verified": len(disk_shas_by_rel),
        "total_sha256sums_entries": len(sums_map),
    }


def _verify_phase2b_live_manifest_and_generator_shas(
    output_dir: Path,
    specs: Sequence[W2.BatchSpec],
    *,
    loaded_shas: Mapping[str, str],
    loaded_rows: Mapping[str, Sequence[Any]],
) -> None:
    """Verify staged inputs against deterministic generator bytes AND phase2b_manifest.json (P2-2R)."""
    for sp in specs:
        gen_raw = W2.serialize_jsonl_deterministic(generate_phase2b_requests(sp))
        gen_sha = W2.sha256_bytes(gen_raw)
        disk_sha = loaded_shas.get(sp.batch_key, "")
        if disk_sha != gen_sha:
            raise W2.StateResumeError(
                "ERR_PHASE2B_STAGED_DRIFT",
                (
                    f"staged input {sp.batch_key}.jsonl drifted from deterministic generator bytes "
                    f"(disk_sha256={disk_sha[:12]}, expected_sha256={gen_sha[:12]})"
                ),
            )

    man_path = output_dir / "phase2b_manifest.json"
    W2.require(
        man_path.exists(),
        "ERR_PHASE2B_MANIFEST_MISSING",
        "phase2b_manifest.json missing from staged Phase-2b directory",
        W2.StateResumeError,
    )
    sums_path = output_dir / "SHA256SUMS"
    sums_text = W2.read_regular_file_bytes(sums_path).decode("utf-8", errors="strict")
    has_man_in_sums = any(
        ln.strip().endswith("  phase2b_manifest.json") for ln in sums_text.splitlines() if ln.strip()
    )
    W2.require(
        has_man_in_sums,
        "ERR_PHASE2B_MANIFEST_SHA_MISMATCH",
        "phase2b_manifest.json exists on disk but is missing from SHA256SUMS",
        W2.StateResumeError,
    )
    man_obj = W2.load_json_strict(man_path)
    man_shards = man_obj.get("shards") if isinstance(man_obj, Mapping) else None
    W2.require(
        isinstance(man_shards, list) and len(man_shards) > 0,
        "ERR_PHASE2B_MANIFEST_SHA_MISMATCH",
        "phase2b_manifest.json missing valid shards catalog",
        W2.StateResumeError,
    )
    man_by_key: dict[str, Mapping[str, Any]] = {}
    for ent in man_shards:
        if isinstance(ent, Mapping) and isinstance(ent.get("shard_name"), str):
            man_by_key[ent["shard_name"]] = ent
    for sp in specs:
        ent = man_by_key.get(sp.batch_key)
        W2.require(
            isinstance(ent, Mapping)
            and ent.get("input_sha256") == loaded_shas.get(sp.batch_key)
            and ent.get("row_count") == len(loaded_rows[sp.batch_key]),
            "ERR_PHASE2B_MANIFEST_SHA_MISMATCH",
            f"phase2b_manifest.json input_sha256/row_count mismatch for shard {sp.batch_key!r}",
            W2.StateResumeError,
        )


# ---------------------------------------------------------------------------
# Adaptive Wave Budget Planner & Dry-Run / Live / Offline Orchestrator
# ---------------------------------------------------------------------------


def select_phase2b_specs(
    *,
    only_shard: str | None = None,
    exclude_models: Sequence[str] | str | None = None,
) -> tuple[W2.BatchSpec, ...]:
    known = {s.batch_key for s in PHASE2B_BATCH_SPECS}
    if only_shard is None:
        selected = PHASE2B_BATCH_SPECS
    else:
        W2.require(
            isinstance(only_shard, str) and only_shard in known,
            "ERR_UNKNOWN_SHARD",
            f"unknown --only-shard {only_shard!r}; expected one of {sorted(known)}",
            W2.SchemaValidationError,
        )
        selected = tuple(s for s in PHASE2B_BATCH_SPECS if s.batch_key == only_shard)
    validate_phase2b_model_lock(selected, exclude_models)
    return selected


def _compute_shard_worst_case_stats(reqs: Sequence[Mapping[str, Any]]) -> tuple[Fraction, int, int, int]:
    wc = Fraction(0)
    p_tok_sum = 0
    c_tok_sum = 0
    max_ptok = 0
    for req in reqs:
        r_wc, pt, ct = W2.estimate_request_worst_case_usd(req)
        wc += r_wc
        p_tok_sum += pt
        c_tok_sum += ct
        if pt > max_ptok:
            max_ptok = pt
    return wc, p_tok_sum, c_tok_sum, max_ptok


def project_phase2b_wave_schedule(
    *,
    specs: Sequence[W2.BatchSpec],
    shard_pending_wc_map: Mapping[str, Fraction],
    shard_pending_cnt_map: Mapping[str, int],
    already_committed_total: Fraction,
    max_budget_usd: Fraction,
    actual_usd_per_row: Fraction = PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW,
) -> dict[str, Any]:
    """Exact-Fraction projection of adaptive worst-case-bounded waves at calibrated A1 spend rate (P1-2)."""
    remaining_specs = [s for s in specs if shard_pending_cnt_map.get(s.batch_key, 0) > 0]
    committed = already_committed_total
    max_wave_peak_wc = already_committed_total
    waves: list[dict[str, Any]] = []
    idx = 0
    wave_num = 0
    while idx < len(remaining_specs):
        rem_cap = max_budget_usd - committed
        if rem_cap <= 0:
            break
        chosen: list[W2.BatchSpec] = []
        acc_wc = Fraction(0)
        while idx < len(remaining_specs):
            cand = remaining_specs[idx]
            cand_wc = shard_pending_wc_map[cand.batch_key]
            if acc_wc + cand_wc <= rem_cap:
                chosen.append(cand)
                acc_wc += cand_wc
                idx += 1
            else:
                break
        if not chosen:
            break
        wave_num += 1
        wave_rows = sum(shard_pending_cnt_map[s.batch_key] for s in chosen)
        wave_exp_actual = actual_usd_per_row * wave_rows
        wave_peak_wc = committed + acc_wc
        if wave_peak_wc > max_wave_peak_wc:
            max_wave_peak_wc = wave_peak_wc
        post_committed = committed + wave_exp_actual
        waves.append(
            {
                "wave_index": wave_num,
                "shards": len(chosen),
                "rows": wave_rows,
                "shard_names": [s.batch_key for s in chosen],
                "pre_wave_committed_usd": W2.fraction_to_usd_str(committed, 6),
                "wave_worst_case_usd": W2.fraction_to_usd_str(acc_wc, 6),
                "wave_worst_case_usd_q": W2._fraction_q(acc_wc),
                "pre_wave_expected_plus_wave_worst_case_usd": W2.fraction_to_usd_str(wave_peak_wc, 6),
                "running_max_expected_plus_wave_worst_case_usd": W2.fraction_to_usd_str(max_wave_peak_wc, 6),
                "within_hard_cap": wave_peak_wc <= max_budget_usd,
                "wave_expected_actual_usd": W2.fraction_to_usd_str(wave_exp_actual, 6),
                "post_wave_expected_committed_usd": W2.fraction_to_usd_str(post_committed, 6),
                "post_wave_remaining_cap_usd": W2.fraction_to_usd_str(max_budget_usd - post_committed, 6),
            }
        )
        committed = post_committed

    unscheduled = [s.batch_key for s in remaining_specs[idx:]]
    return {
        "calibrated_actual_usd_per_row": W2.fraction_to_usd_str(actual_usd_per_row, 9),
        "wave_count": len(waves),
        "reruns_after_wave1": max(0, len(waves) - 1),
        "shard_counts": [int(w["shards"]) for w in waves],
        "total_shards_scheduled": sum(int(w["shards"]) for w in waves),
        "total_rows_scheduled": sum(int(w["rows"]) for w in waves),
        "unscheduled_shards": unscheduled,
        "max_expected_plus_wave_worst_case_usd": W2.fraction_to_usd_str(max_wave_peak_wc, 6),
        "projected_final_actual_usd": W2.fraction_to_usd_str(committed, 6),
        "projected_final_actual_usd_q": W2._fraction_q(committed),
        "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
        "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
        "projected_final_headroom_under_max_budget_usd": W2.fraction_to_usd_str(max_budget_usd - committed, 6),
        "projected_final_headroom_under_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD - committed, 6),
        "waves": waves,
    }


def _build_wave_schedule_and_select(
    *,
    specs: Sequence[W2.BatchSpec],
    shard_rows_map: Mapping[str, list[Any]],
    shard_wc_map: Mapping[str, Fraction],
    shard_pending_wc_map: Mapping[str, Fraction],
    shard_pending_cnt_map: Mapping[str, int],
    already_committed_total: Fraction,
    max_budget_usd: Fraction,
    wave_mode: str,
    max_rows: int | None,
    canary_rows_per_model: int | None,
    shard_status_map: Mapping[str, str] | None = None,
    shard_ledgers_map: Mapping[str, Mapping[str, Any]] | None = None,
) -> tuple[tuple[W2.BatchSpec, ...], dict[str, Any]]:
    """Select active specs under strict theoretical worst-case <= max_budget_usd."""
    W2.require(
        wave_mode in ("auto", "strict_all"),
        "ERR_INVALID_WAVE_MODE",
        f"unknown --wave-mode {wave_mode!r}",
        W2.SchemaValidationError,
    )
    if max_rows is not None:
        mr_chk = W2.require_exact_int(max_rows, "max_rows")
        W2.require(
            1 <= mr_chk <= 100_000,
            "ERR_MAX_ROWS_RANGE",
            f"max_rows {mr_chk} outside [1, 100000]",
            W2.SchemaValidationError,
        )
    remaining_cap = max_budget_usd - already_committed_total
    W2.require(
        remaining_cap >= 0,
        "ERR_BUDGET_CAP_EXCEEDED",
        (
            f"Already committed spend ${W2.fraction_to_usd_str(already_committed_total, 6)} "
            f"exceeds max budget ${W2.fraction_to_usd_str(max_budget_usd, 6)}"
        ),
        W2.BudgetCapExceededError,
    )

    def _prefix_pending_stats(s_key: str, take_n: int) -> tuple[Fraction, int]:
        rows_s = shard_rows_map[s_key][:take_n]
        if shard_ledgers_map is None or s_key not in shard_ledgers_map:
            return sum((r.worst_case_usd for r in rows_s), Fraction(0)), len(rows_s)
        led = shard_ledgers_map[s_key]
        comp_map = led.get("completed_rows", {})
        amb_map = led.get("ambiguous_rows", {})
        pwc = Fraction(0)
        pcnt = 0
        for r in rows_s:
            rk = W2.make_chat_row_key(r.shard_name, r.row_index, r.custom_id)
            if rk not in comp_map and rk not in amb_map:
                pwc += r.worst_case_usd
                pcnt += 1
        return pwc, pcnt

    if canary_rows_per_model is not None or max_rows is not None or wave_mode == "strict_all":
        selected = tuple(specs)
        sel_pending_wc = sum((shard_pending_wc_map[s.batch_key] for s in selected), Fraction(0))
        sel_rows_total = sum(shard_pending_cnt_map[s.batch_key] for s in selected)
        deferred_list: list[str] = []
        deferred_rows_cnt = 0
        if canary_rows_per_model is not None:
            # Exact prefix cost across canary_rows_per_model rows in selected[0].
            take_n = min(canary_rows_per_model, len(shard_rows_map[selected[0].batch_key]))
            selected = (selected[0],)
            sel_pending_wc, sel_rows_total = _prefix_pending_stats(selected[0].batch_key, take_n)
            deferred_list = [s.batch_key for s in specs if s not in selected]
            deferred_rows_cnt = (
                max(0, shard_pending_cnt_map[selected[0].batch_key] - sel_rows_total)
                + sum(shard_pending_cnt_map[k] for k in deferred_list)
            )
        elif max_rows is not None:
            rem = max_rows
            mr_specs: list[W2.BatchSpec] = []
            sel_pending_wc = Fraction(0)
            sel_rows_total = 0
            taken_by_shard: dict[str, int] = {}
            for s in selected:
                if rem <= 0:
                    break
                rows_s = shard_rows_map[s.batch_key]
                take = min(len(rows_s), rem)
                mr_specs.append(s)
                pwc_s, pcnt_s = _prefix_pending_stats(s.batch_key, take)
                sel_pending_wc += pwc_s
                sel_rows_total += pcnt_s
                taken_by_shard[s.batch_key] = pcnt_s
                rem -= take
            selected = tuple(mr_specs)
            deferred_list = [s.batch_key for s in specs if s not in selected]
            deferred_rows_cnt = (
                sum(max(0, shard_pending_cnt_map[s.batch_key] - taken_by_shard[s.batch_key]) for s in selected)
                + sum(shard_pending_cnt_map[k] for k in deferred_list)
            )
        cum_wc = already_committed_total + sel_pending_wc
        W2.require(
            cum_wc <= max_budget_usd,
            "ERR_BUDGET_CAP_EXCEEDED",
            (
                f"Worst-case cumulative spend ${W2.fraction_to_usd_str(cum_wc, 6)} "
                f"(committed ${W2.fraction_to_usd_str(already_committed_total, 6)} + "
                f"pending worst-case ${W2.fraction_to_usd_str(sel_pending_wc, 6)}) "
                f"exceeds --max-usd ${W2.fraction_to_usd_str(max_budget_usd, 6)}"
            ),
            W2.BudgetCapExceededError,
        )
        return selected, {
            "wave_mode": wave_mode,
            "active_wave_shards": len(selected),
            "active_wave_rows": sel_rows_total,
            "selected_shard_names": [s.batch_key for s in selected],
            "active_wave_worst_case_usd": W2.fraction_to_usd_str(sel_pending_wc, 6),
            "active_wave_worst_case_usd_q": W2._fraction_q(sel_pending_wc),
            "already_committed_before_wave_usd": W2.fraction_to_usd_str(already_committed_total, 6),
            "already_committed_before_wave_usd_q": W2._fraction_q(already_committed_total),
            "cumulative_wave_worst_case_usd": W2.fraction_to_usd_str(cum_wc, 6),
            "cumulative_wave_worst_case_usd_q": W2._fraction_q(cum_wc),
            "remaining_headroom_after_wave_wc_usd": W2.fraction_to_usd_str(max_budget_usd - cum_wc, 6),
            "max_budget_usd": W2.fraction_to_usd_str(max_budget_usd, 6),
            "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
            "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
            "within_hard_cap": cum_wc <= max_budget_usd,
            "deferred_shards": deferred_list,
            "deferred_rows": deferred_rows_cnt,
            "all_shards_complete": False,
        }

    # Adaptive wave_mode == "auto": skip verified completed shards (0 pending + verified),
    # pick maximal prefix fitting remaining_cap.
    verified_statuses = set(W2.VERIFIED_SHARD_STATUSES)
    uncompleted: list[W2.BatchSpec] = []
    for s in specs:
        pend_cnt = shard_pending_cnt_map[s.batch_key]
        if pend_cnt > 0:
            uncompleted.append(s)
        else:
            # P2-1R: Fail closed on blank/missing status when pending == 0; only verified statuses are complete.
            st_s = shard_status_map.get(s.batch_key, "") if shard_status_map is not None else ""
            if st_s not in verified_statuses:
                uncompleted.append(s)
    if not uncompleted:
        return (), {
            "wave_mode": "complete",
            "active_wave_shards": 0,
            "active_wave_rows": 0,
            "selected_shard_names": [],
            "active_wave_worst_case_usd": "0.000000",
            "active_wave_worst_case_usd_q": "0/1",
            "already_committed_before_wave_usd": W2.fraction_to_usd_str(already_committed_total, 6),
            "already_committed_before_wave_usd_q": W2._fraction_q(already_committed_total),
            "cumulative_wave_worst_case_usd": W2.fraction_to_usd_str(already_committed_total, 6),
            "cumulative_wave_worst_case_usd_q": W2._fraction_q(already_committed_total),
            "remaining_headroom_after_wave_wc_usd": W2.fraction_to_usd_str(remaining_cap, 6),
            "max_budget_usd": W2.fraction_to_usd_str(max_budget_usd, 6),
            "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
            "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
            "within_hard_cap": already_committed_total <= max_budget_usd,
            "deferred_shards": [],
            "deferred_rows": 0,
            "all_shards_complete": True,
        }

    chosen: list[W2.BatchSpec] = []
    acc_wc = Fraction(0)
    for s in uncompleted:
        s_wc = shard_pending_wc_map[s.batch_key]
        if acc_wc + s_wc <= remaining_cap:
            chosen.append(s)
            acc_wc += s_wc
        else:
            break

    W2.require(
        len(chosen) > 0,
        "ERR_BUDGET_CAP_EXCEEDED",
        (
            f"Remaining budget headroom ${W2.fraction_to_usd_str(remaining_cap, 6)} cannot admit next shard "
            f"{uncompleted[0].batch_key!r} (worst-case ${W2.fraction_to_usd_str(shard_pending_wc_map[uncompleted[0].batch_key], 6)})"
        ),
        W2.BudgetCapExceededError,
    )
    deferred = [s.batch_key for s in uncompleted[len(chosen):]]
    cum_wc = already_committed_total + acc_wc
    return tuple(chosen), {
        "wave_mode": "auto",
        "active_wave_shards": len(chosen),
        "active_wave_rows": sum(shard_pending_cnt_map[s.batch_key] for s in chosen),
        "selected_shard_names": [s.batch_key for s in chosen],
        "active_wave_worst_case_usd": W2.fraction_to_usd_str(acc_wc, 6),
        "active_wave_worst_case_usd_q": W2._fraction_q(acc_wc),
        "already_committed_before_wave_usd": W2.fraction_to_usd_str(already_committed_total, 6),
        "already_committed_before_wave_usd_q": W2._fraction_q(already_committed_total),
        "cumulative_wave_worst_case_usd": W2.fraction_to_usd_str(cum_wc, 6),
        "cumulative_wave_worst_case_usd_q": W2._fraction_q(cum_wc),
        "remaining_headroom_after_wave_wc_usd": W2.fraction_to_usd_str(remaining_cap - acc_wc, 6),
        "max_budget_usd": W2.fraction_to_usd_str(max_budget_usd, 6),
        "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
        "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
        "within_hard_cap": cum_wc <= max_budget_usd,
        "deferred_shards": deferred,
        "deferred_rows": sum(shard_pending_cnt_map[k] for k in deferred),
        "all_shards_complete": False,
    }


def _stage_and_audit_all_phase2b_shards(
    *,
    all_specs: Sequence[W2.BatchSpec],
    output_dir: Path,
    phase1_dir: Path,
    phase2a1_dir: Path,
    require_prior_disk: bool,
) -> tuple[dict[str, bytes], dict[str, list[Any]], dict[str, str], dict[str, Any], dict[str, Any], list[dict[str, Any]]]:
    """Generate/load all 24 Phase-2b shards at 0600, verify SHA256SUMS, and prove 0 prior overlap."""
    _ensure_phase2b_tree_0700(output_dir)
    inputs_dir = output_dir / "inputs"

    payloads: dict[str, bytes] = {}
    reqs_by_shard: dict[str, list[dict[str, Any]]] = {}
    loaded_rows: dict[str, list[Any]] = {}
    in_shas: dict[str, str] = {}
    shard_catalog: list[dict[str, Any]] = []
    global_cids: set[str] = set()

    for spec in all_specs:
        in_path = inputs_dir / f"{spec.batch_key}.jsonl"
        reqs = generate_phase2b_requests(spec)
        raw_jsonl = W2.serialize_jsonl_deterministic(reqs)
        W2.require(
            len(raw_jsonl) <= PHASE2B_JSONL_SAFETY_MAX_BYTES,
            "ERR_PHASE2B_SHARD_SIZE",
            f"shard {spec.batch_key} bytes ({len(raw_jsonl)}) exceeds safety scan limit {PHASE2B_JSONL_SAFETY_MAX_BYTES}",
            W2.SchemaValidationError,
        )
        if not in_path.exists():
            write_private_0600_atomic(in_path, raw_jsonl)
        else:
            # Enforce strict 0600 on existing staged input and fail-closed on any byte drift vs generator (P1-5).
            st_in = os.lstat(in_path)
            if stat.S_ISLNK(st_in.st_mode):
                raise W2.SecurityGuardError("ERR_PHASE2B_SYMLINK", f"symlink forbidden: {in_path.name}")
            if stat.S_IMODE(st_in.st_mode) != 0o600:
                _fchmod_nofollow(in_path, 0o600, is_dir=False)
            disk_bytes = W2.read_regular_file_bytes(in_path)
            if disk_bytes != raw_jsonl:
                disk_sha = W2.sha256_bytes(disk_bytes)
                gen_sha = W2.sha256_bytes(raw_jsonl)
                raise W2.StateResumeError(
                    "ERR_PHASE2B_STAGED_DRIFT",
                    (
                        f"staged input {in_path.name} drifted from deterministic generator bytes "
                        f"(disk_sha256={disk_sha[:12]}, expected_sha256={gen_sha[:12]})"
                    ),
                )
        rows, in_sha = W2.load_staged_chat_shard_rows(
            in_path,
            shard_name=spec.batch_key,
            expected_track="track_b",
            expected_model=PHASE2B_ALLOWED_MODEL,
            expected_reasoning_effort=PHASE2B_REASONING_EFFORT,
            expected_max_completion_tokens=PHASE2B_MAX_COMPLETION_TOKENS,
            global_seen_cids=global_cids,
        )
        wc, p_tok, c_tok, max_ptok = _compute_shard_worst_case_stats(reqs)
        payloads[spec.batch_key] = raw_jsonl
        reqs_by_shard[spec.batch_key] = reqs
        loaded_rows[spec.batch_key] = rows
        in_shas[spec.batch_key] = in_sha
        exp_usd = PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW * len(rows)
        exp_thms = PHASE2B_OBSERVED_THMS_PER_ROW * len(rows)
        pillar_slug, dom_slug, _dom_desc = _SPEC_DOMAIN_MAP[spec.batch_key]
        shard_catalog.append(
            {
                "shard_name": spec.batch_key,
                "pillar": pillar_slug,
                "domain": dom_slug,
                "model": spec.model,
                "reasoning_effort": spec.reasoning_effort,
                "max_completion_tokens_per_req": spec.max_completion_tokens,
                "row_count": len(rows),
                "seed_start": spec.seed_offset,
                "seed_end_inclusive": spec.seed_offset + len(rows) - 1,
                "jsonl_bytes": len(raw_jsonl),
                "input_sha256": in_sha,
                "total_conservative_prompt_tokens": p_tok,
                "max_conservative_prompt_tokens_per_req": max_ptok,
                "total_max_completion_tokens": c_tok,
                "worst_case_usd_1x_standard": W2.fraction_to_usd_str(wc, 6),
                "worst_case_usd_1x_q": W2._fraction_q(wc),
                "expected_usd_at_a1_rate": W2.fraction_to_usd_str(exp_usd, 6),
                "expected_verified_theorems": round(float(exp_thms), 1),
            }
        )

    sha_audit = verify_phase2b_sha256sums(output_dir, all_specs, loaded_shas=in_shas)
    prior_index = load_prior_wave_prompt_index(
        phase1_dir=phase1_dir,
        phase2a1_dir=phase2a1_dir,
        require_disk_inputs=require_prior_disk,
    )
    overlap_audit = assert_zero_phase2b_prior_overlap(reqs_by_shard, prior_index)
    return payloads, loaded_rows, in_shas, (sha_audit or {}), overlap_audit, shard_catalog


def run_phase2b_dry_run(
    *,
    specs: Sequence[W2.BatchSpec],
    output_dir: Path,
    phase1_dir: Path,
    phase2a1_dir: Path,
    key_path: Path,
    skip_key_stat: bool,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    mode: str = "chat",
    concurrency: int = W2.DEFAULT_CHAT_CONCURRENCY,
    max_rows: int | None = None,
    canary_rows_per_model: int | None = None,
    exclude_models: Sequence[str] | str | None = None,
    wave_mode: str = "auto",
    require_prior_disk: bool = True,
) -> dict[str, Any]:
    """Zero-spend ($0.00), zero-HTTP staging + Wave-1 worst-case <= $33.50 & 0-overlap verification."""
    excluded = validate_phase2b_model_lock(specs, exclude_models)
    if max_rows is not None:
        mr_chk = W2.require_exact_int(max_rows, "max_rows")
        W2.require(
            1 <= mr_chk <= 100_000,
            "ERR_MAX_ROWS_RANGE",
            f"max_rows {mr_chk} outside [1, 100000]",
            W2.SchemaValidationError,
        )
    validate_phase2b_budget_caps(
        max_budget_usd=max_budget_usd,
        track_a_cap_usd=track_a_cap_usd,
        track_b_cap_usd=track_b_cap_usd,
        canary_mode=(canary_rows_per_model is not None),
    )
    require_phase2b_dirs_disjoint(output_dir, phase1_dir, phase2a1_dir)
    if require_prior_disk:
        _require_phase2a1_verified_outputs_dir(phase2a1_dir)
    if skip_key_stat:
        key_meta: dict[str, Any] = {"skipped_for_isolated_test": True}
    else:
        key_meta = W2.stat_meta_key_only(key_path)

    _ensure_phase2b_tree_0700(output_dir)
    with (
        W2.acquire_output_dir_lock(output_dir, lock_name=PHASE2B_LOCK_FILENAME),
        W2.acquire_output_dir_lock(output_dir),
    ):
        try:
            _ensure_phase2b_tree_0700(output_dir)
            state_path = output_dir / "state.json"
            if not state_path.exists():
                init_state = {
                    "schema_version": W2.SCHEMA_VERSION,
                    "phase2b_schema_version": PHASE2B_SCHEMA_VERSION,
                    "phase": "2b",
                    "model_lock": PHASE2B_ALLOWED_MODEL,
                    "excluded_models": list(excluded),
                    "batches": {},
                    "chat": {
                        "ambiguous_spend_usd_q": "0/1",
                        "ambiguous_spend_by_track_q": {"track_a": "0/1", "track_b": "0/1"},
                        "ambiguous_rows": {},
                        "shards": {},
                    },
                }
                save_private_0600_json(state_path, init_state)
            else:
                st_mode = os.lstat(state_path).st_mode
                if stat.S_ISLNK(st_mode):
                    raise W2.SecurityGuardError("ERR_PHASE2B_SYMLINK", f"symlink forbidden: {state_path.name}")
                if stat.S_IMODE(st_mode) != 0o600:
                    _fchmod_nofollow(state_path, 0o600, is_dir=False)

            state = W2.load_or_init_state(state_path)
            chat_state = W2._ensure_chat_state_section(state) if "chat" in state else {
                "ambiguous_spend_usd_q": "0/1",
                "ambiguous_spend_by_track_q": {"track_a": "0/1", "track_b": "0/1"},
                "ambiguous_rows": {},
                "shards": {},
            }

            payloads, loaded_rows, in_shas, _existing_sha_audit, overlap_audit, shard_catalog = (
                _stage_and_audit_all_phase2b_shards(
                    all_specs=PHASE2B_BATCH_SPECS,
                    output_dir=output_dir,
                    phase1_dir=phase1_dir,
                    phase2a1_dir=phase2a1_dir,
                    require_prior_disk=require_prior_disk,
                )
            )

            # Compute exact committed + pending worst-case per shard from staged inputs + state/ledgers,
            # persisting reconciled ledger/state if dirty (P2-3).
            results_dir = output_dir / "results_chat"
            shard_wc_map: dict[str, Fraction] = {}
            shard_pending_wc_map: dict[str, Fraction] = {}
            shard_pending_cnt_map: dict[str, int] = {}
            shard_status_map: dict[str, str] = {}
            selected_completed_usd = Fraction(0)
            dry_ledgers: dict[str, dict[str, Any]] = {}
            state_dirty = False
            for spec in PHASE2B_BATCH_SPECS:
                rows = loaded_rows[spec.batch_key]
                ledger, _jlines, _rec_cnt, l_dirty = W2._reconcile_chat_shard_state(
                    output_dir=output_dir,
                    spec=spec,
                    staged_rows=rows,
                    input_sha256=in_shas[spec.batch_key],
                    chat_state=chat_state,
                )
                dry_ledgers[spec.batch_key] = ledger
                if l_dirty:
                    write_private_0600_atomic(
                        results_dir / f"{spec.batch_key}.ledger.json",
                        W2.canonical_json_bytes(ledger),
                    )
                prev_ent = chat_state["shards"].get(spec.batch_key)
                prev_st = str(prev_ent.get("status", "in_progress")) if isinstance(prev_ent, Mapping) else "in_progress"
                eff_st = prev_st if prev_st else "in_progress"
                if l_dirty and eff_st in W2.VERIFIED_SHARD_STATUSES:
                    eff_st = "in_progress"
                prev_vs = (
                    dict(prev_ent["verification_summary"])
                    if isinstance(prev_ent, Mapping) and isinstance(prev_ent.get("verification_summary"), Mapping)
                    else None
                )
                cur_summary = W2._summarize_chat_ledger(
                    spec,
                    ledger,
                    total_shard_rows=len(rows),
                    status=eff_st,
                    verification_summary=prev_vs if not l_dirty else None,
                )
                comp_map = ledger["completed_rows"]
                amb_map = ledger.get("ambiguous_rows", {})
                st_amb_map = chat_state.setdefault("ambiguous_rows", {})
                for rk_comp in comp_map.keys():
                    if rk_comp in st_amb_map:
                        st_amb_map.pop(rk_comp, None)
                        state_dirty = True
                for rk_amb, aent in amb_map.items():
                    if st_amb_map.get(rk_amb) != aent:
                        st_amb_map[rk_amb] = dict(aent)
                        state_dirty = True
                shard_lag = (
                    (not isinstance(prev_ent, Mapping))
                    or prev_ent.get("completed_count") != cur_summary["completed_count"]
                    or prev_ent.get("ambiguous_count") != cur_summary["ambiguous_count"]
                    or prev_ent.get("actual_usage_usd_q") != cur_summary["actual_usage_usd_q"]
                    or prev_ent.get("ambiguous_spend_usd_q") != cur_summary["ambiguous_spend_usd_q"]
                )
                if l_dirty or (shard_lag and (len(comp_map) > 0 or len(amb_map) > 0)):
                    chat_state["shards"][spec.batch_key] = cur_summary
                    state_dirty = True
                cur_ent = chat_state["shards"].get(spec.batch_key)
                shard_status_map[spec.batch_key] = str(cur_ent.get("status", "")) if isinstance(cur_ent, Mapping) else ""
                for rk, ent in comp_map.items():
                    selected_completed_usd += W2._parse_state_cost_q(ent["actual_usage_usd_q"], rk)
                s_wc = Fraction(0)
                s_pend_wc = Fraction(0)
                s_pend_cnt = 0
                for r in rows:
                    s_wc += r.worst_case_usd
                    rk = W2.make_chat_row_key(r.shard_name, r.row_index, r.custom_id)
                    if rk not in comp_map and rk not in amb_map:
                        s_pend_wc += r.worst_case_usd
                        s_pend_cnt += 1
                shard_wc_map[spec.batch_key] = s_wc
                shard_pending_wc_map[spec.batch_key] = s_pend_wc
                shard_pending_cnt_map[spec.batch_key] = s_pend_cnt

            merged_amb, amb_tot, amb_tr = W2._collect_all_chat_ambiguous_spend(
                output_dir=output_dir,
                chat_state=chat_state,
                selected_ledgers=dry_ledgers,
            )
            if chat_state.get("ambiguous_rows") != merged_amb:
                chat_state["ambiguous_rows"] = {k: dict(v) for k, v in merged_amb.items()}
                state_dirty = True
            if chat_state.get("ambiguous_spend_usd_q") != W2._fraction_q(amb_tot):
                chat_state["ambiguous_spend_usd_q"] = W2._fraction_q(amb_tot)
                state_dirty = True
            amb_by_tr_st = chat_state.setdefault("ambiguous_spend_by_track_q", {"track_a": "0/1", "track_b": "0/1"})
            for tr_k in ("track_a", "track_b"):
                if amb_by_tr_st.get(tr_k) != W2._fraction_q(amb_tr[tr_k]):
                    amb_by_tr_st[tr_k] = W2._fraction_q(amb_tr[tr_k])
                    state_dirty = True
            if state_dirty:
                state["chat"] = chat_state
                save_private_0600_json(state_path, state)

            other_chat_tot, _other_chat_tr = W2._sum_other_chat_shards_spend(
                output_dir=output_dir,
                chat_state=chat_state,
                exclude_shards=frozenset(s.batch_key for s in PHASE2B_BATCH_SPECS),
            )
            batch_committed, _batch_tr = W2.compute_committed_worst_case_breakdown(
                state,
                exclude_keys=frozenset(),
                include_chat=False,
            )
            already_committed_total = batch_committed + other_chat_tot + selected_completed_usd + amb_tot

            active_specs, wave_summary = _build_wave_schedule_and_select(
                specs=specs,
                shard_rows_map=loaded_rows,
                shard_wc_map=shard_wc_map,
                shard_pending_wc_map=shard_pending_wc_map,
                shard_pending_cnt_map=shard_pending_cnt_map,
                already_committed_total=already_committed_total,
                max_budget_usd=max_budget_usd,
                wave_mode=wave_mode,
                max_rows=max_rows,
                canary_rows_per_model=canary_rows_per_model,
                shard_status_map=shard_status_map,
                shard_ledgers_map=dry_ledgers,
            )
            projected_schedule = project_phase2b_wave_schedule(
                specs=specs,
                shard_pending_wc_map=shard_pending_wc_map,
                shard_pending_cnt_map=shard_pending_cnt_map,
                already_committed_total=already_committed_total,
                max_budget_usd=max_budget_usd,
            )
            failed_shards = _find_verification_failed_shards(state)

            # Compute full 24-shard catalog calibrated totals & wave worst-case totals.
            full_rows_total = sum(len(loaded_rows[s.batch_key]) for s in PHASE2B_BATCH_SPECS)
            full_wc_total = sum((shard_wc_map[s.batch_key] for s in PHASE2B_BATCH_SPECS), Fraction(0))
            full_expected_usd = PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW * full_rows_total
            full_expected_thms = PHASE2B_OBSERVED_THMS_PER_ROW * full_rows_total
            full_expected_files = PHASE2B_OBSERVED_FILES_PASS_RATE * full_rows_total

            active_wc_total = Fraction(wave_summary["active_wave_worst_case_usd_q"])
            cum_wave_wc = already_committed_total + active_wc_total
            headroom_wave_wc = max_budget_usd - cum_wave_wc

            manifest_name = (
                "chat_dryrun_manifest.json"
                if mode == "chat" and canary_rows_per_model is None and max_rows is None and len(specs) == len(PHASE2B_BATCH_SPECS)
                else ("dryrun_manifest.json" if mode == "batch" else "chat_dryrun_manifest_subset.json")
            )
            catalog_manifest_name = "phase2b_manifest.json"

            report: dict[str, Any] = {
                "schema_version": PHASE2B_SCHEMA_VERSION,
                "mode": "chat_dry_run" if mode == "chat" else "dry_run",
                "phase": "2b",
                "network_calls": 0,
                "live_spend_usd": "0.000000",
                "model_lock": PHASE2B_ALLOWED_MODEL,
                "excluded_models": list(excluded),
                "active_models": [PHASE2B_ALLOWED_MODEL],
                "concurrency": concurrency,
                "max_rows": max_rows,
                "canary_rows_per_model": canary_rows_per_model,
                "credential_metadata": key_meta,
                "manifest_filename": manifest_name,
                "catalog_manifest_filename": catalog_manifest_name,
                "sha256sums_filename": "SHA256SUMS",
                "plan": {
                    "pricing_policy": "conservative_1.0x_standard_chat_completions",
                    "credit_expiry_pst": W2.CREDIT_EXPIRY_PST,
                    "credit_expiry_utc": W2.CREDIT_EXPIRY_UTC,
                    "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
                    "max_budget_usd": W2.fraction_to_usd_str(max_budget_usd, 6),
                    "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
                    "credit_safety_buffer_usd": W2.fraction_to_usd_str(PHASE2B_CREDIT_SAFETY_BUFFER_USD, 6),
                    "track_a_cap_usd": "0.000000",
                    "track_b_cap_usd": W2.fraction_to_usd_str(track_b_cap_usd, 6),
                    "already_committed_usd": W2.fraction_to_usd_str(already_committed_total, 6),
                    "already_committed_usd_q": W2._fraction_q(already_committed_total),
                    "active_wave": {
                        **wave_summary,
                        "selected_shard_names": [s.batch_key for s in active_specs],
                        "cumulative_wave_worst_case_usd": W2.fraction_to_usd_str(cum_wave_wc, 6),
                        "cumulative_wave_worst_case_usd_q": W2._fraction_q(cum_wave_wc),
                        "wave_budget_headroom_usd": W2.fraction_to_usd_str(headroom_wave_wc, 6),
                        "within_hard_cap": cum_wave_wc <= max_budget_usd,
                        "verification_failed_shards": failed_shards,
                    },
                    "projected_wave_schedule": projected_schedule,
                    "staged_catalog": {
                        "total_shards": len(PHASE2B_BATCH_SPECS),
                        "total_rows": full_rows_total,
                        "pillars_count": len(PHASE2B_PILLAR_ORDER),
                        "domains_count": len(PHASE2B_BATCH_SPECS),
                        "calibrated_actual_usd_per_row": W2.fraction_to_usd_str(PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW, 9),
                        "calibrated_expected_usd": W2.fraction_to_usd_str(full_expected_usd, 6),
                        "calibrated_expected_usd_q": W2._fraction_q(full_expected_usd),
                        "calibrated_headroom_under_33_50_usd": W2.fraction_to_usd_str(
                            PHASE2B_HARD_BUDGET_CEILING_USD - full_expected_usd, 6
                        ),
                        "expected_verified_files_at_a1_rate": round(float(full_expected_files)),
                        "expected_verified_theorems_at_a1_rate": round(float(full_expected_thms)),
                        "full_catalog_theoretical_6144_worst_case_usd": W2.fraction_to_usd_str(full_wc_total, 6),
                        "full_catalog_theoretical_6144_worst_case_usd_q": W2._fraction_q(full_wc_total),
                        "shards": shard_catalog,
                    },
                    "zero_overlap_audit": overlap_audit,
                    "zdr_non_contributor_only": True,
                    "h4_zero_forbidden_provider": True,
                },
            }

            catalog_payload = {
                "schema_version": PHASE2B_SCHEMA_VERSION,
                "phase": "2b",
                "model_lock": PHASE2B_ALLOWED_MODEL,
                "excluded_models": list(excluded),
                "total_shards": len(PHASE2B_BATCH_SPECS),
                "total_rows": full_rows_total,
                "pillars": list(PHASE2B_PILLAR_ORDER),
                "domains": [item["domain"] for item in shard_catalog],
                "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
                "calibrated_expected_usd": W2.fraction_to_usd_str(full_expected_usd, 6),
                "expected_verified_theorems": round(float(full_expected_thms)),
                "zero_overlap_audit": overlap_audit,
                "shards": shard_catalog,
            }
            save_private_0600_json(output_dir / catalog_manifest_name, catalog_payload)
            save_private_0600_json(output_dir / manifest_name, report)

            # Write canonical SHA256SUMS at mode 0600 covering ALL 24 staged input JSONLs + catalog manifest.
            sha_entries: list[tuple[str, str]] = [
                (in_shas[s.batch_key], f"inputs/{s.batch_key}.jsonl")
                for s in PHASE2B_BATCH_SPECS
            ]
            cat_sha = W2.sha256_bytes(W2.read_regular_file_bytes(output_dir / catalog_manifest_name))
            sha_entries.append((cat_sha, catalog_manifest_name))
            sha_entries.sort(key=lambda it: it[1])
            sums_bytes = ("\n".join(f"{dig}  {rel}" for dig, rel in sha_entries) + "\n").encode("utf-8")
            write_private_0600_atomic(output_dir / "SHA256SUMS", sums_bytes)

            # Verify ALL SHA256SUMS entries + strict 0700/0600 across entire output_dir.
            sha_audit = verify_phase2b_sha256sums(output_dir, PHASE2B_BATCH_SPECS, loaded_shas=in_shas)
            perm_audit = enforce_and_verify_private_0600(output_dir, fix_created_files=False)
            report["sha256sums_audit"] = sha_audit
            report["permissions_audit"] = perm_audit
            save_private_0600_json(output_dir / manifest_name, report)
            return report
        finally:
            repair_private_tree_0600_nofollow(output_dir)


def _require_phase2a1_verified_outputs_dir(phase2a1_dir: Path) -> tuple[set[str], set[str]]:
    """Fail-closed pre-key-read/pre-HTTP validation of non-empty Phase-2 A1 verified_outputs/ (P1-1R5, P2-3R5)."""
    ver_dir = phase2a1_dir / "verified_outputs"
    try:
        st_ver = os.lstat(ver_dir)
    except FileNotFoundError:
        st_ver = None
    except OSError as exc:
        raise W2.StateResumeError(
            "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
            f"Phase-2 A1 verified_outputs directory unreadable at {ver_dir}: {exc}",
        ) from exc
    if st_ver is not None and stat.S_ISLNK(st_ver.st_mode):
        raise W2.SecurityGuardError(
            "ERR_PHASE2B_SYMLINK",
            f"symlink forbidden for Phase-2 A1 verified_outputs: {ver_dir.name}",
        )
    W2.require(
        st_ver is not None and stat.S_ISDIR(st_ver.st_mode),
        "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
        f"Phase-2 A1 verified_outputs directory missing at {ver_dir}",
        W2.StateResumeError,
    )
    a1_hashes, a1_rids = W2._load_existing_verified_dedup_state(
        output_dir=phase2a1_dir,
        track="track_b",
        exclude_bkey="",
        state_batches=None,
    )
    W2.require(
        bool(a1_hashes or a1_rids),
        "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
        f"Phase-2 A1 verified_outputs directory at {ver_dir} contains 0 readable track_b verified entries",
        W2.StateResumeError,
    )
    return a1_hashes, a1_rids


def _enforce_phase2a1_verified_output_dedup(
    *,
    output_dir: Path,
    phase2a1_dir: Path,
    selected_specs: Sequence[W2.BatchSpec],
    canary_rows_per_model: int | None = None,
    max_rows: int | None = None,
    require_a1_dir: bool = False,
) -> dict[str, Any]:
    """Post-verify Phase-2b verified_outputs against Phase-2 Option A1 verified_outputs (read-only)."""
    if require_a1_dir:
        a1_hashes, a1_rids = _require_phase2a1_verified_outputs_dir(phase2a1_dir)
    else:
        ver_dir = phase2a1_dir / "verified_outputs"
        try:
            st_ver = os.lstat(ver_dir)
        except OSError:
            st_ver = None
        if st_ver is not None and stat.S_ISLNK(st_ver.st_mode):
            raise W2.SecurityGuardError(
                "ERR_PHASE2B_SYMLINK",
                f"symlink forbidden for Phase-2 A1 verified_outputs: {ver_dir.name}",
            )
        if st_ver is None or not stat.S_ISDIR(st_ver.st_mode):
            return {
                "phase2_a1_outputs_checked": False,
                "a1_output_collisions_removed": 0,
                "floor_failures": [],
                "updated_shards": {},
            }
        a1_hashes, a1_rids = W2._load_existing_verified_dedup_state(
            output_dir=phase2a1_dir,
            track="track_b",
            exclude_bkey="",
            state_batches=None,
        )
        if not a1_hashes and not a1_rids:
            return {
                "phase2_a1_outputs_checked": False,
                "a1_output_collisions_removed": 0,
                "floor_failures": [],
                "updated_shards": {},
            }

    state_path = output_dir / "state.json"
    state = W2.load_or_init_state(state_path)
    chat_state = W2._ensure_chat_state_section(state)
    ver_dir = output_dir / "verified_outputs"
    results_dir = output_dir / "results_chat"
    removed_total = 0
    floor_failures: list[str] = []
    updated_shards: dict[str, dict[str, Any]] = {}
    state_changed = False

    def _filter_jsonl_file(fpath: Path) -> tuple[int, int, str]:
        raw = W2.read_regular_file_bytes(fpath)
        lines = [ln.strip() for ln in raw.decode("utf-8", errors="strict").splitlines() if ln.strip()]
        kept: list[bytes] = []
        rem = 0
        for ln in lines:
            rec = W2.parse_json_strict_text(ln)
            h = W2._record_dedup_hash("track_b", rec)
            rid = str(rec.get("record_id", "")).strip()
            if (h is not None and h in a1_hashes) or (rid and rid in a1_rids):
                rem += 1
            else:
                kept.append(W2.canonical_json_bytes(rec))
        if rem > 0:
            if kept:
                kept_bytes = b"".join(kept)
                write_private_0600_atomic(fpath, kept_bytes)
                return rem, len(kept), W2.sha256_bytes(kept_bytes)
            W2._remove_regular_file_nofollow(fpath)
            return rem, 0, ""
        return 0, len(kept), ""

    for sp in selected_specs:
        sname = sp.batch_key
        vpath = ver_dir / f"{sname}_verified.jsonl"
        if vpath.is_file():
            rem, kept_cnt, new_sha = _filter_jsonl_file(vpath)
            if rem > 0:
                removed_total += rem
                state_changed = True
                sh_ent = chat_state["shards"].get(sname)
                acc_floor = W2.evaluate_phase2_acceptance_floor(kept_cnt, sp.count)
                failed_floor = (kept_cnt == 0) or (not acc_floor["passed"])
                if failed_floor:
                    W2._remove_regular_file_nofollow(vpath)
                    floor_failures.append(sname)
                    if isinstance(sh_ent, dict):
                        sh_ent["status"] = "verification_failed"
                if isinstance(sh_ent, dict) and isinstance(sh_ent.get("verification_summary"), dict):
                    vs = sh_ent["verification_summary"]
                    vs["accepted_unique_count"] = kept_cnt
                    vs["accepted_unique_records"] = kept_cnt
                    vs["verified_jsonl_sha256"] = "" if failed_floor else new_sha
                    vs["phase2a1_collisions_removed"] = rem
                    vs["phase2_acceptance_floor"] = acc_floor
                if isinstance(sh_ent, dict):
                    updated_shards[sname] = dict(sh_ent)

        if (canary_rows_per_model is not None) or (max_rows is not None):
            for cpath in sorted(results_dir.glob(f"{sname}_canary_*_verified.jsonl")):
                if not cpath.is_file():
                    continue
                rem_c, kept_c, new_c_sha = _filter_jsonl_file(cpath)
                if rem_c > 0:
                    removed_total += rem_c
                    state_changed = True
                    sh_ent = chat_state["shards"].get(sname)
                    is_already_verified = (
                        isinstance(sh_ent, dict)
                        and str(sh_ent.get("status", "")) in W2.VERIFIED_SHARD_STATUSES
                    )
                    cpm = chat_state.get("canary_passed_models")
                    if kept_c == 0:
                        if isinstance(cpm, dict):
                            cpm.pop(sp.model, None)
                        chat_state.pop("phase2b_canary_gate", None)
                        W2._remove_regular_file_nofollow(results_dir / f"{sname}_canary_receipt.jsonl")
                        floor_failures.append(sname)
                        if isinstance(sh_ent, dict) and (not is_already_verified):
                            sh_ent["status"] = "verification_failed"
                    elif canary_rows_per_model is not None:
                        if isinstance(cpm, dict) and sp.model in cpm and isinstance(cpm[sp.model], dict):
                            cpm[sp.model]["accepted_unique_count"] = kept_c
                            cpm[sp.model]["canary_verified_sha256"] = new_c_sha
                        if isinstance(chat_state.get("phase2b_canary_gate"), dict):
                            chat_state["phase2b_canary_gate"]["canary_verified_sha256"] = new_c_sha
                    if (
                        (not is_already_verified)
                        and isinstance(sh_ent, dict)
                        and isinstance(sh_ent.get("verification_summary"), dict)
                    ):
                        vs = sh_ent["verification_summary"]
                        vs["accepted_unique_count"] = kept_c
                        vs["accepted_unique_records"] = kept_c
                        vs["verified_jsonl_sha256"] = "" if kept_c == 0 else new_c_sha
                        vs["phase2a1_collisions_removed"] = rem_c
                    if (not is_already_verified) and isinstance(sh_ent, dict):
                        updated_shards[sname] = dict(sh_ent)

    if state_changed:
        save_private_0600_json(state_path, state)
    return {
        "phase2_a1_outputs_checked": True,
        "a1_output_collisions_removed": removed_total,
        "floor_failures": floor_failures,
        "updated_shards": updated_shards,
    }


def run_phase2b_chat_live_or_offline(
    *,
    client: Any | None,
    specs: Sequence[W2.BatchSpec],
    output_dir: Path,
    phase1_dir: Path,
    phase2a1_dir: Path,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    concurrency: int = W2.DEFAULT_CHAT_CONCURRENCY,
    max_rows: int | None = None,
    max_retries: int = W2.DEFAULT_CHAT_MAX_RETRIES,
    retry_ambiguous: bool = False,
    retry_backoff_base_sec: float | None = None,
    jitter_fn: Any | None = None,
    sleep_fn: Any | None = None,
    run_live_lean: bool = False,
    run_leanchecker: bool = False,
    leanchecker_timeout_sec: int = W2.DEFAULT_LEANCHECKER_TIMEOUT_SEC,
    offline_verify_only: bool = False,
    canary_rows_per_model: int | None = None,
    require_canary_pass: bool = True,
    exclude_models: Sequence[str] | str | None = None,
    wave_mode: str = "auto",
    require_prior_disk: bool = True,
) -> dict[str, Any]:
    """Fail-closed live chat or $0 offline verification wrapper with 0600 & Phase-2b invariants."""
    excluded = validate_phase2b_model_lock(specs, exclude_models)
    if max_rows is not None:
        mr_chk = W2.require_exact_int(max_rows, "max_rows")
        W2.require(
            1 <= mr_chk <= 100_000,
            "ERR_MAX_ROWS_RANGE",
            f"max_rows {mr_chk} outside [1, 100000]",
            W2.SchemaValidationError,
        )
    validate_phase2b_budget_caps(
        max_budget_usd=max_budget_usd,
        track_a_cap_usd=track_a_cap_usd,
        track_b_cap_usd=track_b_cap_usd,
        canary_mode=(canary_rows_per_model is not None),
    )
    require_phase2b_dirs_disjoint(output_dir, phase1_dir, phase2a1_dir)
    _ensure_phase2b_tree_0700(output_dir)

    # P2-5: Hold outer Phase-2b flock across preflight -> wave selection -> W2.execute_live_chat -> dedup -> 0600 audit.
    # P1-4: Wrap entire live/offline lifecycle in try/finally 0600/0700 repair so crashes never leave 0644 files.
    with W2.acquire_output_dir_lock(output_dir, lock_name=PHASE2B_LOCK_FILENAME):
        try:
            active_specs: tuple[W2.BatchSpec, ...] = tuple(specs)
            w2_max_rows: int | None = max_rows
            w2_max_budget: Fraction = max_budget_usd
            w2_track_b_cap: Fraction = track_b_cap_usd
            wave_summary: dict[str, Any] = {}
            with W2.acquire_output_dir_lock(output_dir):
                state_path = output_dir / "state.json"
                state = W2.load_or_init_state(state_path)
                chat_state = W2._ensure_chat_state_section(state)
                if not offline_verify_only:
                    if (canary_rows_per_model is None) and require_canary_pass:
                        validate_phase2b_canary_receipt(state, output_dir=output_dir)
                    # P1-3R / P1-1R4: Block unconditionally on ALL full-shard verification_failed
                    # (never laundering REPRO2), while permitting partial-prefix canary retry /
                    # post-fresh-canary progression without shrinking a failed partial shard.
                    _require_no_verification_failed_shards(
                        state,
                        output_dir=output_dir,
                        allow_partial_shards=(canary_rows_per_model is not None) or bool(require_canary_pass),
                        shard_slice_limits=_compute_slice_limits(
                            active_specs,
                            canary_rows_per_model=canary_rows_per_model,
                            max_rows=max_rows,
                        ),
                    )
                elif (canary_rows_per_model is not None) or (max_rows is not None):
                    # P1-3R / P1-1R4: Block full-shard verification_failed from offline partial/canary
                    # laundering, while permitting offline re-verify of partial-prefix failures when
                    # the selected slice covers all already-completed rows (no shrinking).
                    _require_no_verification_failed_shards(
                        state,
                        output_dir=output_dir,
                        allow_partial_shards=True,
                        shard_slice_limits=_compute_slice_limits(
                            active_specs,
                            canary_rows_per_model=canary_rows_per_model,
                            max_rows=max_rows,
                        ),
                    )
                else:
                    # P2-6R / P1-1R4: Pre-dispatch barrier for non-selected full-shard verification_failed
                    # in full offline verify (partial failures elsewhere do not brick unrelated shard verifies).
                    _require_no_verification_failed_shards(
                        state,
                        output_dir=output_dir,
                        allow_reverify_shards=frozenset(s.batch_key for s in active_specs),
                        allow_partial_shards=True,
                    )

                loaded_rows: dict[str, list[Any]] = {}
                in_shas: dict[str, str] = {}
                global_cids: set[str] = set()
                for sp in active_specs:
                    in_path = output_dir / "inputs" / f"{sp.batch_key}.jsonl"
                    W2.require(
                        in_path.exists(),
                        "ERR_STAGED_INPUT_MISSING",
                        f"staged input {in_path.name} missing; run --dry-run first",
                        W2.StateResumeError,
                    )
                    rows, in_sha = W2.load_staged_chat_shard_rows(
                        in_path,
                        shard_name=sp.batch_key,
                        expected_track="track_b",
                        expected_model=PHASE2B_ALLOWED_MODEL,
                        expected_reasoning_effort=PHASE2B_REASONING_EFFORT,
                        expected_max_completion_tokens=PHASE2B_MAX_COMPLETION_TOKENS,
                        global_seen_cids=global_cids,
                    )
                    loaded_rows[sp.batch_key] = rows
                    in_shas[sp.batch_key] = in_sha

                if max_rows is not None:
                    _require_no_verification_failed_shards(
                        state,
                        output_dir=output_dir,
                        allow_partial_shards=offline_verify_only or bool(require_canary_pass),
                        shard_slice_limits=_compute_slice_limits(
                            active_specs,
                            loaded_rows=loaded_rows,
                            max_rows=max_rows,
                        ),
                    )

                sha_audit_live = verify_phase2b_sha256sums(output_dir, active_specs, loaded_shas=in_shas)
                W2.require(
                    sha_audit_live is not None,
                    "ERR_STAGED_SHA256SUMS_MISSING",
                    "SHA256SUMS missing from output_dir; run --dry-run first",
                    W2.StateResumeError,
                )
                _verify_phase2b_live_manifest_and_generator_shas(
                    output_dir,
                    active_specs,
                    loaded_shas=in_shas,
                    loaded_rows=loaded_rows,
                )
                prior_index = load_prior_wave_prompt_index(
                    phase1_dir=phase1_dir,
                    phase2a1_dir=phase2a1_dir,
                    require_disk_inputs=require_prior_disk,
                )
                if require_prior_disk:
                    _require_phase2a1_verified_outputs_dir(phase2a1_dir)
                reqs_by_shard = {
                    sp.batch_key: [{"custom_id": r.custom_id, "body": r.body} for r in rlist]
                    for sp, rlist in ((sp, loaded_rows[sp.batch_key]) for sp in active_specs)
                }
                assert_zero_phase2b_prior_overlap(reqs_by_shard, prior_index)

                if not offline_verify_only:
                    shard_wc_map: dict[str, Fraction] = {}
                    shard_pend_wc_map: dict[str, Fraction] = {}
                    shard_pend_cnt_map: dict[str, int] = {}
                    shard_status_map: dict[str, str] = {}
                    selected_completed_usd = Fraction(0)
                    dry_ledgers: dict[str, dict[str, Any]] = {}
                    for sp in active_specs:
                        rows = loaded_rows[sp.batch_key]
                        led, _jl, _rc, _d = W2._reconcile_chat_shard_state(
                            output_dir=output_dir,
                            spec=sp,
                            staged_rows=rows,
                            input_sha256=in_shas[sp.batch_key],
                            chat_state=chat_state,
                        )
                        dry_ledgers[sp.batch_key] = led
                        cur_ent = chat_state["shards"].get(sp.batch_key)
                        shard_status_map[sp.batch_key] = (
                            str(cur_ent.get("status", "")) if isinstance(cur_ent, Mapping) else ""
                        )
                        for rk, ent in led["completed_rows"].items():
                            selected_completed_usd += W2._parse_state_cost_q(ent["actual_usage_usd_q"], rk)
                        s_wc = Fraction(0)
                        s_pwc = Fraction(0)
                        s_pcnt = 0
                        for r in rows:
                            s_wc += r.worst_case_usd
                            rk = W2.make_chat_row_key(r.shard_name, r.row_index, r.custom_id)
                            if rk not in led["completed_rows"] and rk not in led.get("ambiguous_rows", {}):
                                s_pwc += r.worst_case_usd
                                s_pcnt += 1
                        shard_wc_map[sp.batch_key] = s_wc
                        shard_pend_wc_map[sp.batch_key] = s_pwc
                        shard_pend_cnt_map[sp.batch_key] = s_pcnt

                    _ma, amb_tot, _atr = W2._collect_all_chat_ambiguous_spend(
                        output_dir=output_dir,
                        chat_state=chat_state,
                        selected_ledgers=dry_ledgers,
                    )
                    other_chat_tot, _other_chat_tr = W2._sum_other_chat_shards_spend(
                        output_dir=output_dir,
                        chat_state=chat_state,
                        exclude_shards=frozenset(s.batch_key for s in active_specs),
                    )
                    batch_committed, _btr = W2.compute_committed_worst_case_breakdown(
                        state,
                        exclude_keys=frozenset(),
                        include_chat=False,
                    )
                    already_committed = batch_committed + other_chat_tot + selected_completed_usd + amb_tot
                    active_specs, wave_summary = _build_wave_schedule_and_select(
                        specs=active_specs,
                        shard_rows_map=loaded_rows,
                        shard_wc_map=shard_wc_map,
                        shard_pending_wc_map=shard_pend_wc_map,
                        shard_pending_cnt_map=shard_pend_cnt_map,
                        already_committed_total=already_committed,
                        max_budget_usd=max_budget_usd,
                        wave_mode=wave_mode,
                        max_rows=max_rows,
                        canary_rows_per_model=canary_rows_per_model,
                        shard_status_map=shard_status_map,
                        shard_ledgers_map=dry_ledgers,
                    )
                    # P1-1: Align --max-rows cleanly with immutable W2.execute_live_chat's $1.00 partial-shard cap.
                    if max_rows is not None:
                        sel_total_rows = sum(len(loaded_rows[s.batch_key]) for s in active_specs)
                        if max_rows >= sel_total_rows:
                            w2_max_rows = None
                        else:
                            cum_wc_q = Fraction(wave_summary["cumulative_wave_worst_case_usd_q"])
                            if cum_wc_q <= W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD:
                                w2_max_budget = min(max_budget_usd, W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD)
                                w2_track_b_cap = min(track_b_cap_usd, W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD)
                            else:
                                raise W2.BudgetCapExceededError(
                                    "ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP",
                                    (
                                        f"Partial-shard live --max-rows {max_rows} cumulative worst-case "
                                        f"(${W2.fraction_to_usd_str(cum_wc_q, 6)}) exceeds base engine's "
                                        f"${W2.fraction_to_usd_str(W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD, 2)} "
                                        f"partial-slice cap; use whole-shard multiples (e.g., 720) or --wave-mode auto"
                                    ),
                                )
                else:
                    if max_rows is not None:
                        rem = max_rows
                        mr_off: list[W2.BatchSpec] = []
                        for s in active_specs:
                            if rem <= 0:
                                break
                            mr_off.append(s)
                            rem -= min(len(loaded_rows[s.batch_key]), rem)
                        active_specs = tuple(mr_off)
                        sel_total_rows = sum(len(loaded_rows[s.batch_key]) for s in active_specs)
                        if max_rows >= sel_total_rows:
                            w2_max_rows = None
                        else:
                            # P2-4R: Pre-check cumulative spend before clamping to W2's $1.00 partial-slice cap.
                            sel_comp_off = Fraction(0)
                            off_ledgers: dict[str, dict[str, Any]] = {}
                            for sp_off in active_specs:
                                led_off, _jl, _rc, _d = W2._reconcile_chat_shard_state(
                                    output_dir=output_dir,
                                    spec=sp_off,
                                    staged_rows=loaded_rows[sp_off.batch_key],
                                    input_sha256=in_shas[sp_off.batch_key],
                                    chat_state=chat_state,
                                )
                                off_ledgers[sp_off.batch_key] = led_off
                                for rk_off, ent_off in led_off["completed_rows"].items():
                                    sel_comp_off += W2._parse_state_cost_q(ent_off["actual_usage_usd_q"], rk_off)
                            _ma_off, amb_off, _atr_off = W2._collect_all_chat_ambiguous_spend(
                                output_dir=output_dir,
                                chat_state=chat_state,
                                selected_ledgers=off_ledgers,
                            )
                            other_off, _other_tr_off = W2._sum_other_chat_shards_spend(
                                output_dir=output_dir,
                                chat_state=chat_state,
                                exclude_shards=frozenset(s.batch_key for s in active_specs),
                            )
                            batch_off, _btr_off = W2.compute_committed_worst_case_breakdown(
                                state,
                                exclude_keys=frozenset(),
                                include_chat=False,
                            )
                            already_committed_off = batch_off + other_off + sel_comp_off + amb_off
                            if already_committed_off > W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD:
                                raise W2.BudgetCapExceededError(
                                    "ERR_PHASE2B_OFFLINE_PARTIAL_MAX_ROWS_CAP",
                                    (
                                        f"Offline partial-shard --max-rows {max_rows} cannot run once cumulative spend "
                                        f"(${W2.fraction_to_usd_str(already_committed_off, 6)}) exceeds base engine's "
                                        f"${W2.fraction_to_usd_str(W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD, 2)} "
                                        f"partial-slice cap; omit --max-rows or pass whole-shard multiples (e.g., 720) / --only-shard"
                                    ),
                                )
                            w2_max_budget = min(max_budget_usd, W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD)
                            w2_track_b_cap = min(track_b_cap_usd, w2_max_budget)
                    wave_summary = {
                        "wave_mode": "offline_verify",
                        "active_wave_shards": len(active_specs),
                        "active_wave_rows": sum(len(loaded_rows[s.batch_key]) for s in active_specs),
                        "selected_shard_names": [s.batch_key for s in active_specs],
                        "active_wave_worst_case_usd": "0.000000",
                        "active_wave_worst_case_usd_q": "0/1",
                        "max_budget_usd": W2.fraction_to_usd_str(max_budget_usd, 6),
                        "hard_budget_ceiling_usd": W2.fraction_to_usd_str(PHASE2B_HARD_BUDGET_CEILING_USD, 6),
                        "remaining_credit_usd": W2.fraction_to_usd_str(PHASE2B_REMAINING_CREDIT_USD, 6),
                        "within_hard_cap": True,
                        "deferred_shards": [],
                        "deferred_rows": 0,
                        "all_shards_complete": False,
                    }

            # P2-6R: Force atomic os.open(..., 0o600) on ALL W2 writes inside output_dir (zero mid-wave 0644 window).
            with _enforce_private_0600_w2_writes(output_dir):
                if (not offline_verify_only) and len(active_specs) == 0:
                    # P2-4: All shards already complete & verified -> 0-HTTP integrity verification pass.
                    res = W2.execute_live_chat(
                        client=None,
                        specs=specs,
                        output_dir=output_dir,
                        max_budget_usd=max_budget_usd,
                        track_a_cap_usd=track_a_cap_usd,
                        track_b_cap_usd=track_b_cap_usd,
                        concurrency=concurrency,
                        max_rows=None,
                        max_retries=max_retries,
                        retry_ambiguous=retry_ambiguous,
                        retry_backoff_base_sec=retry_backoff_base_sec,
                        jitter_fn=jitter_fn,
                        sleep_fn=sleep_fn,
                        run_live_lean=run_live_lean,
                        run_leanchecker=run_leanchecker,
                        leanchecker_timeout_sec=leanchecker_timeout_sec,
                        offline_verify_only=True,
                        phase2_mode=True,
                        phase1_dir=phase1_dir,
                        require_phase1_disk=require_prior_disk,
                        canary_rows_per_model=None,
                        require_canary_pass=False,
                        exclude_models=excluded,
                    )
                    res["network_calls"] = 0
                    res["live_spend_usd"] = "0.000000"
                else:
                    res = W2.execute_live_chat(
                        client=client,
                        specs=active_specs,
                        output_dir=output_dir,
                        max_budget_usd=w2_max_budget,
                        track_a_cap_usd=track_a_cap_usd,
                        track_b_cap_usd=w2_track_b_cap,
                        concurrency=concurrency,
                        max_rows=w2_max_rows,
                        max_retries=max_retries,
                        retry_ambiguous=retry_ambiguous,
                        retry_backoff_base_sec=retry_backoff_base_sec,
                        jitter_fn=jitter_fn,
                        sleep_fn=sleep_fn,
                        run_live_lean=run_live_lean,
                        run_leanchecker=run_leanchecker,
                        leanchecker_timeout_sec=leanchecker_timeout_sec,
                        offline_verify_only=offline_verify_only,
                        phase2_mode=True,
                        phase1_dir=phase1_dir,
                        require_phase1_disk=require_prior_disk,
                        canary_rows_per_model=canary_rows_per_model,
                        require_canary_pass=False,
                        exclude_models=excluded,
                    )
                    res["max_rows"] = max_rows

            dedup_specs = active_specs if active_specs else specs
            with W2.acquire_output_dir_lock(output_dir):
                a1_dedup = _enforce_phase2a1_verified_output_dedup(
                    output_dir=output_dir,
                    phase2a1_dir=phase2a1_dir,
                    selected_specs=dedup_specs,
                    canary_rows_per_model=canary_rows_per_model,
                    max_rows=max_rows,
                    require_a1_dir=require_prior_disk,
                )
                updated_shards = a1_dedup.pop("updated_shards", {})
                if updated_shards and isinstance(res.get("shards"), list):
                    for sr in res["shards"]:
                        if isinstance(sr, dict) and sr.get("shard_name") in updated_shards:
                            upd = updated_shards[sr["shard_name"]]
                            sr["status"] = upd.get("status", sr.get("status"))
                            if isinstance(upd.get("verification_summary"), Mapping):
                                sr["verification_summary"] = dict(upd["verification_summary"])
                if a1_dedup["floor_failures"]:
                    res["overall_pass"] = False
                    res["verified_all"] = False
                    res["verification_status"] = "failed"
                    for ff in a1_dedup["floor_failures"]:
                        res.setdefault("failures", []).append(
                            {
                                "shard_name": ff,
                                "row_index": -1,
                                "custom_id": "",
                                "reason_code": "ERR_PHASE2B_A1_DEDUP_FLOOR",
                                "detail": f"shard {ff} failed acceptance/canary floor after Phase-2 A1 output dedup",
                            }
                        )

                # Persist/clear canonical Phase-2b canary gate snapshot (P0-1), scope partial-prefix
                # verification_failed cleanly (P1-1R4), and enforce fail-closed verification_failed checks (P1-3).
                state_path = output_dir / "state.json"
                post_state = W2.load_or_init_state(state_path)
                post_chat = W2._ensure_chat_state_section(post_state)
                post_state_dirty = False

                # P1-1R4: Scope failed partial-prefix (--phase2b-canary / partial --max-rows) shards
                # to 'partial_verification_failed' AND invalidate the canary gate so live launch
                # fails closed until a fresh canary passes, without permanently bricking output_dir.
                _full_pre_scope, _partial_pre_scope = _classify_verification_failed_shards(
                    post_state,
                    output_dir=output_dir,
                )
                active_shard_keys = {s.batch_key for s in dedup_specs}
                new_partial_failed: list[str] = []
                shards_post_map = post_chat.get("shards")
                if isinstance(shards_post_map, dict):
                    for sname_pf in sorted(_partial_pre_scope):
                        if sname_pf not in active_shard_keys:
                            continue
                        sh_pf = shards_post_map.get(sname_pf)
                        if isinstance(sh_pf, dict) and str(sh_pf.get("status", "")) == "verification_failed":
                            sh_pf["status"] = PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS
                            post_state_dirty = True
                            new_partial_failed.append(sname_pf)
                if new_partial_failed:
                    if isinstance(res.get("shards"), list):
                        for sr in res["shards"]:
                            if isinstance(sr, dict) and sr.get("shard_name") in new_partial_failed:
                                sr["status"] = PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS
                    prior_rcpt_shards: set[str] = set(new_partial_failed)
                    cpm_inv = post_chat.get("canary_passed_models")
                    if isinstance(cpm_inv, dict):
                        old_rec = cpm_inv.pop(PHASE2B_ALLOWED_MODEL, None)
                        if old_rec is not None:
                            post_state_dirty = True
                            if isinstance(old_rec, Mapping) and isinstance(old_rec.get("shard_name"), str):
                                prior_rcpt_shards.add(str(old_rec["shard_name"]))
                    old_p2b_cg = post_chat.pop("phase2b_canary_gate", None)
                    if old_p2b_cg is not None:
                        post_state_dirty = True
                        if isinstance(old_p2b_cg, Mapping):
                            sc = old_p2b_cg.get("shards_checked")
                            if isinstance(sc, list):
                                for sn_sc in sc:
                                    if isinstance(sn_sc, str):
                                        prior_rcpt_shards.add(sn_sc)
                    for sn_rm in sorted(prior_rcpt_shards):
                        if sn_rm in PHASE2B_SHARD_KEY_SET:
                            W2._remove_regular_file_nofollow(
                                output_dir / "results_chat" / f"{sn_rm}_canary_receipt.jsonl"
                            )

                canary_gate_valid = False
                if canary_rows_per_model is not None:
                    cpm_post = post_chat.get("canary_passed_models")
                    cg_post = post_chat.get("canary_quality_gate")
                    if (
                        res.get("overall_pass") is True
                        and not a1_dedup["floor_failures"]
                        and not new_partial_failed
                        and isinstance(cpm_post, Mapping)
                        and PHASE2B_ALLOWED_MODEL in cpm_post
                        and _is_valid_canary_gate_obj(cg_post, require_model=True)
                    ):
                        p2b_gate_obj = dict(cg_post)
                        can_rec_post = cpm_post.get(PHASE2B_ALLOWED_MODEL)
                        if isinstance(can_rec_post, dict):
                            can_rel_post = can_rec_post.get("canary_verified_path")
                            sname_post = can_rec_post.get("shard_name")
                            rows_chk_post = can_rec_post.get("rows_checked")
                            valid_post_rel = (
                                isinstance(sname_post, str)
                                and sname_post in PHASE2B_SHARD_KEY_SET
                                and type(rows_chk_post) is int
                                and isinstance(can_rel_post, str)
                                and can_rel_post
                                in (
                                    f"results_chat/{sname_post}_canary_{rows_chk_post}_verified.jsonl",
                                    f"verified_outputs/{sname_post}_verified.jsonl",
                                )
                            )
                            if valid_post_rel and (output_dir / can_rel_post).is_file():
                                can_bytes_post = W2.read_regular_file_bytes(output_dir / can_rel_post)
                                can_disk_sha = W2.sha256_bytes(can_bytes_post)
                                p2b_gate_obj["canary_verified_path"] = can_rel_post
                                p2b_gate_obj["canary_verified_sha256"] = can_disk_sha
                                if can_rec_post.get("canary_verified_sha256") != can_disk_sha:
                                    can_rec_post["canary_verified_sha256"] = can_disk_sha
                                    post_state_dirty = True
                                receipt_rel_post = f"results_chat/{sname_post}_canary_receipt.jsonl"
                                write_private_0600_atomic(output_dir / receipt_rel_post, can_bytes_post)
                                p2b_gate_obj["canary_receipt_path"] = receipt_rel_post
                                if can_rec_post.get("canary_receipt_path") != receipt_rel_post:
                                    can_rec_post["canary_receipt_path"] = receipt_rel_post
                                    post_state_dirty = True
                        if post_chat.get("phase2b_canary_gate") != p2b_gate_obj:
                            post_chat["phase2b_canary_gate"] = p2b_gate_obj
                            post_state_dirty = True
                        try:
                            validate_phase2b_canary_receipt(post_state, output_dir=output_dir)
                            canary_gate_valid = True
                        except W2.SecurityGuardError:
                            canary_gate_valid = False
                    if not canary_gate_valid:
                        if "phase2b_canary_gate" in post_chat:
                            post_chat.pop("phase2b_canary_gate", None)
                            post_state_dirty = True
                        for sp_fail in active_specs:
                            W2._remove_regular_file_nofollow(
                                output_dir / "results_chat" / f"{sp_fail.batch_key}_canary_receipt.jsonl"
                            )
                        res["overall_pass"] = False
                        res["verified_all"] = False
                        res["verification_status"] = "failed"
                        existing_codes = {
                            str(f.get("reason_code", ""))
                            for f in res.get("failures", [])
                            if isinstance(f, Mapping)
                        }
                        if "ERR_PHASE2B_CANARY_GATE_NOT_MINTED" not in existing_codes and not res.get("failures"):
                            res.setdefault("failures", []).append(
                                {
                                    "shard_name": active_specs[0].batch_key if active_specs else "",
                                    "row_index": -1,
                                    "custom_id": "",
                                    "reason_code": "ERR_PHASE2B_CANARY_GATE_NOT_MINTED",
                                    "detail": (
                                        "Phase-2b canary run did not mint/preserve a valid phase2b_canary_gate "
                                        "(offline verify cannot mint live canary clearance)"
                                    ),
                                }
                            )
                if post_state_dirty:
                    save_private_0600_json(state_path, post_state)

                full_failed_after, partial_failed_after = _classify_verification_failed_shards(
                    post_state,
                    output_dir=output_dir,
                )
                failed_after = set(full_failed_after) | {
                    sn for sn in partial_failed_after if sn in active_shard_keys
                }
                if isinstance(res.get("shards"), list):
                    for sr in res["shards"]:
                        if (
                            isinstance(sr, Mapping)
                            and str(sr.get("status", ""))
                            in ("verification_failed", PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS)
                        ):
                            sn = sr.get("shard_name")
                            if isinstance(sn, str) and sn:
                                failed_after.add(sn)
                if failed_after:
                    res["overall_pass"] = False
                    res["verified_all"] = False
                    res["verification_status"] = "failed"
                    existing_fail_shards = {
                        str(f.get("shard_name", ""))
                        for f in res.get("failures", [])
                        if isinstance(f, Mapping)
                    }
                    for ff in sorted(failed_after):
                        if ff not in existing_fail_shards:
                            res.setdefault("failures", []).append(
                                {
                                    "shard_name": ff,
                                    "row_index": -1,
                                    "custom_id": "",
                                    "reason_code": "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                                    "detail": f"shard {ff} has status='verification_failed'",
                                }
                            )

                # Tighten any W2-created 0644 files (e.g. verified_outputs/*_verified.jsonl), then strictly audit!
                dirs_tightened, files_tightened = repair_private_tree_0600_nofollow(output_dir)
                perm_audit = enforce_and_verify_private_0600(output_dir, fix_created_files=False)
                perm_audit["dirs_tightened_from_w2"] = dirs_tightened
                perm_audit["files_tightened_from_w2"] = files_tightened

            # P1-2: Reconcile post-wave spend and surface wave_summary / catalog_complete honestly.
            actual_summary = res.get("actual_usage_summary", {})
            cum_spent_q_str = actual_summary.get("cumulative_spent_usd_q", "0/1") if isinstance(actual_summary, Mapping) else "0/1"
            post_spent_q = Fraction(cum_spent_q_str)
            wave_summary["post_wave_cumulative_spent_usd"] = W2.fraction_to_usd_str(post_spent_q, 6)
            wave_summary["post_wave_cumulative_spent_usd_q"] = W2._fraction_q(post_spent_q)
            wave_summary["post_wave_remaining_budget_usd"] = W2.fraction_to_usd_str(
                max(Fraction(0), max_budget_usd - post_spent_q), 6
            )
            wave_summary["post_wave_remaining_credit_usd"] = W2.fraction_to_usd_str(
                max(Fraction(0), PHASE2B_REMAINING_CREDIT_USD - post_spent_q), 6
            )
            has_deferred = (
                len(wave_summary.get("deferred_shards", [])) > 0
                or int(wave_summary.get("deferred_rows", 0)) > 0
            )
            wave_verified_all = bool(res.get("verified_all"))
            res["wave_verified_all"] = wave_verified_all
            if has_deferred and res.get("verified_all") is True:
                res["verified_all"] = False
            full_catalog_scope = (
                len(specs) == len(PHASE2B_BATCH_SPECS)
                and {s.batch_key for s in specs} == {s.batch_key for s in PHASE2B_BATCH_SPECS}
            )
            catalog_complete = (
                full_catalog_scope
                and res.get("overall_pass") is True
                and wave_verified_all
                and (not has_deferred)
                and (not full_failed_after)
                and (not partial_failed_after)
                and (a1_dedup.get("phase2_a1_outputs_checked") is True)
                and (canary_rows_per_model is None)
                and (max_rows is None)
            )
            if res.get("overall_pass") is not True:
                wave_status = "failed"
            elif canary_rows_per_model is not None:
                wave_status = "canary_passed" if canary_gate_valid else "failed"
            elif max_rows is not None:
                wave_status = "partial_rows_passed"
            elif catalog_complete:
                wave_status = "catalog_complete"
            elif has_deferred:
                wave_status = "wave_complete_deferred_remaining"
            else:
                wave_status = "wave_complete"

            res["phase"] = "2b"
            res["model_lock"] = PHASE2B_ALLOWED_MODEL
            res["wave_summary"] = wave_summary
            res["catalog_complete"] = catalog_complete
            res["wave_status"] = wave_status
            res["phase2a1_output_dedup"] = a1_dedup
            res["permissions_audit"] = perm_audit
            return res
        finally:
            repair_private_tree_0600_nofollow(output_dir)


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Fail-closed Meta API Wave-2 Phase-2b Synthesizer (100% muse-ember-1.0, $33.50 Hard Cap)",
    )
    parser.add_argument("--dry-run", action="store_true", default=False, help="Zero-HTTP dry-run staging (default).")
    parser.add_argument("--live", action="store_true", default=False, help="Enable live dispatch (REQUIRES --confirm-live-spend).")
    parser.add_argument("--confirm-live-spend", action="store_true", default=False, help="Second safety gate confirming live spend.")
    parser.add_argument("--phase2b-canary", action="store_true", default=False, help="Canary-first mode (<=5 ember rows, <=$0.10 cap).")
    parser.add_argument("--canary-rows-per-model", type=int, default=None, help="Rows for --phase2b-canary ([1, 5], default: 5).")
    parser.add_argument("--mode", choices=("chat", "batch"), default="chat", help="Transport mode (default: chat).")
    parser.add_argument("--max-usd", default=None, help="Hard cumulative USD cap (default/ceiling: 33.50).")
    parser.add_argument("--max-budget-usd", default=None, help="Alias for --max-usd (default/ceiling: 33.50).")
    parser.add_argument("--track-a-cap-usd", default=None, help="Track A cap (locked to 0.00 in Phase-2b).")
    parser.add_argument("--track-b-cap-usd", default=None, help="Track B cap (default/ceiling: 33.50).")
    parser.add_argument("--exclude-models", action="append", default=None, help="Excluded models (must include muse-wonder-1.0 and muse-spark-1.3).")
    parser.add_argument("--only-shard", type=str, default=None, help="Optional single Phase-2b shard batch_key.")
    parser.add_argument("--wave-mode", choices=("auto", "strict_all"), default="auto", help="Wave budget admission mode (default: auto).")
    parser.add_argument("--output-dir", type=Path, default=DEFAULT_PHASE2B_OUTPUT_DIR, help="Private 0700/0600 output directory (default: staged_phase2b).")
    parser.add_argument("--phase1-dir", type=Path, default=DEFAULT_PHASE1_DIR, help="Read-only Phase-1 directory (default: staged).")
    parser.add_argument("--phase2a1-dir", type=Path, default=DEFAULT_PHASE2A1_DIR, help="Read-only Phase-2 A1 directory (default: staged_phase2).")
    parser.add_argument("--allow-missing-prior-disk", action="store_true", default=False, help="For isolated unit tests without full staged/ dirs on disk.")
    parser.add_argument("--key-path", type=Path, default=W2.DEFAULT_KEY_PATH, help="Path to 0600 Meta API key file.")
    parser.add_argument("--require-llm-prefix", action="store_true", default=False, help="Require legacy LLM| prefix.")
    parser.add_argument("--skip-key-stat", action="store_true", default=False, help="Skip metadata-only lstat on key_path in --dry-run.")
    parser.add_argument("--concurrency", type=int, default=W2.DEFAULT_CHAT_CONCURRENCY, help="Chat worker concurrency [1, 16].")
    parser.add_argument(
        "--max-rows",
        type=int,
        default=None,
        help=(
            "Optional chat prefix row cap (whole-shard multiples up to --max-usd <= 33.50; "
            "partial-shard slices require cumulative spend + slice worst-case <= $1.00 base-engine cap)."
        ),
    )
    parser.add_argument("--chat-timeout-sec", type=int, default=W2.DEFAULT_CHAT_TIMEOUT_SEC, help="Per-request HTTP timeout.")
    parser.add_argument("--chat-max-retries", type=int, default=W2.DEFAULT_CHAT_MAX_RETRIES, help="Max HTTP retries [0, 4].")
    parser.add_argument("--retry-ambiguous", action="store_true", default=False, help="Retry ambiguous_billed tombstones.")
    parser.add_argument("--verify-chat-offline", action="store_true", default=False, help="Offline $0 verification of saved results_chat/.")
    parser.add_argument("--run-live-lean", action="store_true", default=False, help="Run Lean 4.36.0 + leanchecker --fresh offline verification.")
    parser.add_argument("--leanchecker-timeout-sec", type=int, default=W2.DEFAULT_LEANCHECKER_TIMEOUT_SEC, help="Timeout for leanchecker --fresh.")
    return parser


def _parse_nonneg_usd_fraction(raw: str | int | Fraction, name: str) -> Fraction:
    if isinstance(raw, Fraction):
        val = raw
    elif type(raw) is int:
        val = Fraction(raw, 1)
    elif isinstance(raw, str):
        cleaned = raw.strip()
        W2.require(
            bool(cleaned) and len(cleaned) <= 32 and bool(re.fullmatch(r"[0-9]+(?:\.[0-9]{1,8})?", cleaned)),
            f"ERR_USD_FORMAT_{name}",
            f"USD value for {name} must be non-negative decimal (<=8 dp)",
            W2.SchemaValidationError,
        )
        val = Fraction(cleaned)
    else:
        raise W2.SchemaValidationError(f"ERR_USD_TYPE_{name}", f"unsupported USD type {type(raw).__name__}")
    W2.require(val >= 0, f"ERR_USD_NEG_{name}", f"{name} must be non-negative", W2.BudgetCapExceededError)
    return val


def _resolve_budget_args(args: argparse.Namespace) -> tuple[Fraction, Fraction, Fraction]:
    if args.max_rows is not None:
        mr = W2.require_exact_int(args.max_rows, "max_rows")
        W2.require(
            1 <= mr <= 100_000,
            "ERR_MAX_ROWS_RANGE",
            f"--max-rows {mr} outside [1, 100000]",
            W2.SchemaValidationError,
        )
    if args.max_usd is not None and args.max_budget_usd is not None:
        u1 = W2.parse_usd_fraction(args.max_usd, "max_usd")
        u2 = W2.parse_usd_fraction(args.max_budget_usd, "max_budget_usd")
        W2.require(
            u1 == u2,
            "ERR_CONFLICTING_BUDGET_FLAGS",
            f"--max-usd ({args.max_usd}) conflicts with --max-budget-usd ({args.max_budget_usd})",
            W2.BudgetCapExceededError,
        )
        raw_max = u1
    elif args.max_usd is not None:
        raw_max = W2.parse_usd_fraction(args.max_usd, "max_usd")
    elif args.max_budget_usd is not None:
        raw_max = W2.parse_usd_fraction(args.max_budget_usd, "max_budget_usd")
    elif args.phase2b_canary:
        raw_max = PHASE2B_CANARY_HARD_BUDGET_CAP_USD
    else:
        raw_max = PHASE2B_HARD_BUDGET_CEILING_USD

    track_a = (
        _parse_nonneg_usd_fraction(args.track_a_cap_usd, "track_a_cap_usd")
        if args.track_a_cap_usd is not None
        else Fraction(0, 1)
    )
    track_b = (
        W2.parse_usd_fraction(args.track_b_cap_usd, "track_b_cap_usd")
        if args.track_b_cap_usd is not None
        else raw_max
    )
    validate_phase2b_budget_caps(
        max_budget_usd=raw_max,
        track_a_cap_usd=track_a,
        track_b_cap_usd=track_b,
        canary_mode=bool(args.phase2b_canary),
    )
    return raw_max, track_a, track_b


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    active_api_key: str | None = None
    try:
        if args.confirm_live_spend and not args.live:
            raise W2.SecurityGuardError("ERR_LIVE_FLAG_REQUIRED", "--confirm-live-spend requires --live")
        if args.live and not args.confirm_live_spend:
            raise W2.SecurityGuardError("ERR_CONFIRM_LIVE_SPEND_REQUIRED", "pass BOTH --live and --confirm-live-spend")
        if args.live and args.dry_run:
            raise W2.SecurityGuardError("ERR_MUTUALLY_EXCLUSIVE_MODES", "cannot pass both --live and --dry-run")
        if args.verify_chat_offline:
            W2.require(args.mode == "chat", "ERR_VERIFY_CHAT_OFFLINE_MODE", "--verify-chat-offline requires --mode chat", W2.SecurityGuardError)
            W2.require(
                not args.live and not args.confirm_live_spend and not args.dry_run,
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "--verify-chat-offline cannot combine with --live/--dry-run",
                W2.SecurityGuardError,
            )
        if args.canary_rows_per_model is not None:
            W2.require(args.phase2b_canary, "ERR_CANARY_ROWS_REQUIRES_FLAG", "--canary-rows-per-model requires --phase2b-canary", W2.SecurityGuardError)
        canary_rpm: int | None = None
        if args.phase2b_canary:
            W2.require(args.mode == "chat", "ERR_PHASE2_CANARY_CHAT_ONLY", "--phase2b-canary requires --mode chat", W2.SecurityGuardError)
            W2.require(args.max_rows is None, "ERR_MUTUALLY_EXCLUSIVE_MODES", "cannot combine --phase2b-canary and --max-rows", W2.SecurityGuardError)
            canary_rpm = (
                W2.PHASE2_CANARY_MAX_ROWS_PER_MODEL
                if args.canary_rows_per_model is None
                else W2.require_exact_int(args.canary_rows_per_model, "canary_rows_per_model")
            )
            W2.require(
                1 <= canary_rpm <= W2.PHASE2_CANARY_MAX_ROWS_PER_MODEL,
                "ERR_CANARY_ROWS_LIMIT",
                f"--canary-rows-per-model {canary_rpm} outside [1, {W2.PHASE2_CANARY_MAX_ROWS_PER_MODEL}]",
                W2.SchemaValidationError,
            )

        max_budget, track_a_cap, track_b_cap = _resolve_budget_args(args)
        specs = select_phase2b_specs(only_shard=args.only_shard, exclude_models=args.exclude_models)
        excluded = validate_phase2b_model_lock(specs, args.exclude_models)
        require_prior_disk = not bool(args.allow_missing_prior_disk)

        if args.verify_chat_offline:
            res = run_phase2b_chat_live_or_offline(
                client=None,
                specs=specs,
                output_dir=args.output_dir,
                phase1_dir=args.phase1_dir,
                phase2a1_dir=args.phase2a1_dir,
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                concurrency=args.concurrency,
                max_rows=args.max_rows,
                max_retries=args.chat_max_retries,
                retry_ambiguous=args.retry_ambiguous,
                run_live_lean=args.run_live_lean,
                run_leanchecker=args.run_live_lean,
                leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                offline_verify_only=True,
                canary_rows_per_model=canary_rpm,
                exclude_models=excluded,
                wave_mode=args.wave_mode,
                require_prior_disk=require_prior_disk,
            )
            sys.stdout.write(W2.canonical_json_bytes(res).decode("utf-8"))
            return 0 if res.get("overall_pass") is True else 1

        if args.live:
            W2.require(args.mode == "chat", "ERR_PHASE2B_CHAT_ONLY_LIVE", "Phase-2b live execution supports --mode chat only", W2.SecurityGuardError)
            st_path = args.output_dir / "state.json"
            if not args.phase2b_canary:
                W2.require(
                    st_path.exists(),
                    "ERR_PHASE2B_CANARY_REQUIRED",
                    "Phase-2b live dispatch blocked before key read: state.json missing; run --phase2b-canary first",
                    W2.SecurityGuardError,
                )
                st_obj = W2.load_json_strict(st_path)
                validate_phase2b_canary_receipt(st_obj, output_dir=args.output_dir)
                _require_no_verification_failed_shards(
                    st_obj,
                    output_dir=args.output_dir,
                    allow_partial_shards=True,
                    shard_slice_limits=_compute_slice_limits(specs, max_rows=args.max_rows),
                )
            elif st_path.exists():
                # P1-3R / P1-1R4: Block --phase2b-canary pre-key-read on any full-shard verification_failed
                # or anti-shrink attempt on a partial-failed shard (still permitting same-size retry or fresh shard).
                st_obj = W2.load_json_strict(st_path)
                _require_no_verification_failed_shards(
                    st_obj,
                    output_dir=args.output_dir,
                    allow_partial_shards=True,
                    shard_slice_limits=_compute_slice_limits(specs, canary_rows_per_model=canary_rpm),
                )
            if require_prior_disk:
                _require_phase2a1_verified_outputs_dir(args.phase2a1_dir)
            active_api_key = W2.load_meta_api_key(args.key_path, require_llm_prefix=args.require_llm_prefix)
            client = W2.MetaBatchHTTPClient(active_api_key, timeout_sec=args.chat_timeout_sec)
            res = run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs,
                output_dir=args.output_dir,
                phase1_dir=args.phase1_dir,
                phase2a1_dir=args.phase2a1_dir,
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                concurrency=args.concurrency,
                max_rows=args.max_rows,
                max_retries=args.chat_max_retries,
                retry_ambiguous=args.retry_ambiguous,
                run_live_lean=args.run_live_lean,
                run_leanchecker=args.run_live_lean,
                leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                offline_verify_only=False,
                canary_rows_per_model=canary_rpm,
                exclude_models=excluded,
                wave_mode=args.wave_mode,
                require_prior_disk=require_prior_disk,
            )
            sys.stdout.write(W2.canonical_json_bytes(res).decode("utf-8"))
            return 0 if res.get("overall_pass") is True else 1

        report = run_phase2b_dry_run(
            specs=specs,
            output_dir=args.output_dir,
            phase1_dir=args.phase1_dir,
            phase2a1_dir=args.phase2a1_dir,
            key_path=args.key_path,
            skip_key_stat=args.skip_key_stat,
            max_budget_usd=max_budget,
            track_a_cap_usd=track_a_cap,
            track_b_cap_usd=track_b_cap,
            mode=args.mode,
            concurrency=args.concurrency,
            max_rows=args.max_rows,
            canary_rows_per_model=canary_rpm,
            exclude_models=excluded,
            wave_mode=args.wave_mode,
            require_prior_disk=require_prior_disk,
        )
        sys.stdout.write(W2.canonical_json_bytes(report).decode("utf-8"))
        return 0
    except W2.Wave2Error as exc:
        err_obj = {
            "overall_pass": False,
            "error_code": exc.code,
            "error_message": W2.redact_secrets(str(exc), active_api_key),
        }
        sys.stdout.write(W2.canonical_json_bytes(err_obj).decode("utf-8"))
        return 1
    except Exception as exc:
        err_obj = {
            "overall_pass": False,
            "error_code": "ERR_UNEXPECTED",
            "error_message": W2.redact_secrets(f"{type(exc).__name__}: {exc}", active_api_key),
        }
        sys.stdout.write(W2.canonical_json_bytes(err_obj).decode("utf-8"))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
