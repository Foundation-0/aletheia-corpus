#!/usr/bin/env python3
"""EXP-META-TAIL-FINAL-SWEEP-DEC08 (Option A) — Expiring Meta $3.103313 Tail Runner.

Strictly enforces PREREG_META_TAIL_SWEEP_DEC08.json (sha256:9e87eeb3eb88):
  - H4 strict ZERO Claude (0 banned terms/CLIs/models).
  - Model lock: 100% `muse-ember-1.0` (`low` reasoning_effort, `max_completion_tokens=6144`).
    `muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.1`, and `*-contributor` are hard-blocked.
  - Exact rational `Fraction` credit accounting:
      pre-sweep balance = 31033131/10000000 ($3.103313) expiring 2026-12-09 15:00 PST.
      canary hard cap   = 1/20 ($0.05) across 8 rows (4 per shard).
      overall hard cap  = 29/10 ($2.90) enforced pre-dispatch with worst-case in-flight reserve.
  - Strict HOLD_PRIVATE_TOS privacy:
      all outputs under staged_tail_final/ with 0700 dirs, 0600 files, 0 symlinks, 0 __pycache__.
      in-memory utf-8-sig key load from $HOME/Documents/aletheia/setup/chabi/meta.txt (0 prints).
  - Zero-overlap enforcement across ALL 4 prior waves:
      staged/, staged_phase2/, staged_phase2b/, staged_phase2b_w2/ (inputs + verified_outputs).
  - Sequential local Lean 4.36.0 verification (`lake build` + `#print axioms` + `whnf` +
      `leanchecker --fresh RC=0`) with `start_new_session=True` + `os.killpg` on TimeoutExpired
      (#7224 orphan fix, ORPHAN_LEAN=0) and literal `[]` axiom breakdown.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import hashlib
import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import run_meta_wave2 as W2
import run_meta_wave2_p2b as P2B

# ---------------------------------------------------------------------------
# Preregistered Option A Constants (PREREG_META_TAIL_SWEEP_DEC08.json)
# ---------------------------------------------------------------------------

STUDY_ID = "EXP-META-TAIL-FINAL-SWEEP-DEC08"
PREREG_REL_PATH = "scratch/sgq4_v2c/PREREG_META_TAIL_SWEEP_DEC08.json"
PREREG_EXPECTED_PREFIX = "9e87eeb3eb88"

ALLOWED_MODEL = "muse-ember-1.0"
BLOCKED_MODELS: frozenset[str] = frozenset(
    {
        "muse-wonder-1.0",
        "muse-spark-1.3",
        "muse-spark-1.2",
        "muse-spark-1.1",
        "muse-ember-1.1",
        "muse-spark-1.2-contributor",
        "muse-spark-1.3-contributor",
    }
)
REASONING_EFFORT = "low"
MAX_COMPLETION_TOKENS = 6144
SHARD_ROW_COUNT = 720
CANARY_ROWS_PER_SHARD = 4  # 2 shards * 4 = 8 total canary rows

PRE_SWEEP_CREDIT_USD_Q = Fraction(31033131, 10_000_000)  # $3.1033131
HARD_BUDGET_CAP_USD_Q = Fraction(29, 10)                 # $2.90
CANARY_CAP_USD_Q = Fraction(1, 20)                       # $0.05
MAX_USD_PER_ROW_Q = Fraction(22, 10_000)                 # $0.0022/row kill gate
MIN_LC_PASS_RATE_Q = Fraction(1, 4)                      # 25% kill gate

DEFAULT_STAGE_DIR = SCRIPT_DIR / "staged_tail_final"
PRIOR_WAVE_DIRS: tuple[Path, ...] = (
    SCRIPT_DIR / "staged",
    SCRIPT_DIR / "staged_phase2",
    SCRIPT_DIR / "staged_phase2b",
    SCRIPT_DIR / "staged_phase2b_w2",
)

TAIL_SYSTEM_PROMPT = (
    "You are a Lean 4.36.0 formal verification teacher synthesizing standalone Pure-Init "
    "theorems for clean-room `leanchecker --fresh` (zero custom axioms; prefer literal `[]` axioms). "
    "Output ONLY valid JSON matching the schema with `kind=\"lean4_pure_init\"`. "
    "HARD KERNEL RULES for `lean4_code`: ZERO `import` (Pure Init ONLY — NO Mathlib/Std/Batteries/"
    "`ring`/`linarith`/`norm_num`/`Finset`/`Real`), ZERO `sorry`/`admit`/`axiom`/`native_decide`/"
    "`bv_decide`/`#eval`/`#reduce`/`unsafe`/`implemented_by`/`extern`/`run_cmd`/`elab`/`macro`/"
    "`syntax`/`set_option`/`partial`/`opaque`, and NO vacuous `: True` or `a = a` / `a + 0 = a`. "
    "Use ONLY Lean 4.36.0 Init types (`Nat`, `Int`, `Bool`, `List`, `Array`, `BitVec`, `Fin`, "
    "custom `inductive`/`structure`) and core tactics (`omega`, `simp`, `decide`, `rfl`, "
    "`induction`, `cases`, `rw`, `exact`, `constructor`). Every `target_theorems` entry must be a "
    "complete `theorem` in `lean4_code`. Keep `lean4_code` concise (15-55 lines) and "
    "`reasoning_trace` <= 60 words so JSON never truncates."
)

# 9 distinct crisp sub-topics per Option A domain (rotated with 13 coprime angles -> 117 base combos * params)
DOMAIN_SUBTOPICS: dict[str, tuple[tuple[str, str], ...]] = {
    "tail_asym_clip_drgrpo_arith": (
        (
            "asym_clip_enclosure",
            "asymmetric interval clipping `def asymClip (r lo hi : Int) : Int := max lo (min r hi)` monotonicity, idempotence, and two-sided enclosure for `lo <= hi`",
        ),
        (
            "cleared_denom_ratio_clip",
            "cleared-denominator asymmetric policy ratio bounds (`d * lo <= n <= d * hi`, `d > 0`) with distinct lower/upper margins `eps_lo != eps_hi`",
        ),
        (
            "drgrpo_sign_surrogate",
            "Dr.GRPO sign-preserving clipped surrogate `min (r * A) (asymClip r lo hi * A)` exact dominance and sign case split for `A >= 0` vs `A < 0`",
        ),
        (
            "group_center_zero_sum",
            "unbiased integer-scaled group-mean centering over `List Int` (`sum (len * x_i - S) = 0`) and translation invariance",
        ),
        (
            "affine_scale_headroom",
            "asymmetric clipping headroom preservation under positive integer rescaling `s > 0` (`asymClip (s*r) (s*lo) (s*hi) = s * asymClip r lo hi`)",
        ),
        (
            "clip_lipschitz_tv",
            "piecewise-linear asymmetric clip 1-Lipschitz bound (`|asymClip a lo hi - asymClip b lo hi| <= |a - b|`) and clamped gap contraction",
        ),
        (
            "trust_region_cert_repair",
            "decidable `Bool` trust-region asymmetric-clip certificate (`checker = true -> Prop`) plus counterexample repair when `lo > hi` or `d <= 0`",
        ),
        (
            "hinge_penalty_monotone",
            "discrete clipped hinge/KL penalty `max 0 (r - hi) + max 0 (lo - r)` non-negativity, zero characterization inside `[lo, hi]`, and list-sum monotonicity",
        ),
        (
            "nested_anchor_clip_comp",
            "nested asymmetric anchor intervals `[lo_a, hi_a] subset [lo_b, hi_b]` composition law (`asymClip (asymClip r lo_b hi_b) lo_a hi_a = asymClip r lo_a hi_a`)",
        ),
    ),
    "tail_sterbenz_bf16_barycenter": (
        (
            "sterbenz_int_diff_bound",
            "integer-scaled Sterbenz lemma (`y <= 2 * x /\\ x <= 2 * y -> Int.natAbs (x - y) <= min x y`) and exact non-cancelling difference bounds",
        ),
        (
            "bf16_bitvec_pack_roundtrip",
            "BF16 16-bit `(sign : Bool, exp : BitVec 8, mant : BitVec 7)` or `(Fin 256, Fin 128)` bit-field pack/unpack exact bijective roundtrip (`unpack (pack x) = x`)",
        ),
        (
            "bf16_nonneg_lex_order",
            "order-preserving monotonic integer/BitVec encoding of nonnegative BF16 exponent-mantissa pairs (`exp1 * 128 + m1 <= exp2 * 128 + m2 <-> lex`)",
        ),
        (
            "barycenter_bracket_list",
            "exact integer-scaled weighted barycenter over `List (Nat × Int)` (`W * lo <= sum (w_i * x_i) <= W * hi` for `W = sum w_i` and `lo <= x_i <= hi`)",
        ),
        (
            "barycenter_affine_equiv",
            "integer weighted barycenter translation and scaling equivariance (`sum w_i (s*x_i + c) = s * sum (w_i * x_i) + c * sum w_i`) over `List`",
        ),
        (
            "midpoint_rounding_bound",
            "integer midpoint / round-to-nearest-even error bound (`|2 * q - x| <= 1`), parity tie-break determinism, and rounding monotonicity",
        ),
        (
            "dyadic_shift_align_exact",
            "dyadic exponent alignment (`a * 2^e1 + b * 2^e2` shifted to `min e1 e2`) exact value conservation and `Nat`/`BitVec` shift laws",
        ),
        (
            "barycenter_variance_split",
            "cleared-denominator discrete barycenter parallel-axis identity (`W * sum w_i (x_i - c)^2` decomposition / squared deviation non-negativity over `Int`)",
        ),
        (
            "sterbenz_bary_cert_sound",
            "decidable `Bool` Sterbenz-window or nonnegative-barycenter certificate (`checker = true -> Prop`) plus counterexample witness outside `[y/2, 2y]`",
        ),
    ),
}

PROOF_ANGLES: tuple[tuple[str, str], ...] = (
    ("exact_conservation_sum", "prove an exact structural-induction sum or weight conservation identity"),
    ("cleared_denom_ineq", "prove a cleared-denominator Int/Nat inequality without floating-point division"),
    ("bijective_roundtrip", "define explicit encode/decode or pack/unpack maps and prove exact roundtrip invertibility"),
    ("sharp_monotonicity_bound", "prove monotone order preservation and an explicit sharp upper/lower bound"),
    ("idempotent_projection_clamp", "prove clamping/projection idempotence, fixed-point set, or nested composition"),
    ("constructive_witness_repair", "exhibit a concrete counterexample refuting an unguarded claim and prove the repaired theorem"),
    ("affine_homomorphism_law", "prove translation/scaling equivariance or algebraic homomorphism composition"),
    ("decidable_cert_soundness", "define a computable Bool checker and prove soundness (checker x = true -> Prop)"),
    ("inductive_trace_invariant", "define a deterministic transition step over Int/Nat/List and prove invariant preservation"),
    ("primal_dual_tight_bound", "prove a two-sided tight inequality paired with a concrete equality-achieving witness"),
    ("bitfield_parity_cancel", "prove a BitVec/Nat bit-mask, shift, parity, or modular cancellation theorem"),
    ("lipschitz_contraction_gap", "prove a 1-Lipschitz or nonnegative quadratic/absolute-difference gap bound"),
    ("lex_order_equivalence", "prove an exact `Iff` order equivalence between encoded fields and lexicographic comparison"),
)


@dataclass(frozen=True)
class TailShardSpec:
    shard_name: str
    domain_slug: str
    short_slug: str
    domain_desc: str
    seed_offset: int
    count: int = SHARD_ROW_COUNT


TAIL_SHARD_SPECS: tuple[TailShardSpec, ...] = (
    TailShardSpec(
        shard_name="track_b_tail_ember_asym_clip_drgrpo_arith",
        domain_slug="tail_asym_clip_drgrpo_arith",
        short_slug="asymclip",
        domain_desc=(
            "Exact cleared-denominator Int/Nat asymmetric clipping, Dr.GRPO sign-preserving "
            "advantage bounds, piecewise-linear Lipschitz monotonicity, and group-centering invariants"
        ),
        seed_offset=90_000,
        count=SHARD_ROW_COUNT,
    ),
    TailShardSpec(
        shard_name="track_b_tail_ember_sterbenz_bf16_barycenter",
        domain_slug="tail_sterbenz_bf16_barycenter",
        short_slug="sterbary",
        domain_desc=(
            "Exact Int/Nat/BitVec Sterbenz cancellation-free difference bounds, BF16 bit-field "
            "pack/unpack roundtrips, rounding monotonicity, and integer-scaled barycenter enclosures"
        ),
        seed_offset=91_000,
        count=SHARD_ROW_COUNT,
    ),
)

SHARD_BY_NAME: dict[str, TailShardSpec] = {s.shard_name: s for s in TAIL_SHARD_SPECS}


# ---------------------------------------------------------------------------
# Helpers: Fraction formatting, killpg-safe subprocess, strict 0700/0600 I/O
# ---------------------------------------------------------------------------


def frac_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def frac_usd(val: Fraction, places: int = 6) -> str:
    return W2.fraction_to_usd_str(val, places)


def run_cmd_killpg(
    args: Sequence[str],
    *,
    cwd: Path | str | None = None,
    env: Mapping[str, str] | None = None,
    capture_output: bool = True,
    text: bool = True,
    timeout: float | None = None,
    **_extra: Any,
) -> subprocess.CompletedProcess[str]:
    """Process-group-isolated subprocess runner (#7224 fix: os.killpg on TimeoutExpired)."""
    stdout_pipe = subprocess.PIPE if capture_output else None
    stderr_pipe = subprocess.PIPE if capture_output else None
    proc = subprocess.Popen(
        list(args),
        cwd=str(cwd) if cwd is not None else None,
        env=dict(env) if env is not None else None,
        stdout=stdout_pipe,
        stderr=stderr_pipe,
        text=text,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            proc.communicate(timeout=5)
        except Exception:
            try:
                proc.kill()
            except Exception:
                pass
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
        raise
    except BaseException:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            proc.wait(timeout=5)
        except Exception:
            pass
        raise
    return subprocess.CompletedProcess(
        args=list(args),
        returncode=int(proc.returncode if proc.returncode is not None else -1),
        stdout=out if out is not None else "",
        stderr=err if err is not None else "",
    )


@contextlib.contextmanager
def patch_w2_subprocess_killpg() -> Iterator[None]:
    """Patch W2.subprocess.run -> run_cmd_killpg for orphan-proof Lean/lake execution."""
    orig_run = W2.subprocess.run
    W2.subprocess.run = run_cmd_killpg  # type: ignore[assignment]
    try:
        yield
    finally:
        W2.subprocess.run = orig_run  # type: ignore[assignment]


def count_orphan_lean_procs() -> list[str]:
    """Return any live `lean`/`lake`/`leanchecker` process command lines owned by current UID."""
    uid = os.getuid()
    found: list[str] = []
    proc_root = Path("/proc")
    if not proc_root.is_dir():
        return found
    for ent in proc_root.iterdir():
        if not ent.name.isdigit():
            continue
        try:
            st = ent.stat()
            if st.st_uid != uid:
                continue
            raw_cmd = (ent / "cmdline").read_bytes()
            if not raw_cmd:
                continue
            parts = [p.decode("utf-8", errors="replace") for p in raw_cmd.split(b"\x00") if p]
            if not parts:
                continue
            exe_base = Path(parts[0]).name
            if exe_base in {"lean", "lake", "leanchecker"}:
                found.append(f"pid={ent.name}:{exe_base}")
        except OSError:
            continue
    return found


def ensure_stage_tree_0700(stage_dir: Path) -> None:
    P2B.ensure_private_dir_0700(stage_dir)
    for sub in ("inputs", "results_chat", "verified_outputs"):
        P2B.ensure_private_dir_0700(stage_dir / sub)


def verify_stage_permissions_strict(stage_dir: Path) -> dict[str, Any]:
    P2B.repair_private_tree_0600_nofollow(stage_dir)
    return P2B.enforce_and_verify_private_0600(stage_dir)


# ---------------------------------------------------------------------------
# Prompt Generation & Zero-Overlap Prior Index (All 4 Prior Waves)
# ---------------------------------------------------------------------------


def validate_model_strict(model: str) -> None:
    W2.require(
        model == ALLOWED_MODEL and model not in BLOCKED_MODELS and "contributor" not in model.lower(),
        "ERR_TAIL_MODEL_LOCK",
        f"Option A locked strictly to {ALLOWED_MODEL!r}; got {model!r}",
        W2.SecurityGuardError,
    )


def generate_tail_shard_requests(spec: TailShardSpec) -> list[dict[str, Any]]:
    validate_model_strict(ALLOWED_MODEL)
    subtopics = DOMAIN_SUBTOPICS[spec.domain_slug]
    n_sub = len(subtopics)
    n_ang = len(PROOF_ANGLES)
    rows: list[dict[str, Any]] = []
    for local_idx in range(spec.count):
        g_idx = spec.seed_offset + local_idx
        sub_slug, sub_desc = subtopics[local_idx % n_sub]
        ang_slug, ang_desc = PROOF_ANGLES[(local_idx * 5 + (local_idx // n_sub)) % n_ang]
        param_k = 2 + (g_idx % 17)
        param_m = 3 + ((g_idx // 17) % 19)
        param_p = 1 + ((local_idx // (n_sub * n_ang)) % 11)
        rec_id = f"{spec.shard_name}:{g_idx:05d}"
        thm_prefix = f"w2tail_{spec.short_slug}_{g_idx:05d}"
        user_msg = (
            f"Synthesize Option-A Tail Pure-Init Lean 4.36.0 record `{rec_id}`.\n"
            f"- Kind: `lean4_pure_init`, difficulty: `foundation`, domain: `{spec.domain_slug}`\n"
            f"- Topic: `{sub_slug}` ({sub_desc})\n"
            f"- Angle: `{ang_slug}` ({ang_desc}); seed #{g_idx:05d}, slot #{local_idx:03d}, "
            f"parameters (k={param_k}, m={param_m}, p={param_p})\n"
            f"- Name primary theorem `{thm_prefix}_main` (optional helpers `{thm_prefix}_aux*`).\n"
            f"- Prove a non-trivial, non-vacuous, zero-import Lean 4.36.0 theorem (prefer literal `[]` "
            f"axioms; never `a = a` or `a + 0 = a`) passing `lean` and `leanchecker --fresh`."
        )
        rows.append(
            {
                "custom_id": rec_id,
                "method": "POST",
                "url": "/v1/chat/completions",
                "body": {
                    "model": ALLOWED_MODEL,
                    "reasoning_effort": REASONING_EFFORT,
                    "max_completion_tokens": MAX_COMPLETION_TOKENS,
                    "response_format": W2.TRACK_B_RESPONSE_SCHEMA,
                    "messages": [
                        {"role": "system", "content": TAIL_SYSTEM_PROMPT},
                        {"role": "user", "content": user_msg},
                    ],
                },
            }
        )
    return rows


def load_all_prior_wave_indices(prior_dirs: Sequence[Path]) -> dict[str, Any]:
    """Load all prior custom_ids, prompt hashes, verified dedup hashes, and record IDs."""
    prior_cids: set[str] = set()
    prior_prompt_hashes: set[str] = set()
    prior_verified_hashes: set[str] = set()
    prior_verified_rids: set[str] = set()
    prior_theorems: set[str] = set()
    counts_by_dir: dict[str, dict[str, int]] = {}

    for pdir in prior_dirs:
        in_dir = pdir / "inputs"
        vo_dir = pdir / "verified_outputs"
        in_count = 0
        vo_count = 0
        if in_dir.is_dir():
            for fp in sorted(in_dir.glob("*.jsonl")):
                for raw_ln in fp.read_text(encoding="utf-8").splitlines():
                    s = raw_ln.strip()
                    if not s:
                        continue
                    obj = json.loads(s)
                    cid = str(obj.get("custom_id", "")).strip()
                    if cid:
                        prior_cids.add(cid)
                    body = obj.get("body") or {}
                    msgs = body.get("messages") or []
                    msg_norm = json.dumps(msgs, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                    prior_prompt_hashes.add(hashlib.sha256(msg_norm.encode("utf-8")).hexdigest())
                    in_count += 1
        if vo_dir.is_dir():
            for fp in sorted(vo_dir.glob("*_verified.jsonl")):
                for raw_ln in fp.read_text(encoding="utf-8").splitlines():
                    s = raw_ln.strip()
                    if not s:
                        continue
                    obj = json.loads(s)
                    rid = str(obj.get("record_id", "")).strip()
                    if rid:
                        prior_verified_rids.add(rid)
                    dh = W2._record_dedup_hash("track_b", obj)
                    if dh:
                        prior_verified_hashes.add(dh)
                    va = obj.get("victory_audit") or {}
                    for thm in va.get("theorems") or []:
                        if isinstance(thm, str) and thm:
                            prior_theorems.add(thm)
                    vo_count += 1
        counts_by_dir[pdir.name] = {"input_rows": in_count, "verified_rows": vo_count}

    return {
        "prior_cids": prior_cids,
        "prior_prompt_hashes": prior_prompt_hashes,
        "prior_verified_hashes": prior_verified_hashes,
        "prior_verified_rids": prior_verified_rids,
        "prior_theorems": prior_theorems,
        "counts_by_dir": counts_by_dir,
    }


def stage_tail_inputs(
    stage_dir: Path,
    prior_index: Mapping[str, Any],
) -> dict[str, Any]:
    """Deterministically stage both 720-row Option A input JSONLs with 0-overlap checks & 0600 perms."""
    ensure_stage_tree_0700(stage_dir)
    seen_cids: set[str] = set()
    seen_prompts: set[str] = set()
    prior_cids: set[str] = prior_index["prior_cids"]
    prior_prompts: set[str] = prior_index["prior_prompt_hashes"]

    shard_meta: list[dict[str, Any]] = []
    sha_lines: list[str] = []
    worst_case_total = Fraction(0)

    for spec in TAIL_SHARD_SPECS:
        rows = generate_tail_shard_requests(spec)
        W2.require(len(rows) == spec.count, "ERR_TAIL_ROW_COUNT", f"expected {spec.count} rows")
        buf_lines: list[bytes] = []
        shard_wc = Fraction(0)
        for req in rows:
            cid = req["custom_id"]
            W2.require(cid not in prior_cids, "ERR_PRIOR_CID_COLLISION", f"collision on {cid}")
            W2.require(cid not in seen_cids, "ERR_INTRA_CID_COLLISION", f"dup {cid}")
            seen_cids.add(cid)

            msg_norm = json.dumps(
                req["body"]["messages"], sort_keys=True, separators=(",", ":"), ensure_ascii=False
            )
            ph = hashlib.sha256(msg_norm.encode("utf-8")).hexdigest()
            W2.require(ph not in prior_prompts, "ERR_PRIOR_PROMPT_COLLISION", f"prompt collision {cid}")
            W2.require(ph not in seen_prompts, "ERR_INTRA_PROMPT_COLLISION", f"intra prompt dup {cid}")
            seen_prompts.add(ph)

            h4_err = W2._contains_h4_or_secret(msg_norm)
            W2.require(h4_err is None, "ERR_H4_CONTAMINATION", f"{h4_err} in {cid}", W2.SecurityGuardError)
            row_bytes = W2.canonical_json_bytes(req)
            buf_lines.append(row_bytes)

            # Conservative worst-case estimate via W2 estimator
            row_wc, _in_tok_est, _mc = W2.estimate_request_worst_case_usd(req)
            shard_wc += row_wc

        payload = b"".join(buf_lines)
        in_path = stage_dir / "inputs" / f"{spec.shard_name}.jsonl"
        P2B.write_private_0600_atomic(in_path, payload)
        in_sha = W2.sha256_bytes(payload)
        sha_lines.append(f"{in_sha}  inputs/{spec.shard_name}.jsonl")
        worst_case_total += shard_wc
        shard_meta.append(
            {
                "shard_name": spec.shard_name,
                "domain_slug": spec.domain_slug,
                "model": ALLOWED_MODEL,
                "reasoning_effort": REASONING_EFFORT,
                "max_completion_tokens": MAX_COMPLETION_TOKENS,
                "rows": len(rows),
                "input_sha256": in_sha,
                "input_bytes": len(payload),
                "worst_case_usd_q": frac_q(shard_wc),
                "worst_case_usd": frac_usd(shard_wc, 6),
            }
        )

    manifest = {
        "schema": "meta_tail_final_sweep_manifest.v1",
        "study_id": STUDY_ID,
        "model_lock": ALLOWED_MODEL,
        "blocked_models": sorted(BLOCKED_MODELS),
        "reasoning_effort": REASONING_EFFORT,
        "max_completion_tokens": MAX_COMPLETION_TOKENS,
        "pre_sweep_credit_usd_q": frac_q(PRE_SWEEP_CREDIT_USD_Q),
        "hard_budget_cap_usd_q": frac_q(HARD_BUDGET_CAP_USD_Q),
        "canary_cap_usd_q": frac_q(CANARY_CAP_USD_Q),
        "total_rows": sum(m["rows"] for m in shard_meta),
        "worst_case_total_usd_q": frac_q(worst_case_total),
        "worst_case_total_usd": frac_usd(worst_case_total, 6),
        "prior_overlap_cids": 0,
        "prior_overlap_prompts": 0,
        "prior_wave_counts": prior_index["counts_by_dir"],
        "shards": shard_meta,
    }
    manifest_bytes = json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False).encode("utf-8") + b"\n"
    P2B.write_private_0600_atomic(stage_dir / "tail_manifest.json", manifest_bytes)
    sha_lines.append(f"{W2.sha256_bytes(manifest_bytes)}  tail_manifest.json")
    sha_bytes = ("\n".join(sorted(sha_lines)) + "\n").encode("utf-8")
    P2B.write_private_0600_atomic(stage_dir / "SHA256SUMS", sha_bytes)
    perm_report = verify_stage_permissions_strict(stage_dir)
    return {"manifest": manifest, "permissions": perm_report}


# ---------------------------------------------------------------------------
# Crash-Safe Live Dispatch with Strict Pre-Dispatch Budget Cap & Telemetry
# ---------------------------------------------------------------------------


def _load_or_init_tail_state(stage_dir: Path) -> dict[str, Any]:
    state_path = stage_dir / "state.json"
    if state_path.exists():
        raw = state_path.read_text(encoding="utf-8")
        return json.loads(raw)
    return {
        "schema": "meta_tail_final_sweep_state.v1",
        "study_id": STUDY_ID,
        "model_lock": ALLOWED_MODEL,
        "pre_sweep_credit_usd_q": frac_q(PRE_SWEEP_CREDIT_USD_Q),
        "hard_budget_cap_usd_q": frac_q(HARD_BUDGET_CAP_USD_Q),
        "canary_cap_usd_q": frac_q(CANARY_CAP_USD_Q),
        "canary_gate": None,
        "http_status_counts": {},
        "http_retries_total": 0,
        "ambiguous_rows": {},
        "shards": {},
    }


def _load_shard_ledger(stage_dir: Path, shard_name: str) -> dict[str, Any]:
    lp = stage_dir / "results_chat" / f"{shard_name}.ledger.json"
    if lp.exists():
        return json.loads(lp.read_text(encoding="utf-8"))
    return {
        "shard_name": shard_name,
        "model": ALLOWED_MODEL,
        "completed_rows": {},
        "ambiguous_rows": {},
        "http_status_counts": {},
        "http_retries_total": 0,
    }


def _reconcile_total_spent_q(stage_dir: Path, state: Mapping[str, Any]) -> tuple[Fraction, int, int, int]:
    """Compute exact total spent Fraction + token totals across all shard ledgers on disk."""
    tot_usd = Fraction(0)
    tot_ptok = 0
    tot_ctok = 0
    tot_rows = 0
    for spec in TAIL_SHARD_SPECS:
        led = _load_shard_ledger(stage_dir, spec.shard_name)
        for rec in led.get("completed_rows", {}).values():
            tot_usd += Fraction(rec["cost_usd_q"])
            tot_ptok += int(rec.get("prompt_tokens", 0))
            tot_ctok += int(rec.get("completion_tokens", 0))
            tot_rows += 1
        for amb in led.get("ambiguous_rows", {}).values():
            tot_usd += Fraction(amb["worst_case_usd_q"])
    return tot_usd, tot_ptok, tot_ctok, tot_rows


def _load_staged_rows(stage_dir: Path, shard_name: str) -> list[dict[str, Any]]:
    in_path = stage_dir / "inputs" / f"{shard_name}.jsonl"
    W2.require(in_path.exists(), "ERR_STAGED_INPUT_MISSING", f"missing {in_path.name}")
    rows: list[dict[str, Any]] = []
    for idx, ln in enumerate(in_path.read_text(encoding="utf-8").splitlines()):
        s = ln.strip()
        if not s:
            continue
        obj = json.loads(s)
        body = obj["body"]
        validate_model_strict(str(body.get("model", "")))
        wc_usd, _in_tok_ub, _mc = W2.estimate_request_worst_case_usd(obj)
        rows.append(
            {
                "shard_name": shard_name,
                "row_index": idx,
                "custom_id": str(obj["custom_id"]),
                "body": body,
                "worst_case_usd": wc_usd,
            }
        )
    return rows


def dispatch_rows_live(
    *,
    client: W2.MetaBatchHTTPClient,
    stage_dir: Path,
    target_slices: Sequence[tuple[str, int]],  # (shard_name, max_row_index_exclusive)
    budget_cap_usd_q: Fraction,
    concurrency: int = 8,
    max_retries: int = 4,
) -> dict[str, Any]:
    """Fail-closed bounded-concurrency live dispatch with exact pre-flight worst-case reservation."""
    ensure_stage_tree_0700(stage_dir)
    W2.require(
        budget_cap_usd_q <= HARD_BUDGET_CAP_USD_Q,
        "ERR_CAP_EXCEEDS_HARD_LIMIT",
        f"cap ${frac_usd(budget_cap_usd_q, 6)} > hard cap ${frac_usd(HARD_BUDGET_CAP_USD_Q, 6)}",
        W2.BudgetCapExceededError,
    )
    W2.require(1 <= concurrency <= 12, "ERR_CONCURRENCY", f"bad concurrency {concurrency}")

    with W2.acquire_output_dir_lock(stage_dir):
        state = _load_or_init_tail_state(stage_dir)
        ledgers: dict[str, dict[str, Any]] = {
            s.shard_name: _load_shard_ledger(stage_dir, s.shard_name) for s in TAIL_SHARD_SPECS
        }
        jsonl_lines: dict[str, dict[int, bytes]] = {}
        for s in TAIL_SHARD_SPECS:
            rp = stage_dir / "results_chat" / f"{s.shard_name}.jsonl"
            line_map: dict[int, bytes] = {}
            if rp.exists():
                for raw_ln in rp.read_bytes().splitlines():
                    if not raw_ln.strip():
                        continue
                    obj = json.loads(raw_ln.decode("utf-8"))
                    cid = str(obj.get("custom_id", ""))
                    # map by custom_id to row_index from ledger
                    for ridx_s, lrec in ledgers[s.shard_name]["completed_rows"].items():
                        if lrec.get("custom_id") == cid:
                            line_map[int(ridx_s)] = raw_ln + b"\n"
                            break
            jsonl_lines[s.shard_name] = line_map

        actual_spent_q, _, _, _ = _reconcile_total_spent_q(stage_dir, state)
        reserved_q = Fraction(0)
        reserved_by_key: dict[str, Fraction] = {}

        pending: list[dict[str, Any]] = []
        for sname, limit_rows in target_slices:
            all_rows = _load_staged_rows(stage_dir, sname)
            chosen = all_rows[:limit_rows]
            led = ledgers[sname]
            for r in chosen:
                ridx_s = str(r["row_index"])
                if ridx_s in led["completed_rows"] and r["row_index"] in jsonl_lines[sname]:
                    continue
                if ridx_s in led["ambiguous_rows"]:
                    continue
                pending.append(r)

        lock = threading.Lock()
        halt_event = threading.Event()
        budget_halted = False
        halted_reason: str | None = None
        failures: list[dict[str, Any]] = []
        dispatched_this_run = 0
        completed_this_run = 0
        http_status_run: Counter[str] = Counter()
        retries_this_run = 0

        def _persist_locked(sname: str) -> None:
            led = ledgers[sname]
            rp = stage_dir / "results_chat" / f"{sname}.jsonl"
            ordered_bytes = b"".join(jsonl_lines[sname][k] for k in sorted(jsonl_lines[sname]))
            P2B.write_private_0600_atomic(rp, ordered_bytes)
            P2B.write_private_0600_atomic(
                stage_dir / "results_chat" / f"{sname}.ledger.json",
                W2.canonical_json_bytes(led),
            )
            # Update aggregate state
            tot_usd_q = Fraction(0)
            tot_pt = 0
            tot_ct = 0
            tot_comp = 0
            agg_http: Counter[str] = Counter()
            agg_retries = 0
            for sp in TAIL_SHARD_SPECS:
                ld = ledgers[sp.shard_name]
                s_usd = sum((Fraction(v["cost_usd_q"]) for v in ld["completed_rows"].values()), Fraction(0))
                s_amb_usd = sum((Fraction(v["worst_case_usd_q"]) for v in ld["ambiguous_rows"].values()), Fraction(0))
                s_pt = sum(int(v.get("prompt_tokens", 0)) for v in ld["completed_rows"].values())
                s_ct = sum(int(v.get("completion_tokens", 0)) for v in ld["completed_rows"].values())
                tot_usd_q += s_usd + s_amb_usd
                tot_pt += s_pt
                tot_ct += s_ct
                tot_comp += len(ld["completed_rows"])
                for hk, hv in (ld.get("http_status_counts") or {}).items():
                    agg_http[str(hk)] += int(hv)
                agg_retries += int(ld.get("http_retries_total", 0))
                prev_ent = state["shards"].get(sp.shard_name) or {}
                state["shards"][sp.shard_name] = {
                    **prev_ent,
                    "shard_name": sp.shard_name,
                    "domain_slug": sp.domain_slug,
                    "model": ALLOWED_MODEL,
                    "completed_count": len(ld["completed_rows"]),
                    "ambiguous_count": len(ld["ambiguous_rows"]),
                    "actual_prompt_tokens": s_pt,
                    "actual_completion_tokens": s_ct,
                    "actual_usage_usd_q": frac_q(s_usd),
                    "actual_usage_usd": frac_usd(s_usd, 6),
                    "ambiguous_spend_usd_q": frac_q(s_amb_usd),
                    "http_status_counts": dict(sorted((ld.get("http_status_counts") or {}).items())),
                    "http_retries_total": int(ld.get("http_retries_total", 0)),
                }
            state["total_completed_rows"] = tot_comp
            state["total_prompt_tokens"] = tot_pt
            state["total_completion_tokens"] = tot_ct
            state["total_tokens"] = tot_pt + tot_ct
            state["actual_spent_usd_q"] = frac_q(tot_usd_q)
            state["actual_spent_usd"] = frac_usd(tot_usd_q, 6)
            rem_q = PRE_SWEEP_CREDIT_USD_Q - tot_usd_q
            state["remaining_credit_usd_q"] = frac_q(rem_q)
            state["remaining_credit_usd"] = frac_usd(rem_q, 6)
            state["http_status_counts"] = dict(sorted(agg_http.items()))
            state["http_retries_total"] = agg_retries
            state_bytes = json.dumps(state, indent=2, sort_keys=True, ensure_ascii=False).encode("utf-8") + b"\n"
            P2B.write_private_0600_atomic(stage_dir / "state.json", state_bytes)

        def _try_reserve(row: dict[str, Any]) -> tuple[bool, str]:
            nonlocal reserved_q
            rk = f"{row['shard_name']}:{row['row_index']}"
            wc: Fraction = row["worst_case_usd"]
            with lock:
                if actual_spent_q + reserved_q + wc > budget_cap_usd_q:
                    return (
                        False,
                        f"projected ${frac_usd(actual_spent_q + reserved_q + wc, 6)} > cap ${frac_usd(budget_cap_usd_q, 6)}",
                    )
                reserved_q += wc
                reserved_by_key[rk] = wc
                return True, ""

        def _run_row(row: dict[str, Any]) -> None:
            nonlocal actual_spent_q, reserved_q, completed_this_run, retries_this_run
            nonlocal budget_halted, halted_reason
            sname = row["shard_name"]
            ridx = int(row["row_index"])
            ridx_s = str(ridx)
            rk = f"{sname}:{ridx}"
            wc: Fraction = row["worst_case_usd"]

            try:
                resp_body, safe_hdrs, retries_used = client.create_chat_completion(
                    row["body"],
                    max_retries=max_retries,
                )
            except W2.ChatAmbiguousBillingError as exc:
                with lock:
                    res = reserved_by_key.pop(rk, wc)
                    reserved_q -= res
                    actual_spent_q += wc
                    led = ledgers[sname]
                    led["ambiguous_rows"][ridx_s] = {
                        "custom_id": row["custom_id"],
                        "reason_code": exc.code,
                        "detail": str(exc)[:300],
                        "worst_case_usd_q": frac_q(wc),
                    }
                    led["http_status_counts"]["ambiguous"] = led["http_status_counts"].get("ambiguous", 0) + 1
                    http_status_run["ambiguous"] += 1
                    failures.append({"shard_name": sname, "row_index": ridx, "reason_code": exc.code})
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = f"{exc.code}: {str(exc)[:200]}"
                    _persist_locked(sname)
                return
            except W2.Wave2Error as exc:
                with lock:
                    res = reserved_by_key.pop(rk, wc)
                    reserved_q -= res
                    led = ledgers[sname]
                    led["http_status_counts"]["error"] = led["http_status_counts"].get("error", 0) + 1
                    http_status_run["error"] += 1
                    failures.append({"shard_name": sname, "row_index": ridx, "reason_code": exc.code, "detail": str(exc)[:200]})
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = f"{exc.code}: {str(exc)[:200]}"
                    _persist_locked(sname)
                return
            except Exception as exc:
                with lock:
                    res = reserved_by_key.pop(rk, wc)
                    reserved_q -= res
                    actual_spent_q += wc
                    led = ledgers[sname]
                    led["ambiguous_rows"][ridx_s] = {
                        "custom_id": row["custom_id"],
                        "reason_code": "ERR_UNEXPECTED_AMBIGUOUS",
                        "detail": f"{type(exc).__name__}: {str(exc)[:200]}",
                        "worst_case_usd_q": frac_q(wc),
                    }
                    http_status_run["unexpected"] += 1
                    failures.append({"shard_name": sname, "row_index": ridx, "reason_code": "ERR_UNEXPECTED_AMBIGUOUS"})
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = f"{type(exc).__name__}"
                    _persist_locked(sname)
                return

            # Reconcile exact usage from HTTP 200 response
            usage = resp_body.get("usage")
            if isinstance(usage, Mapping) and isinstance(usage.get("prompt_tokens"), int) and isinstance(usage.get("completion_tokens"), int):
                ptok = int(usage["prompt_tokens"])
                ctok = int(usage["completion_tokens"])
                eff_cost = W2.compute_actual_usage_usd(ALLOWED_MODEL, usage)
                usage_fallback = False
            else:
                ptok = W2.estimate_prompt_tokens_conservative(row["body"])
                ctok = MAX_COMPLETION_TOKENS
                eff_cost = wc
                usage_fallback = True

            # Format exact Batch-compatible output line so W2.verify_and_deduplicate_jsonl reads it seamlessly
            out_record = {
                "id": f"chat_{sname}_{ridx:05d}",
                "custom_id": row["custom_id"],
                "response": {
                    "status_code": 200,
                    "request_id": safe_hdrs.get("x-request-id", ""),
                    "body": resp_body,
                },
                "error": None,
            }
            out_bytes = W2.canonical_json_bytes(out_record)

            with lock:
                res = reserved_by_key.pop(rk, wc)
                reserved_q -= res
                actual_spent_q += eff_cost
                completed_this_run += 1
                retries_this_run += int(retries_used)
                led = ledgers[sname]
                led["completed_rows"][ridx_s] = {
                    "custom_id": row["custom_id"],
                    "prompt_tokens": ptok,
                    "completion_tokens": ctok,
                    "cost_usd_q": frac_q(eff_cost),
                    "usage_fallback": usage_fallback,
                    "retries_used": int(retries_used),
                    "request_id": safe_hdrs.get("x-request-id", ""),
                }
                led["http_status_counts"]["200"] = led["http_status_counts"].get("200", 0) + 1
                led["http_retries_total"] = int(led.get("http_retries_total", 0)) + int(retries_used)
                http_status_run["200"] += 1
                jsonl_lines[sname][ridx] = out_bytes
                _persist_locked(sname)

                if actual_spent_q + reserved_q > budget_cap_usd_q:
                    budget_halted = True
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = f"post-reconcile cap reached ${frac_usd(actual_spent_q, 6)}"

        if pending:
            next_i = 0
            in_flight: dict[concurrent.futures.Future[None], dict[str, Any]] = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=concurrency) as pool:
                while True:
                    while next_i < len(pending) and len(in_flight) < concurrency and not halt_event.is_set():
                        row = pending[next_i]
                        ok_r, why = _try_reserve(row)
                        if ok_r:
                            fut = pool.submit(_run_row, row)
                            in_flight[fut] = row
                            next_i += 1
                            dispatched_this_run += 1
                        else:
                            if in_flight:
                                break
                            with lock:
                                budget_halted = True
                                halt_event.set()
                                if halted_reason is None:
                                    halted_reason = why
                            break
                    if not in_flight:
                        break
                    done, _ = concurrent.futures.wait(in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED)
                    for df in done:
                        in_flight.pop(df, None)
                        df.result()

        # Final persist & strict permissions check
        for sname, _ in target_slices:
            with lock:
                _persist_locked(sname)

    perm_report = verify_stage_permissions_strict(stage_dir)
    final_state = _load_or_init_tail_state(stage_dir)
    return {
        "dispatched_this_run": dispatched_this_run,
        "completed_this_run": completed_this_run,
        "http_status_this_run": dict(sorted(http_status_run.items())),
        "retries_this_run": retries_this_run,
        "budget_halted": budget_halted,
        "halted_reason": halted_reason,
        "failures": failures,
        "actual_spent_usd": final_state.get("actual_spent_usd", "0.000000"),
        "actual_spent_usd_q": final_state.get("actual_spent_usd_q", "0/1"),
        "remaining_credit_usd": final_state.get("remaining_credit_usd", frac_usd(PRE_SWEEP_CREDIT_USD_Q, 6)),
        "remaining_credit_usd_q": final_state.get("remaining_credit_usd_q", frac_q(PRE_SWEEP_CREDIT_USD_Q)),
        "total_completed_rows": final_state.get("total_completed_rows", 0),
        "total_prompt_tokens": final_state.get("total_prompt_tokens", 0),
        "total_completion_tokens": final_state.get("total_completion_tokens", 0),
        "permissions": perm_report,
    }


# ---------------------------------------------------------------------------
# Sequential Local Lean 4.36.0 Verification (#7224 killpg + literal [] check)
# ---------------------------------------------------------------------------


def verify_shard_lean_sequential(
    *,
    stage_dir: Path,
    shard_name: str,
    prior_verified_hashes: set[str],
    prior_verified_rids: set[str],
    sibling_verified_hashes: set[str],
    sibling_verified_rids: set[str],
    max_rows: int | None = None,
    chunk_size: int = 8,
    timeout_sec: int = 120,
) -> dict[str, Any]:
    """Run sequential Lean 4.36.0 `lake build` + `#print axioms` + `whnf` + `leanchecker --fresh RC=0`."""
    rp = stage_dir / "results_chat" / f"{shard_name}.jsonl"
    W2.require(rp.exists(), "ERR_RESULTS_MISSING", f"missing {rp.name}")
    raw_lines = [ln for ln in rp.read_bytes().splitlines() if ln.strip()]
    if max_rows is not None:
        raw_lines = raw_lines[:max_rows]
    raw_lines_str = [ln.decode("utf-8") for ln in raw_lines]

    seen_hashes = set(prior_verified_hashes) | set(sibling_verified_hashes)
    seen_rids = set(prior_verified_rids) | set(sibling_verified_rids)

    # Keep transient Lean scratch inside 0700 HOLD_PRIVATE_TOS directory (zero raw text in /tmp)
    tmp_root = stage_dir / ".tmp_lean_verify"
    P2B.ensure_private_dir_0700(tmp_root)
    old_tmpdir = os.environ.get("TMPDIR")
    os.environ["TMPDIR"] = str(tmp_root)
    try:
        with patch_w2_subprocess_killpg():
            # Patch chunk_size inside verify_lean4_batch_victory by wrapping it cleanly
            orig_batch = W2.verify_lean4_batch_victory

            def _seq_batch_wrapper(
                sources: Sequence[tuple[str, str]],
                *,
                timeout_sec: int = W2.DEFAULT_LEANCHECKER_TIMEOUT_SEC,
                run_leanchecker: bool = True,
                chunk_size: int = chunk_size,
            ) -> dict[str, Any]:
                return orig_batch(
                    sources,
                    timeout_sec=timeout_sec,
                    run_leanchecker=run_leanchecker,
                    chunk_size=chunk_size,
                )

            W2.verify_lean4_batch_victory = _seq_batch_wrapper  # type: ignore[assignment]
            try:
                accepted, vsummary = W2.verify_and_deduplicate_jsonl(
                    raw_lines_str,
                    track="track_b",
                    run_live_lean=True,
                    run_leanchecker=True,
                    default_model=ALLOWED_MODEL,
                    external_seen_hashes=seen_hashes,
                    external_seen_record_ids=seen_rids,
                    leanchecker_timeout_sec=timeout_sec,
                )
            finally:
                W2.verify_lean4_batch_victory = orig_batch  # type: ignore[assignment]
    finally:
        if old_tmpdir is None:
            os.environ.pop("TMPDIR", None)
        else:
            os.environ["TMPDIR"] = old_tmpdir
        # Clean up transient directory completely
        import shutil
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)

    # Compute exact theorem counts & literal [] axiom breakdown
    total_thms = 0
    literal_empty_thms = 0
    literal_empty_files = 0
    axiom_hist: Counter[str] = Counter()
    forbidden_axiom_count = 0
    new_hashes: set[str] = set()
    new_rids: set[str] = set()

    for rec in accepted:
        rid = str(rec.get("record_id", "")).strip()
        if rid:
            new_rids.add(rid)
        dh_rec = W2._record_dedup_hash("track_b", rec)
        if dh_rec:
            new_hashes.add(dh_rec)
        va = rec.get("victory_audit") or {}
        ax_map = va.get("axioms_by_theorem") or {}
        file_all_empty = bool(ax_map)
        for _thm, axs in ax_map.items():
            total_thms += 1
            if not axs:
                literal_empty_thms += 1
            else:
                file_all_empty = False
                for a in axs:
                    axiom_hist[str(a)] += 1
                    if a not in W2.ALLOWED_LEAN_AXIOMS:
                        forbidden_axiom_count += 1
        if file_all_empty:
            literal_empty_files += 1

    # Write verified JSONL strictly with 0600 inside verified_outputs/ (full shard) or results_chat/ (canary slice)
    out_bytes = b"".join(W2.canonical_json_bytes(r) for r in accepted)
    out_sha = W2.sha256_bytes(out_bytes)
    if max_rows is None:
        out_path = stage_dir / "verified_outputs" / f"{shard_name}_verified.jsonl"
    else:
        out_path = stage_dir / "results_chat" / f"{shard_name}_canary_{max_rows}_verified.jsonl"
    P2B.write_private_0600_atomic(out_path, out_bytes)

    n_lines = len(raw_lines)
    pass_rate_q = Fraction(len(accepted), n_lines) if n_lines > 0 else Fraction(0, 1)
    orphans = count_orphan_lean_procs()
    lc_audit = vsummary.get("leanchecker_batch_audit") or {}

    report = {
        "shard_name": shard_name,
        "slice_rows": n_lines,
        "is_full_shard": max_rows is None,
        "accepted_unique_files": len(accepted),
        "pass_rate_q": frac_q(pass_rate_q),
        "pass_rate_pct": round(100.0 * float(pass_rate_q), 2),
        "verified_theorems_total": total_thms,
        "literal_empty_axiom_files": literal_empty_files,
        "literal_empty_axiom_theorems": literal_empty_thms,
        "axiom_histogram": dict(sorted(axiom_hist.items())),
        "forbidden_axiom_count": forbidden_axiom_count,
        "leanchecker_fresh_rc": lc_audit.get("leanchecker_fresh_rc"),
        "leanchecker_passed": lc_audit.get("passed"),
        "bisect_splits": lc_audit.get("bisect_splits", 0),
        "valid_json_count": vsummary.get("valid_json_count", 0),
        "valid_json_rate": vsummary.get("valid_json_rate", "0/1"),
        "truncation_rate": vsummary.get("truncation_rate", "0/1"),
        "duplicate_count": vsummary.get("duplicate_count", 0),
        "rejected_counts": vsummary.get("rejected_counts", {}),
        "verified_output_relpath": str(out_path.relative_to(stage_dir)),
        "verified_jsonl_sha256": out_sha,
        "orphan_lean_procs": orphans,
        "orphan_lean_count": len(orphans),
    }

    # Persist into state.json
    with W2.acquire_output_dir_lock(stage_dir):
        state = _load_or_init_tail_state(stage_dir)
        sh = state["shards"].setdefault(shard_name, {"shard_name": shard_name})
        if max_rows is None:
            sh["verification_summary"] = report
            sh["status"] = (
                "verified_lean_kernel"
                if (
                    report["leanchecker_fresh_rc"] == 0
                    and report["forbidden_axiom_count"] == 0
                    and pass_rate_q >= MIN_LC_PASS_RATE_Q
                )
                else "verification_below_gate"
            )
        else:
            sh["canary_verification_summary"] = report
        state_bytes = json.dumps(state, indent=2, sort_keys=True, ensure_ascii=False).encode("utf-8") + b"\n"
        P2B.write_private_0600_atomic(stage_dir / "state.json", state_bytes)

    perm_report = verify_stage_permissions_strict(stage_dir)
    report["permissions"] = perm_report
    return {
        "report": report,
        "new_hashes": new_hashes,
        "new_rids": new_rids,
    }


# ---------------------------------------------------------------------------
# Self-Test ($0.00 spend: mock HTTP + real Lean 4.36.0 + killpg + 0600)
# ---------------------------------------------------------------------------


def run_self_test() -> dict[str, Any]:
    """Zero-spend self-test validating model lock, budget cap, killpg, Lean 4.36.0, and 0600 perms."""
    results: dict[str, Any] = {}

    # 1. Model lock test
    for bad in ("muse-wonder-1.0", "muse-spark-1.3", "muse-ember-1.1", "muse-spark-1.3-contributor"):
        blocked = False
        try:
            validate_model_strict(bad)
        except W2.SecurityGuardError:
            blocked = True
        W2.require(blocked, "ERR_SELFTEST_MODEL_LOCK", f"failed to block {bad}")
    validate_model_strict(ALLOWED_MODEL)
    results["t1_model_lock"] = "PASS"

    # 2. killpg timeout orphan test (#7224)
    timed_out = False
    try:
        run_cmd_killpg(["bash", "-c", "sleep 30 & sleep 30"], timeout=0.3)
    except subprocess.TimeoutExpired:
        timed_out = True
    W2.require(timed_out, "ERR_SELFTEST_KILLPG", "expected TimeoutExpired")
    results["t2_killpg_orphan_guard"] = "PASS"

    # 3. End-to-end temp stage + mock HTTP + real Lean 4.36.0 + leanchecker --fresh + 0600 check
    with tempfile.TemporaryDirectory(prefix="meta_tail_selftest_") as td:
        tdir = Path(td) / "staged_tail_final"
        empty_prior = {
            "prior_cids": set(),
            "prior_prompt_hashes": set(),
            "prior_verified_hashes": set(),
            "prior_verified_rids": set(),
            "prior_theorems": set(),
            "counts_by_dir": {},
        }
        st_res = stage_tail_inputs(tdir, empty_prior)
        W2.require(st_res["manifest"]["total_rows"] == 1440, "ERR_SELFTEST_ROWS", "expected 1440 rows")
        W2.require(st_res["permissions"]["non_600_files"] == 0 and st_res["permissions"]["non_700_dirs"] == 0, "ERR_SELFTEST_PERMS", "bad perms")

        # Mock HTTP transport returning valid Pure-Init Lean 4.36.0 JSON with literal [] axioms
        call_counter = {"n": 0}

        def mock_transport(method: str, url: str, headers: dict[str, str], body: bytes | None, timeout: int) -> W2.HTTPResponseData:
            call_counter["n"] += 1
            n = call_counter["n"]
            req_obj = json.loads((body or b"{}").decode("utf-8"))
            u_msg = req_obj["messages"][-1]["content"]
            # Extract rec_id and thm_prefix
            import re
            m_rid = re.search(r"record `([^`]+)`", u_msg)
            m_thm = re.search(r"theorem `([^`]+)_main`", u_msg)
            rid = m_rid.group(1) if m_rid else f"mock:{n}"
            tp = m_thm.group(1) if m_thm else f"mock_thm_{n}"
            lean_code = (
                f"def {tp}_clip (r lo hi : Int) : Int := max lo (min r hi)\n\n"
                f"theorem {tp}_main (r lo hi : Int) (_h : lo ≤ hi) : lo ≤ {tp}_clip r lo hi := by\n"
                f"  unfold {tp}_clip\n"
                f"  exact Int.le_max_left lo (min r hi)\n\n"
                f"theorem {tp}_aux_nat_add (a b : Nat) : (a + {n}) + b = a + ({n} + b) := by\n"
                f"  induction b with\n"
                f"  | zero => rfl\n"
                f"  | succ k ih => exact congrArg Nat.succ ih\n"
            )
            inner = {
                "record_id": rid,
                "kind": "lean4_pure_init",
                "difficulty": "foundation",
                "domain": "tail_asym_clip_drgrpo_arith",
                "problem_statement": f"Prove asymmetric clip lower enclosure for instance {n}.",
                "lean4_code": lean_code,
                "final_answer": f"Proved {tp}_main and {tp}_aux_nat_add in Pure-Init Lean 4.36.0.",
                "target_theorems": [f"{tp}_main", f"{tp}_aux_nat_add"],
                "reasoning_trace": "Direct lower-bound proof via Int.le_max_left and omega.",
            }
            resp = {
                "id": f"chatcmpl_mock_{n}",
                "object": "chat.completion",
                "model": ALLOWED_MODEL,
                "choices": [
                    {
                        "index": 0,
                        "message": {"role": "assistant", "content": json.dumps(inner, ensure_ascii=False)},
                        "finish_reason": "stop",
                    }
                ],
                "usage": {"prompt_tokens": 500, "completion_tokens": 200, "total_tokens": 700},
            }
            return W2.HTTPResponseData(
                status=200,
                body=json.dumps(resp).encode("utf-8"),
                safe_headers={"x-request-id": f"mock-req-{n}"},
            )

        client = W2.MetaBatchHTTPClient("LLM|selftest-fake-key-0000000000000000", transport=mock_transport)
        # Strict pre-dispatch budget cap halt test: $0.0020 < 1 row worst-case (~$0.0032) -> 0 rows dispatched!
        disp_zero = dispatch_rows_live(
            client=client,
            stage_dir=tdir,
            target_slices=[(TAIL_SHARD_SPECS[0].shard_name, 3)],
            budget_cap_usd_q=Fraction(2, 1000),  # $0.0020
            concurrency=1,
        )
        W2.require(
            disp_zero["completed_this_run"] == 0
            and disp_zero["dispatched_this_run"] == 0
            and disp_zero["budget_halted"] is True
            and disp_zero["actual_spent_usd"] == "0.000000",
            "ERR_SELFTEST_BUDGET_HALT",
            f"expected 0-row budget halt, got {disp_zero}",
        )
        results["t3_strict_budget_cap_halt"] = "PASS"

        # Normal 3-row dispatch under $0.05 canary cap
        disp_ok = dispatch_rows_live(
            client=client,
            stage_dir=tdir,
            target_slices=[(TAIL_SHARD_SPECS[0].shard_name, 3)],
            budget_cap_usd_q=CANARY_CAP_USD_Q,
            concurrency=2,
        )
        W2.require(disp_ok["completed_this_run"] == 3 and disp_ok["budget_halted"] is False, "ERR_SELFTEST_DISP", f"bad disp {disp_ok}")

        # Now run real sequential Lean 4.36.0 + leanchecker --fresh verification on the mock rows!
        ver_res = verify_shard_lean_sequential(
            stage_dir=tdir,
            shard_name=TAIL_SHARD_SPECS[0].shard_name,
            prior_verified_hashes=set(),
            prior_verified_rids=set(),
            sibling_verified_hashes=set(),
            sibling_verified_rids=set(),
            max_rows=3,
            chunk_size=2,
            timeout_sec=120,
        )
        rep = ver_res["report"]
        W2.require(rep["accepted_unique_files"] == 3, "ERR_SELFTEST_LEAN", f"expected 3 verified, got {rep}")
        W2.require(rep["leanchecker_fresh_rc"] == 0, "ERR_SELFTEST_LC", f"expected lc_rc=0, got {rep}")
        W2.require(rep["literal_empty_axiom_theorems"] >= 3, "ERR_SELFTEST_AX", f"expected >=3 literal [] thms, got {rep}")
        W2.require(rep["orphan_lean_count"] == 0, "ERR_SELFTEST_ORPHAN", f"orphans: {rep['orphan_lean_procs']}")
        W2.require(rep["permissions"]["non_600_files"] == 0 and rep["permissions"]["non_700_dirs"] == 0, "ERR_SELFTEST_PERMS2", "bad perms")
        results["t3_mock_dispatch_and_live_leanchecker"] = {
            "status": "PASS",
            "verified_files": rep["accepted_unique_files"],
            "verified_theorems": rep["verified_theorems_total"],
            "literal_empty_theorems": rep["literal_empty_axiom_theorems"],
            "leanchecker_fresh_rc": rep["leanchecker_fresh_rc"],
            "orphan_lean_count": rep["orphan_lean_count"],
        }

    results["overall"] = "PASS"
    results["live_spend_usd"] = "0.000000"
    return results


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-META-TAIL-FINAL-SWEEP-DEC08 Option A runner")
    parser.add_argument("--stage-dir", type=Path, default=DEFAULT_STAGE_DIR)
    parser.add_argument("--self-test", action="store_true", help="Run $0.00 self-test with live local Lean 4.36.0")
    parser.add_argument("--dry-run", action="store_true", help="Stage 2x720 inputs, verify 0 prior overlap & 0600 perms ($0)")
    parser.add_argument("--canary", action="store_true", help="Dispatch 8-row live canary (<= $0.05 cap)")
    parser.add_argument("--verify-canary", action="store_true", help="Verify 8-row canary locally via sequential Lean 4.36.0")
    parser.add_argument("--dispatch-shard", type=str, default=None, help="Dispatch live rows for one shard under $2.90 cap")
    parser.add_argument("--verify-shard", type=str, default=None, help="Verify one full shard locally via sequential Lean 4.36.0")
    parser.add_argument("--concurrency", type=int, default=8)
    parser.add_argument("--http-timeout-sec", type=int, default=180)
    parser.add_argument("--chunk-size", type=int, default=8)
    parser.add_argument("--timeout-sec", type=int, default=120)
    args = parser.parse_args(argv)

    if args.self_test:
        res = run_self_test()
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    stage_dir: Path = args.stage_dir.resolve()

    if args.dry_run:
        prior_idx = load_all_prior_wave_indices(PRIOR_WAVE_DIRS)
        res = stage_tail_inputs(stage_dir, prior_idx)
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    if args.canary:
        W2.require((stage_dir / "tail_manifest.json").exists(), "ERR_NOT_STAGED", "run --dry-run first")
        key = W2.load_meta_api_key(W2.DEFAULT_KEY_PATH)
        client = W2.MetaBatchHTTPClient(key, timeout_sec=args.http_timeout_sec)
        slices = [(s.shard_name, CANARY_ROWS_PER_SHARD) for s in TAIL_SHARD_SPECS]
        res = dispatch_rows_live(
            client=client,
            stage_dir=stage_dir,
            target_slices=slices,
            budget_cap_usd_q=CANARY_CAP_USD_Q,
            concurrency=min(4, args.concurrency),
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    if args.verify_canary:
        prior_idx = load_all_prior_wave_indices(PRIOR_WAVE_DIRS)
        sib_h: set[str] = set()
        sib_r: set[str] = set()
        reports = []
        tot_rows = 0
        tot_acc = 0
        tot_thms = 0
        tot_empty_thms = 0
        for s in TAIL_SHARD_SPECS:
            vr = verify_shard_lean_sequential(
                stage_dir=stage_dir,
                shard_name=s.shard_name,
                prior_verified_hashes=prior_idx["prior_verified_hashes"],
                prior_verified_rids=prior_idx["prior_verified_rids"],
                sibling_verified_hashes=sib_h,
                sibling_verified_rids=sib_r,
                max_rows=CANARY_ROWS_PER_SHARD,
                chunk_size=min(4, args.chunk_size),
                timeout_sec=args.timeout_sec,
            )
            sib_h |= vr["new_hashes"]
            sib_r |= vr["new_rids"]
            rep = vr["report"]
            reports.append(rep)
            tot_rows += rep["slice_rows"]
            tot_acc += rep["accepted_unique_files"]
            tot_thms += rep["verified_theorems_total"]
            tot_empty_thms += rep["literal_empty_axiom_theorems"]

        state = _load_or_init_tail_state(stage_dir)
        spent_q = Fraction(state.get("actual_spent_usd_q", "0/1"))
        mean_usd_row_q = spent_q / tot_rows if tot_rows > 0 else Fraction(0, 1)
        pass_rate_q = Fraction(tot_acc, tot_rows) if tot_rows > 0 else Fraction(0, 1)
        all_lc_ok = all(r["leanchecker_fresh_rc"] == 0 and r["forbidden_axiom_count"] == 0 for r in reports)
        all_perms_ok = all(r["permissions"]["non_600_files"] == 0 and r["permissions"]["non_700_dirs"] == 0 for r in reports)
        all_orphans_ok = all(r["orphan_lean_count"] == 0 for r in reports)
        canary_pass = (
            tot_rows == 2 * CANARY_ROWS_PER_SHARD
            and spent_q <= CANARY_CAP_USD_Q
            and mean_usd_row_q <= MAX_USD_PER_ROW_Q
            and pass_rate_q >= MIN_LC_PASS_RATE_Q
            and all_lc_ok
            and all_perms_ok
            and all_orphans_ok
        )
        gate_obj = {
            "canary_passed": canary_pass,
            "total_rows": tot_rows,
            "accepted_unique_files": tot_acc,
            "verified_theorems_total": tot_thms,
            "literal_empty_axiom_theorems": tot_empty_thms,
            "pass_rate_q": frac_q(pass_rate_q),
            "pass_rate_pct": round(100.0 * float(pass_rate_q), 2),
            "spent_usd_q": frac_q(spent_q),
            "spent_usd": frac_usd(spent_q, 6),
            "mean_usd_per_row_q": frac_q(mean_usd_row_q),
            "mean_usd_per_row": frac_usd(mean_usd_row_q, 6),
            "projected_1440_usd": frac_usd(mean_usd_row_q * 1440, 6),
            "all_lc_ok": all_lc_ok,
            "all_perms_ok": all_perms_ok,
            "all_orphans_ok": all_orphans_ok,
            "shard_reports": reports,
        }
        with W2.acquire_output_dir_lock(stage_dir):
            st = _load_or_init_tail_state(stage_dir)
            st["canary_gate"] = gate_obj
            st_bytes = json.dumps(st, indent=2, sort_keys=True, ensure_ascii=False).encode("utf-8") + b"\n"
            P2B.write_private_0600_atomic(stage_dir / "state.json", st_bytes)
        verify_stage_permissions_strict(stage_dir)
        print(json.dumps(gate_obj, indent=2, sort_keys=True))
        return 0 if canary_pass else 2

    if args.dispatch_shard:
        sname = args.dispatch_shard
        W2.require(sname in SHARD_BY_NAME, "ERR_UNKNOWN_SHARD", f"unknown shard {sname}")
        state = _load_or_init_tail_state(stage_dir)
        cg = state.get("canary_gate")
        W2.require(
            isinstance(cg, Mapping) and cg.get("canary_passed") is True,
            "ERR_CANARY_GATE_REQUIRED",
            "live full-shard dispatch blocked until canary_gate.canary_passed == True",
            W2.SecurityGuardError,
        )
        # If dispatching shard 2, verify shard 1 already passed its kill-gate!
        if sname == TAIL_SHARD_SPECS[1].shard_name:
            s0 = state.get("shards", {}).get(TAIL_SHARD_SPECS[0].shard_name) or {}
            W2.require(
                s0.get("status") == "verified_lean_kernel",
                "ERR_SHARD1_GATE_REQUIRED",
                f"shard 1 must be verified_lean_kernel before shard 2 dispatch (got {s0.get('status')!r})",
                W2.SecurityGuardError,
            )
        key = W2.load_meta_api_key(W2.DEFAULT_KEY_PATH)
        client = W2.MetaBatchHTTPClient(key, timeout_sec=args.http_timeout_sec)
        res = dispatch_rows_live(
            client=client,
            stage_dir=stage_dir,
            target_slices=[(sname, SHARD_BY_NAME[sname].count)],
            budget_cap_usd_q=HARD_BUDGET_CAP_USD_Q,
            concurrency=args.concurrency,
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    if args.verify_shard:
        sname = args.verify_shard
        W2.require(sname in SHARD_BY_NAME, "ERR_UNKNOWN_SHARD", f"unknown shard {sname}")
        prior_idx = load_all_prior_wave_indices(PRIOR_WAVE_DIRS)
        # Also dedup against sibling shard's verified_outputs if present
        sib_h: set[str] = set()
        sib_r: set[str] = set()
        vo_dir = stage_dir / "verified_outputs"
        if vo_dir.is_dir():
            for fp in sorted(vo_dir.glob("*_verified.jsonl")):
                if fp.name == f"{sname}_verified.jsonl":
                    continue
                for raw_ln in fp.read_text(encoding="utf-8").splitlines():
                    if not raw_ln.strip():
                        continue
                    obj = json.loads(raw_ln)
                    rid = str(obj.get("record_id", "")).strip()
                    if rid:
                        sib_r.add(rid)
                    dh_sib = W2._record_dedup_hash("track_b", obj)
                    if dh_sib:
                        sib_h.add(dh_sib)
        vr = verify_shard_lean_sequential(
            stage_dir=stage_dir,
            shard_name=sname,
            prior_verified_hashes=prior_idx["prior_verified_hashes"],
            prior_verified_rids=prior_idx["prior_verified_rids"],
            sibling_verified_hashes=sib_h,
            sibling_verified_rids=sib_r,
            max_rows=None,
            chunk_size=args.chunk_size,
            timeout_sec=args.timeout_sec,
        )
        print(json.dumps(vr["report"], indent=2, sort_keys=True))
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
