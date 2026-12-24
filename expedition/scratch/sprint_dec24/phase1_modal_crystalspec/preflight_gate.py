"""Shared $0 preflight & Counterfactual-Harness hard-zeroing gate (CrystalSpec Stage-1).

Enforced before EVERY paid run (kaizen-delta-7):
  * step1_loss <= 3 * ln(V)
  * future_diff == 0.0            (strict causality: no future-token leakage)
  * query_diff > 1e-4             (the model actually reacts to the query)
  * wall_ratio <= 2.0             (speculative wall vs AR wall sanity)
  * exact greedy / RNG-coupled identity: 0 mismatches, 0 forced-case failures
  * draft rank == coeff rank == expected rank (4 for Astra)

R4 discipline: zero bare `assert`s; every violation raises RuntimeError with the
gate name. All rollouts below are pure-Python/numpy and CPU-only by construction.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, asdict
from typing import Callable, Iterable, Sequence

import numpy as np

STEP1_LOSS_LN_MULTIPLIER = 3.0
QUERY_DIFF_MIN = 1e-4
WALL_RATIO_MAX = 2.0
EXPECTED_RANK = 4

TargetNext = Callable[[tuple, ...], int]
Propose = Callable[[tuple, int], int]
TargetLogits = Callable[[tuple], np.ndarray]


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


@dataclass(frozen=True)
class PreflightReport:
    step1_loss: float
    vocab_size: int
    future_diff: float
    query_diff: float
    wall_ratio: float
    greedy_mismatches: int
    coupled_mismatches: int
    forced_case_failures: int
    draft_rank: int
    coeff_rank: int
    streams_checked: int


def run_preflight_gate(report: PreflightReport, expected_rank: int = EXPECTED_RANK,
                       min_streams: int = 1) -> dict:
    """Hard-zeroing gate. Returns a verdict dict on PASS; raises RuntimeError on any fault."""
    v = report.vocab_size
    require(isinstance(v, int) and v >= 2, f"preflight[vocab]: invalid vocab_size={v!r}")
    limit = STEP1_LOSS_LN_MULTIPLIER * math.log(v)
    require(math.isfinite(report.step1_loss),
            f"preflight[step1_loss]: non-finite step1_loss={report.step1_loss!r}")
    require(report.step1_loss <= limit,
            f"preflight[step1_loss]: {report.step1_loss:.6f} > 3*ln(V)={limit:.6f} (V={v})")
    require(math.isfinite(report.future_diff) and report.future_diff == 0.0,
            f"preflight[future_diff]: {report.future_diff!r} != 0.0 (future-token leakage)")
    require(math.isfinite(report.query_diff) and report.query_diff > QUERY_DIFF_MIN,
            f"preflight[query_diff]: {report.query_diff!r} <= {QUERY_DIFF_MIN} (dead query path)")
    require(math.isfinite(report.wall_ratio) and 0.0 < report.wall_ratio <= WALL_RATIO_MAX,
            f"preflight[wall_ratio]: {report.wall_ratio!r} outside (0, {WALL_RATIO_MAX}]")
    require(report.greedy_mismatches == 0,
            f"preflight[greedy_identity]: {report.greedy_mismatches} greedy ID mismatches != 0")
    require(report.coupled_mismatches == 0,
            f"preflight[coupled_identity]: {report.coupled_mismatches} RNG-coupled mismatches != 0")
    require(report.forced_case_failures == 0,
            f"preflight[forced_cases]: {report.forced_case_failures} forced accept/reject/stop failures != 0")
    require(report.draft_rank == expected_rank,
            f"preflight[rank]: draft_rank={report.draft_rank} != expected {expected_rank}")
    require(report.coeff_rank == expected_rank,
            f"preflight[rank]: coeff_rank={report.coeff_rank} != expected {expected_rank} (rank mismatch)")
    require(report.streams_checked >= min_streams,
            f"preflight[coverage]: streams_checked={report.streams_checked} < {min_streams}")
    verdict = asdict(report)
    verdict.update({"gate": "PASS", "step1_loss_limit": limit,
                    "query_diff_min": QUERY_DIFF_MIN, "wall_ratio_max": WALL_RATIO_MAX,
                    "expected_rank": expected_rank})
    return verdict


def causality_probes(forward_logits: Callable[[Sequence[int]], np.ndarray],
                     base_ids: Sequence[int], split: int,
                     alt_future_ids: Sequence[int], query_pos: int,
                     alt_query_id: int) -> tuple:
    """Measure (future_diff, query_diff) for a causal LM logits callable.

    future_diff: max |logit diff| on positions < split when tokens at/after split change.
    query_diff:  max |logit diff| when the token at query_pos is replaced.
    """
    base = np.asarray(forward_logits(base_ids), dtype=np.float64)
    fut = list(base_ids[:split]) + list(alt_future_ids)
    fut_logits = np.asarray(forward_logits(fut), dtype=np.float64)
    n = min(split, len(base), len(fut_logits))
    future_diff = float(np.max(np.abs(base[:n] - fut_logits[:n]))) if n else 0.0
    qry = list(base_ids)
    qry[query_pos] = alt_query_id
    qry_logits = np.asarray(forward_logits(qry), dtype=np.float64)
    query_diff = float(np.max(np.abs(base - qry_logits)))
    return future_diff, query_diff


# ---------------------------------------------------------------------------
# Exact greedy identity harness (Astra two-row late-conditioned round, verbatim
# scheduling from BLUEPRINT_L2_ASTRA.md). The target must be row-batch invariant.
# ---------------------------------------------------------------------------

def greedy_ar_rollout(target_next: TargetNext, prefix: Sequence[int], n_new: int,
                      eos: frozenset = frozenset()) -> list:
    require(n_new >= 0, "harness[n_new]: negative generation length")
    out: list = []
    ctx = tuple(prefix)
    for _ in range(n_new):
        y = int(target_next(ctx))
        out.append(y)
        if y in eos:
            break
        ctx = ctx + (y,)
    return out


def speculative_rollout(target_next: TargetNext, propose: Propose,
                        prefix: Sequence[int], n_new: int,
                        eos: frozenset = frozenset()) -> tuple:
    """Returns (emitted_ids, committed_prefix). One verify round = rows [x, d].

    Invariant checked at every round: committed == prefix + emitted[:-1]
    (the last emitted token is the uncached x; rejected drafts never commit).
    """
    require(n_new >= 0, "harness[n_new]: negative generation length")
    committed = list(prefix)
    x = int(target_next(tuple(committed)))          # prefill emission
    out = [x]
    if n_new == 0:
        return [], committed
    if x in eos:
        return out, committed
    while len(out) < n_new:
        require(committed == list(prefix) + out[:-1],
                "harness[cache_invariant]: committed KV prefix diverged from emitted IDs")
        d = int(propose(tuple(committed), x))
        y0 = int(target_next(tuple(committed) + (x,)))
        if y0 != d:                                  # reject: discard KV(d)
            committed.append(x)
            out.append(y0)
            if y0 in eos:
                break
            x = y0
        else:                                        # accept: commit KV(x, d)
            committed.append(x)
            committed.append(d)
            out.append(d)
            if d in eos:
                break
            if len(out) < n_new:                     # bonus row-1 emission
                y1 = int(target_next(tuple(committed)))
                out.append(y1)
                if y1 in eos:
                    break
                x = y1
    return out[:n_new], committed


def verify_greedy_identity(target_next: TargetNext, propose: Propose,
                           cases: Iterable[tuple]) -> dict:
    """cases: iterable of (prefix, n_new, eos). Returns mismatch counts."""
    mismatches = 0
    cache_failures = 0
    decisions = 0
    streams = 0
    for prefix, n_new, eos in cases:
        gold = greedy_ar_rollout(target_next, prefix, n_new, eos)
        try:
            got, committed = speculative_rollout(target_next, propose, prefix, n_new, eos)
        except RuntimeError:
            cache_failures += 1
            streams += 1
            continue
        if got != gold:
            mismatches += 1
        # Terminal-accept rounds legitimately commit the last accepted draft, so
        # the committed prefix may equal prefix+got (else prefix+got[:-1]).
        if committed not in (list(prefix) + got[:-1], list(prefix) + got):
            cache_failures += 1
        decisions += len(gold)
        streams += 1
    return {"greedy_mismatches": mismatches, "cache_failures": cache_failures,
            "decisions": decisions, "streams_checked": streams}


# ---------------------------------------------------------------------------
# RNG-coupled sampling identity. RNG keyed by (request seed, output index) so a
# rejected draft row consumes NO randomness; induction gives exact AR identity.
# ---------------------------------------------------------------------------

def _softmax(logits: np.ndarray) -> np.ndarray:
    z = np.asarray(logits, dtype=np.float64)
    z = z - np.max(z)
    p = np.exp(z)
    return p / p.sum()


def _draw(target_logits: TargetLogits, ctx: tuple, seed: int, index: int) -> int:
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence([seed, index])))
    p = _softmax(target_logits(ctx))
    return int(rng.choice(len(p), p=p))


def sampled_ar_rollout(target_logits: TargetLogits, prefix: Sequence[int],
                       n_new: int, seed: int, eos: frozenset = frozenset()) -> list:
    out: list = []
    ctx = tuple(prefix)
    for i in range(n_new):
        y = _draw(target_logits, ctx, seed, i)
        out.append(y)
        if y in eos:
            break
        ctx = ctx + (y,)
    return out


def sampled_spec_rollout(target_logits: TargetLogits, propose: Propose,
                         prefix: Sequence[int], n_new: int, seed: int,
                         eos: frozenset = frozenset()) -> list:
    committed = list(prefix)
    x = _draw(target_logits, tuple(committed), seed, 0)   # prefill emission
    out = [x]
    if n_new == 0:
        return []
    if x in eos:
        return out
    while len(out) < n_new:
        d = int(propose(tuple(committed), x))             # deterministic draft
        y0 = _draw(target_logits, tuple(committed) + (x,), seed, len(out))
        if y0 != d:                                       # reject: no RNG for row d
            committed.append(x)
            out.append(y0)
            if y0 in eos:
                break
            x = y0
        else:
            committed.append(x)
            committed.append(d)
            out.append(d)
            if d in eos:
                break
            if len(out) < n_new:
                y1 = _draw(target_logits, tuple(committed), seed, len(out))
                out.append(y1)
                if y1 in eos:
                    break
                x = y1
    return out[:n_new]


def verify_coupled_identity(target_logits: TargetLogits, propose: Propose,
                            cases: Iterable[tuple], seed: int) -> dict:
    mismatches = 0
    decisions = 0
    streams = 0
    for prefix, n_new, eos in cases:
        gold = sampled_ar_rollout(target_logits, prefix, n_new, seed, eos)
        got = sampled_spec_rollout(target_logits, propose, prefix, n_new, seed, eos)
        if got != gold:
            mismatches += 1
        decisions += len(gold)
        streams += 1
    return {"coupled_mismatches": mismatches, "decisions": decisions,
            "streams_checked": streams}


# ---------------------------------------------------------------------------
# $0 static anti-placeholder gate (P0 #1/#2/#4/#5 source-level enforcement)
# ---------------------------------------------------------------------------

import ast
import os
import py_compile
import shutil
import subprocess
import tempfile

BANNED_BENCH_CALLS = frozenset({
    "quantize_w4_g128", "quantize_q2_4level", "quantize_q2_turing",
    "W4Linear", "Q2Linear", "Q2TuringLinear", "quantized_weight",
})


def _calls_in(node):
    for n in ast.walk(node):
        if isinstance(n, ast.Call):
            f = n.func
            if isinstance(f, ast.Name):
                yield f.id
            elif isinstance(f, ast.Attribute):
                yield f.attr


def static_placeholder_scan(pkg_dir: str, files: Sequence[str]) -> list:
    """Return a list of violation strings (empty == clean)."""
    violations: list = []
    for fname in files:
        path = os.path.join(pkg_dir, fname)
        with open(path, "r", encoding="utf-8") as fh:
            src = fh.read()
        tree = ast.parse(src, filename=path)
        is_test = fname.startswith("test_")
        for n in ast.walk(tree):
            if isinstance(n, ast.Assert):
                violations.append(f"{fname}:{n.lineno}: bare assert")
            if isinstance(n, ast.Assign):
                for t in n.targets:
                    if isinstance(t, ast.Name) and t.id == "tau_fq":
                        names = {x.id for x in ast.walk(n.value) if isinstance(x, ast.Name)}
                        if "tau_qq" in names:
                            violations.append(
                                f"{fname}:{n.lineno}: hardcoded tau_fq derived from tau_qq")
                    if isinstance(t, ast.Name) and t.id == "Q2_ISLAND_LAYERS":
                        lits = {x.value for x in ast.walk(n.value)
                                if isinstance(x, ast.Constant) and isinstance(x.value, int)}
                        if {34, 35} <= lits:
                            violations.append(
                                f"{fname}:{n.lineno}: hardcoded Q2_ISLAND_LAYERS (0,34,35)")
            if isinstance(n, ast.FunctionDef) and "bench" in n.name:
                for call in _calls_in(n):
                    if call in BANNED_BENCH_CALLS:
                        violations.append(
                            f"{fname}:{n.lineno}: fake-quant/STE call {call!r} inside bench {n.name!r}")
        if not is_test and fname != "preflight_gate.py":
            oracle_needle = "target_next(" + "ctx"
            if oracle_needle in src:
                violations.append(f"{fname}: oracle self-draft {oracle_needle!r} present")
    return violations


def modal_cli_ready(timeout: float = 20.0) -> dict:
    """Probe the modal CLI locally ($0.00): `modal --version` never spends."""
    exe = shutil.which("modal")
    if exe is None:
        return {"available": False, "version": None, "path": None}
    try:
        proc = subprocess.run([exe, "--version"], capture_output=True, text=True,
                              timeout=timeout)
        return {"available": proc.returncode == 0,
                "version": (proc.stdout or proc.stderr).strip(), "path": exe}
    except Exception as exc:
        return {"available": False, "version": None, "path": exe, "error": repr(exc)}


def main() -> int:
    pkg_dir = os.path.dirname(os.path.abspath(__file__))
    files = sorted(f for f in os.listdir(pkg_dir) if f.endswith(".py"))
    violations = static_placeholder_scan(pkg_dir, files)
    with tempfile.TemporaryDirectory() as tmp:
        for fname in files:
            py_compile.compile(os.path.join(pkg_dir, fname),
                               cfile=os.path.join(tmp, fname + "c"), doraise=True)
    ready = modal_cli_ready()
    print(f"files_scanned={len(files)}")
    print(f"py_compile=PASS ({len(files)} files)")
    print(f"modal_cli available={ready['available']} version={ready.get('version')!r}")
    if violations:
        for v in violations:
            print("VIOLATION " + v)
        print(f"PREFLIGHT: FAIL ({len(violations)} violations)")
        return 1
    print("banned_placeholders=0 bare_asserts=0 oracle_self_drafts=0 bench_ste=0")
    print("PREFLIGHT: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
