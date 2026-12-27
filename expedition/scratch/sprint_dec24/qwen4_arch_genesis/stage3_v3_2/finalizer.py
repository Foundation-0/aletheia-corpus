#!/usr/bin/env python3
"""Reusable transactional one-shot post-exit VRAM finalizer (R2-11).

Extracted from Stage-2 post-R6 hardened harness for Stage-3+ reuse:
  - Serialized by in-process Lock + OS fcntl.flock + fsync + atomic os.replace.
  - Strictly enforces finalized is False and zero preexisting terminal evidence.
  - Validates immutable expected_seeds, non-empty matching run_id, explicit run_rc,
    parameter parity, immutable target FLOPs & slot duration.
  - Preserves (prior_kill_gates) and validates existing per-seed kill_gates against
    independently recomputed kg_pre_exit (rejecting contradictory/missing verdicts
    as FAIL_CONTRADICTORY_SEED_VERDICT with exit code 1).
  - Enforces post_exit_vram_mib < 50.0 MiB and zero promotion of failed runs.
  - Zero bare asserts (R4-safe under python -O).
"""

from __future__ import annotations

import copy
import fcntl
import json
import math
import os
import pathlib
import sys
import threading
from dataclasses import dataclass
from typing import Any, Callable

if __package__:
    from .vram_monitor import POST_EXIT_VRAM_CAP_MIB, finite_in_range, require
else:
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from vram_monitor import POST_EXIT_VRAM_CAP_MIB, finite_in_range, require

_FINALIZE_INPROC_LOCK = threading.Lock()


def _is_strict_bool(v: Any) -> bool:
    return isinstance(v, bool)


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


@dataclass(frozen=True)
class FinalizerSpec:
    """Immutable protocol metadata enforced during one-shot finalization."""

    arms: tuple[str, ...]
    expected_seeds: tuple[str, ...]
    expected_kill_gates: tuple[str, ...]
    expected_target_flops: int
    expected_slot_seconds: float
    param_parity_max_rel: float = 0.0005
    post_exit_vram_cap_mib: float = POST_EXIT_VRAM_CAP_MIB
    ref_arm: str = "llama"


def check_writable_output_path(path: pathlib.Path) -> None:
    """Validate output path writability BEFORE acquiring GPU or starting runs."""
    path.parent.mkdir(parents=True, exist_ok=True)
    probe = path.with_name(f"{path.name}.{os.getpid()}.write_probe")
    try:
        probe.write_text("ok\n", encoding="utf-8")
        probe.unlink()
    except OSError as exc:
        raise RuntimeError(f"Output path not writable: {path} ({exc})") from exc


def atomic_write_json(path: pathlib.Path, obj: dict[str, Any]) -> None:
    """Atomic fsync+os.replace JSON commit (never leaves truncated evidence)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    payload = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    with tmp.open("w", encoding="utf-8") as f:
        f.write(payload)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def finalize_post_exit_vram_dict(
    data: dict[str, Any],
    post_exit_vram_mib: float,
    spec: FinalizerSpec,
    evaluate_seed_fn: Callable[[dict[str, Any], float | None], dict[str, Any]],
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] | None = None,
) -> tuple[dict[str, Any], int]:
    """Strict one-shot, immutable-seed, non-empty-run-id, explicit-rc, no-promotion finalizer."""
    out = copy.deepcopy(data) if isinstance(data, dict) else {}
    raw_finalized = out.get("finalized")
    prior_status = out.get("overall_status")
    has_preexisting_terminal = (
        ("guarded_run_rc" in out and out["guarded_run_rc"] is not None)
        or ("prior_overall_status" in out and out["prior_overall_status"] is not None)
        or ("post_exit_vram_mib" in out and out["post_exit_vram_mib"] is not None)
    )
    strict_pending_unfinalized = _is_strict_bool(raw_finalized) and (raw_finalized is False)

    out["prior_overall_status"] = prior_status
    out["finalized"] = True
    out["post_exit_vram_mib"] = (
        float(post_exit_vram_mib)
        if (not isinstance(post_exit_vram_mib, bool) and isinstance(post_exit_vram_mib, (int, float)))
        else float("nan")
    )
    out["guarded_run_rc"] = int(run_rc) if _is_strict_int(run_rc) else None

    vram_ok = finite_in_range(post_exit_vram_mib, 0.0, spec.post_exit_vram_cap_mib - 1e-6)
    req_seeds = spec.expected_seeds if expected_seeds is None else expected_seeds
    seeds_arg_ok = isinstance(req_seeds, (tuple, list)) and tuple(req_seeds) == spec.expected_seeds
    rec_exp_seeds = out.get("expected_seeds")
    rec_seeds_meta_ok = isinstance(rec_exp_seeds, list) and tuple(rec_exp_seeds) == spec.expected_seeds
    run_id_ok = (
        isinstance(expected_run_id, str)
        and len(expected_run_id.strip()) > 0
        and isinstance(out.get("run_id"), str)
        and out.get("run_id") == expected_run_id
    )
    run_rc_present = _is_strict_int(run_rc)

    target_flops = out.get("target_algorithmic_flops")
    slot_s = out.get("slot_seconds")
    pc = out.get("param_counts")
    pc_ok = (
        isinstance(pc, dict)
        and all(_is_strict_int(pc.get(a)) and pc[a] > 0 for a in spec.arms)
        and all(abs(pc[a] - pc[spec.ref_arm]) / float(pc[spec.ref_arm]) <= spec.param_parity_max_rel for a in spec.arms)
    )
    meta_ok = (
        _is_strict_int(target_flops) and target_flops == spec.expected_target_flops
        and finite_in_range(slot_s, spec.expected_slot_seconds, spec.expected_slot_seconds)
        and pc_ok
        and rec_seeds_meta_ok
    )
    seeds_dict = out.get("seeds")
    seeds_present_ok = (
        isinstance(seeds_dict, dict)
        and sorted(seeds_dict.keys()) == sorted(spec.expected_seeds)
        and all(isinstance(seeds_dict[s], dict) and isinstance(seeds_dict[s].get("arms"), dict) for s in spec.expected_seeds)
    )

    all_seeds_pass = False
    prior_seed_gates_consistent = False
    if seeds_present_ok and meta_ok and seeds_arg_ok:
        all_seeds_pass = True
        prior_seed_gates_consistent = True
        any_prior_seed_failed = False
        for s in spec.expected_seeds:
            sd = seeds_dict[s]
            prior_kg = sd.get("kill_gates")
            sd["prior_kill_gates"] = copy.deepcopy(prior_kg)

            kg_pre_exit = evaluate_seed_fn(sd.get("arms", {}), None)
            kg_post_exit = evaluate_seed_fn(sd.get("arms", {}), float(post_exit_vram_mib))
            prior_kg_valid = (
                isinstance(prior_kg, dict)
                and prior_kg.get("status") in ("PASS", "FAIL")
                and isinstance(prior_kg.get("gates"), dict)
                and set(prior_kg["gates"].keys()) == set(spec.expected_kill_gates)
                and all(_is_strict_bool(prior_kg["gates"][gk]) for gk in spec.expected_kill_gates)
                and prior_kg["status"] == ("PASS" if all(prior_kg["gates"].values()) else "FAIL")
                and prior_kg == kg_pre_exit
            )
            if not prior_kg_valid:
                prior_seed_gates_consistent = False
            elif prior_kg["status"] != "PASS":
                any_prior_seed_failed = True
                if prior_status == "PENDING_POST_EXIT_VRAM_PASS":
                    prior_seed_gates_consistent = False

            sd["kill_gates"] = kg_post_exit
            if kg_post_exit["status"] != "PASS":
                all_seeds_pass = False
        if prior_status == "FAIL_SCIENTIFIC_GATES" and not any_prior_seed_failed:
            prior_seed_gates_consistent = False

    if not strict_pending_unfinalized:
        out["overall_status"] = "FAIL_ALREADY_FINALIZED_OR_INVALID_FLAG"
        return out, 1
    if has_preexisting_terminal:
        out["overall_status"] = "FAIL_PREEXISTING_TERMINAL_EVIDENCE"
        return out, 1
    if not run_rc_present:
        out["overall_status"] = "FAIL_MISSING_RUN_RC"
        return out, 1
    if not seeds_arg_ok:
        out["overall_status"] = "FAIL_INVALID_EXPECTED_SEEDS"
        return out, 1
    if not vram_ok:
        out["overall_status"] = "FAIL_POST_EXIT_VRAM_LEAK"
        return out, 1
    if not run_id_ok:
        out["overall_status"] = "FAIL_STALE_OR_MISSING_RUN_ID"
        return out, 1
    if run_rc not in (0, 2):
        out["overall_status"] = "FAIL_INCOMPLETE_OR_CRASHED"
        return out, 1
    if not (meta_ok and seeds_present_ok):
        out["overall_status"] = "FAIL_INCOMPLETE_EVIDENCE"
        return out, 1
    if not prior_seed_gates_consistent:
        out["overall_status"] = "FAIL_CONTRADICTORY_SEED_VERDICT"
        return out, 1
    if prior_status == "PENDING_POST_EXIT_VRAM_PASS" and run_rc == 0 and all_seeds_pass:
        out["overall_status"] = "PASS"
        return out, 0
    if prior_status == "FAIL_SCIENTIFIC_GATES" and run_rc == 2:
        out["overall_status"] = "FAIL"
        return out, 2
    if prior_status == "PENDING_POST_EXIT_VRAM_PASS" and not all_seeds_pass:
        out["overall_status"] = "FAIL"
        return out, 2
    out["overall_status"] = "FAIL_TERMINAL_OR_INVALID_STATE"
    return out, 1


def finalize_serialized_txn(
    read_fn: Callable[[], dict[str, Any]],
    write_fn: Callable[[dict[str, Any]], None],
    post_exit_vram_mib: float,
    spec: FinalizerSpec,
    evaluate_seed_fn: Callable[[dict[str, Any], float | None], dict[str, Any]],
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] | None = None,
) -> int:
    """In-process serialized read-validate-commit transaction (never overwrites finalized records)."""
    with _FINALIZE_INPROC_LOCK:
        data = read_fn()
        if not isinstance(data, dict):
            return 1
        if data.get("finalized") is True:
            return 1
        final_data, rc = finalize_post_exit_vram_dict(
            data,
            post_exit_vram_mib=post_exit_vram_mib,
            spec=spec,
            evaluate_seed_fn=evaluate_seed_fn,
            expected_run_id=expected_run_id,
            run_rc=run_rc,
            expected_seeds=expected_seeds,
        )
        write_fn(final_data)
        return rc


def finalize_post_exit_vram(
    json_path: pathlib.Path,
    post_exit_vram_mib: float,
    spec: FinalizerSpec,
    evaluate_seed_fn: Callable[[dict[str, Any], float | None], dict[str, Any]],
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] | None = None,
) -> int:
    """Transactionally serialized one-shot finalization (in-process lock + OS fcntl.flock)."""
    if not json_path.is_file():
        return 1
    lock_path = json_path.with_suffix(json_path.suffix + ".finalize.lock")
    lock_fd: int | None = None
    try:
        lock_fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o600)
        fcntl.flock(lock_fd, fcntl.LOCK_EX)

        def _read_disk() -> dict[str, Any]:
            return json.loads(json_path.read_text(encoding="utf-8"))

        def _write_disk(obj: dict[str, Any]) -> None:
            atomic_write_json(json_path, obj)

        try:
            return finalize_serialized_txn(
                _read_disk,
                _write_disk,
                post_exit_vram_mib=post_exit_vram_mib,
                spec=spec,
                evaluate_seed_fn=evaluate_seed_fn,
                expected_run_id=expected_run_id,
                run_rc=run_rc,
                expected_seeds=expected_seeds,
            )
        except (OSError, ValueError):
            return 1
    except OSError:
        return 1
    finally:
        if lock_fd is not None:
            try:
                fcntl.flock(lock_fd, fcntl.LOCK_UN)
            finally:
                os.close(lock_fd)
        # Clean up 0B lock file if safely unlocked (best-effort)
        try:
            if lock_path.is_file() and lock_path.stat().st_size == 0:
                lock_path.unlink()
        except OSError:
            pass
