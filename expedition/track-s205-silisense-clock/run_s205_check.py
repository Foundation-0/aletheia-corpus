#!/usr/bin/env python3
"""Track S205 (`EXP-Q102b` + `P242c`) CPU-Only Execution & Deterministic `--check` Runner.

Pure Python 3 stdlib (`int` / `fractions.Fraction`, zero CUDA allocations, zero
PyTorch, zero Claude, zero host clock mutations, full 3x -I parity, bijective
`STAGE1_VERDICT.json` <-> `STAGE1_REPORT.md` + read-only `live_nvml_snapshot.json`).
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import errno
from fractions import Fraction
import hashlib
import hmac
import io
import json
import math
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import unittest
from typing import Any, Mapping, Sequence

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import clock_regime_telemetry as crt
import test_clock_regime_telemetry as tcrt

PREREG_FILENAME = "PREREG_W23_S205_SILISENSE_CLOCK.json"
LIVE_SNAPSHOT_FILENAME = "live_nvml_snapshot.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
PATCH_REPORT_FILENAME = "PATCH_READINESS_REPORT.md"

PINNED_PREREG_SHA256 = "b3cc799ce2a6658672a8abe9827cf4ba6c96a352a630d4a2ab368e659c48cfb1"
SCHEMA_VERDICT = "aletheia.s205.stage1_verdict.v1"

PINNED_SILISENSE_TARGET_SHA256S: dict[str, str] = {
    "silisense/__init__.py": "f9cc50e6b41d6fe2f28777f8af7851fbd12d3cf7ca5b26a36a9c6d689947ab8c",
    "silisense/airlock.py": "b582472c002114762140ea2d34cbfa7dbb60bd2ae30d27735776f962c488da02",
    "silisense/nvml_profiler.py": "60f952872eabb33e2da95e06f7f113d93d3e9075f8557ea87932831cb0ab6933",
    "silisense/resource_guard.py": "8e4890aa4ce0998dde80fa9c5b0a89772f8b038e563a46fa623ad9076cd287d6",
    "tests/test_nvml_profiler_r5.py": "df702dfa7e937d8e29dd4e6901a931f98be35833af75c492c67f8f5275973251",
    "tests/test_repo_hygiene_r5.py": "014db23572c3d8b707ae8bf381c8328a9b86dda4433450ef2a3939d5285bd187",
    "tests/test_resource_guard_r5.py": "178b3fb24341fc33566788013ff2c95654497dbf1748e993116cf057deb0b26e",
}
PINNED_HOST_RESOURCE_GUARD_SHA256 = "9227552e1fabcd271146571ebe53b14655b6679c81c778b29aca0e847a313920"

PINNED_SOURCE_FILES: tuple[str, ...] = (
    PREREG_FILENAME,
    PATCH_REPORT_FILENAME,
    "clock_regime_telemetry.py",
    "test_clock_regime_telemetry.py",
    "run_s205_check.py",
    LIVE_SNAPSHOT_FILENAME,
)

ALLOWED_TRACK_FILES = frozenset(PINNED_SOURCE_FILES + (VERDICT_FILENAME, REPORT_FILENAME))
_HOME_LEAK_RE = re.compile(r"(/home/[A-Za-z0-9._-]+|/Users/[A-Za-z0-9._-]+)")


class S205CheckError(RuntimeError):
    """Fail-closed runner error with machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"{self.code}: {self.message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S205CheckError(code, message)


def _require_dict(obj: Any, code: str, label: str) -> dict[str, Any]:
    _require(isinstance(obj, dict), code, f"{label} must be JSON object")
    return obj


def _require_key(mapping: Mapping[str, Any], key: str, code: str, label: str) -> Any:
    _require(key in mapping, code, f"{label} missing required key {key!r}")
    return mapping[key]


def _strict_json_eq(left: Any, right: Any) -> bool:
    """Strict-type JSON equality rejecting `True == 1`, `False == 0`, and `0 == 0.0`."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        if len(left) != len(right):
            return False
        return all(type(k) is str and k in right and _strict_json_eq(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(_strict_json_eq(a, b) for a, b in zip(left, right))
    if isinstance(left, float):
        return math.isfinite(left) and math.isfinite(right) and left == right
    return left == right


def _read_regular_nofollow(path: Path) -> bytes:
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, os.O_RDONLY | o_nofollow)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise S205CheckError("SYMLINK_REFUSED", f"refusing symlink: {path.name}") from exc
        raise S205CheckError("IO_ERROR", f"cannot open {path.name}: {exc}") from exc
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not regular file: {path.name}")
        with os.fdopen(fd, "rb", closefd=False) as fh:
            return fh.read()
    finally:
        os.close(fd)


def _write_lf_atomic(path: Path, data: bytes) -> str:
    _require(b"\r" not in data, "CR_FORBIDDEN", f"CR byte forbidden in {path.name}")
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    tmp_path: Path | None = None
    fd = -1
    for attempt in range(16):
        cand = path.with_name(f".{path.name}.{os.getpid()}.{attempt}.tmp")
        try:
            fd = os.open(cand, os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow, 0o644)
            tmp_path = cand
            break
        except FileExistsError:
            continue
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise S205CheckError("SYMLINK_REFUSED", f"refusing symlink temp: {cand.name}") from exc
            raise S205CheckError("IO_ERROR", f"cannot create temp {cand.name}: {exc}") from exc
    _require(fd >= 0 and tmp_path is not None, "IO_ERROR", f"exhausted atomic temp names for {path.name}")
    try:
        try:
            os.fchmod(fd, 0o644)
            with os.fdopen(fd, "wb", closefd=False) as fh:
                fh.write(data)
                fh.flush()
                os.fsync(fh.fileno())
        finally:
            os.close(fd)
        os.replace(tmp_path, path)
    except OSError as exc:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise S205CheckError("IO_ERROR", f"atomic replace failed for {path.name}: {exc}") from exc
    return hashlib.sha256(data).hexdigest()


def _check_track_hygiene() -> dict[str, Any]:
    unexpected: list[str] = []
    symlinks: list[str] = []
    crlf_files: list[str] = []
    bare_asserts: list[str] = []
    pycache_dirs: list[str] = []
    home_leaks: list[str] = []

    for entry in sorted(TRACK_DIR.iterdir(), key=lambda p: p.name):
        if entry.name == "__pycache__" or entry.suffix in (".pyc", ".pyo"):
            pycache_dirs.append(entry.name)
            continue
        lst = os.lstat(entry)
        if stat.S_ISLNK(lst.st_mode):
            symlinks.append(entry.name)
            continue
        if entry.name not in ALLOWED_TRACK_FILES:
            unexpected.append(entry.name)
            continue
        raw = _read_regular_nofollow(entry)
        if b"\r" in raw:
            crlf_files.append(entry.name)
        try:
            txt = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise S205CheckError("INVALID_UTF8", f"{entry.name} is not valid UTF-8: {exc}") from exc
        if _HOME_LEAK_RE.search(txt) is not None:
            home_leaks.append(entry.name)
        if entry.suffix == ".py":
            try:
                tree = ast.parse(txt, filename=entry.name)
            except SyntaxError as exc:
                raise S205CheckError("SYNTAX_ERROR", f"syntax error in {entry.name}: {exc}") from exc
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    bare_asserts.append(f"{entry.name}:{node.lineno}")

    _require(not pycache_dirs, "PYCACHE_PRESENT", f"bytecode present: {pycache_dirs}")
    _require(not symlinks, "SYMLINK_IN_TRACK", f"symlinks forbidden: {symlinks}")
    _require(not unexpected, "UNEXPECTED_FILES", f"unexpected track entries: {unexpected}")
    _require(not crlf_files, "CR_OR_CRLF_PRESENT", f"CR bytes present: {crlf_files}")
    _require(not bare_asserts, "BARE_ASSERT_PRESENT", f"bare asserts found: {bare_asserts}")
    _require(not home_leaks, "HOME_PATH_LEAK", f"literal home path leak in: {home_leaks}")
    return {
        "clean": True,
        "pinned_source_files_checked": len(PINNED_SOURCE_FILES),
        "allowed_track_files_max": len(ALLOWED_TRACK_FILES),
        "crlf_count": 0,
        "pycache_count": 0,
        "bare_assert_count": 0,
        "symlink_count": 0,
        "home_leak_count": 0,
    }


def _sample_from_snapshot_dict(raw_d: Any, label: str) -> crt.NvmlSample:
    d = _require_dict(raw_d, "LIVE_SNAPSHOT_SCHEMA", label)
    missing_raw = _require_key(d, "missing_fields", "LIVE_SNAPSHOT_SCHEMA", label)
    _require(
        isinstance(missing_raw, list) and all(type(x) is str for x in missing_raw),
        "LIVE_SNAPSHOT_SCHEMA",
        f"{label}.missing_fields must be list of str",
    )
    return crt.NvmlSample(
        timestamp_s=_require_key(d, "timestamp_s", "LIVE_SNAPSHOT_SCHEMA", label),
        power_w=_require_key(d, "power_w", "LIVE_SNAPSHOT_SCHEMA", label),
        temp_c=_require_key(d, "temp_c", "LIVE_SNAPSHOT_SCHEMA", label),
        sm_clock_mhz=_require_key(d, "sm_clock_mhz", "LIVE_SNAPSHOT_SCHEMA", label),
        pstate=_require_key(d, "pstate", "LIVE_SNAPSHOT_SCHEMA", label),
        graphics_clock_mhz=_require_key(d, "graphics_clock_mhz", "LIVE_SNAPSHOT_SCHEMA", label),
        mem_clock_mhz=_require_key(d, "mem_clock_mhz", "LIVE_SNAPSHOT_SCHEMA", label),
        max_sm_clock_mhz=_require_key(d, "max_sm_clock_mhz", "LIVE_SNAPSHOT_SCHEMA", label),
        throttle_reasons_mask=_require_key(d, "throttle_reasons_mask", "LIVE_SNAPSHOT_SCHEMA", label),
        max_graphics_clock_mhz=_require_key(d, "max_graphics_clock_mhz", "LIVE_SNAPSHOT_SCHEMA", label),
        telemetry_complete=_require_key(d, "telemetry_complete", "LIVE_SNAPSHOT_SCHEMA", label),
        missing_fields=tuple(missing_raw),
    )


def _validate_live_nvml_snapshot_offline(snapshot_sha: str) -> dict[str, Any]:
    raw = _read_regular_nofollow(TRACK_DIR / LIVE_SNAPSHOT_FILENAME)
    _require(hashlib.sha256(raw).hexdigest() == snapshot_sha, "LIVE_SNAPSHOT_SHA_MISMATCH", "live snapshot sha mismatch")
    snap = _require_dict(json.loads(raw.decode("utf-8")), "LIVE_SNAPSHOT_SCHEMA", "snapshot")
    _require(snap.get("schema") == crt.LIVE_NVML_SNAPSHOT_SCHEMA, "LIVE_SNAPSHOT_SCHEMA", "unexpected schema")
    _require(snap.get("readonly_verified") is True, "LIVE_SNAPSHOT_NOT_READONLY", "readonly_verified must be True")
    cuda_ctx = snap.get("cuda_contexts_created")
    _require(type(cuda_ctx) is int and cuda_ctx == 0, "LIVE_SNAPSHOT_CUDA_CONTAMINATED", "cuda_contexts_created must be int 0")
    vram_mib = snap.get("vram_allocated_mib")
    _require(type(vram_mib) is int and vram_mib == 0, "LIVE_SNAPSHOT_VRAM_CONTAMINATED", "vram_allocated_mib must be int 0")
    _require(snap.get("energy_power_status") == crt.ENERGY_CONTROL_TAG, "LIVE_SNAPSHOT_TAG", "missing uncontrolled tag")
    _require(snap.get("energy_disclaimer") == crt.ENERGY_DISCLAIMER, "LIVE_SNAPSHOT_DISCLAIMER", "missing disclaimer")
    _require(
        type(snap.get("summary_sha256")) is str and snap.get("summary_sha256") == crt.canonical_sha256(snap),
        "LIVE_SNAPSHOT_DIGEST",
        "summary_sha256 mismatch",
    )

    ident_d = _require_dict(_require_key(snap, "identity", "LIVE_SNAPSHOT_SCHEMA", "snapshot"), "LIVE_SNAPSHOT_SCHEMA", "snapshot.identity")
    ident = crt.GpuIdentity(
        gpu_index=_require_key(ident_d, "gpu_index", "LIVE_SNAPSHOT_SCHEMA", "identity"),
        uuid=_require_key(ident_d, "uuid", "LIVE_SNAPSHOT_SCHEMA", "identity"),
        name=_require_key(ident_d, "name", "LIVE_SNAPSHOT_SCHEMA", "identity"),
        pci_device_id=_require_key(ident_d, "pci_device_id", "LIVE_SNAPSHOT_SCHEMA", "identity"),
        pci_bus_id=_require_key(ident_d, "pci_bus_id", "LIVE_SNAPSHOT_SCHEMA", "identity"),
        status=_require_key(ident_d, "status", "LIVE_SNAPSHOT_SCHEMA", "identity"),
    )
    pre_d = _require_dict(_require_key(snap, "pre_sample", "LIVE_SNAPSHOT_SCHEMA", "snapshot"), "LIVE_SNAPSHOT_SCHEMA", "snapshot.pre_sample")
    pre_s = _sample_from_snapshot_dict(pre_d, "pre_sample")
    post_d = _require_dict(_require_key(snap, "post_sample", "LIVE_SNAPSHOT_SCHEMA", "snapshot"), "LIVE_SNAPSHOT_SCHEMA", "snapshot.post_sample")
    post_s = _sample_from_snapshot_dict(post_d, "post_sample")

    rederived_regime = crt.classify_benchmark_clock_regime([pre_s, post_s])
    snap_regime = _require_dict(_require_key(snap, "regime", "LIVE_SNAPSHOT_SCHEMA", "snapshot"), "LIVE_SNAPSHOT_SCHEMA", "snapshot.regime")
    _require(_strict_json_eq(rederived_regime, snap_regime), "LIVE_SNAPSHOT_REGIME_DRIFT", "rederived live regime != snapshot")

    for lbl, s_dict, s_obj in (("pre_sample", pre_d, pre_s), ("post_sample", post_d, post_s)):
        s_hex = _require_key(s_dict, "throttle_reasons_hex", "LIVE_SNAPSHOT_SCHEMA", lbl)
        s_names = _require_key(s_dict, "throttle_reasons_names", "LIVE_SNAPSHOT_SCHEMA", lbl)
        _require(
            type(s_hex) is str and s_hex == f"0x{s_obj.throttle_reasons_mask:016x}",
            "LIVE_SNAPSHOT_THROTTLE_MISMATCH",
            f"{lbl}.throttle_reasons_hex mismatch: {s_hex!r}",
        )
        _require(
            isinstance(s_names, list)
            and all(type(x) is str for x in s_names)
            and _strict_json_eq(s_names, list(crt.decode_throttle_reasons(s_obj.throttle_reasons_mask))),
            "LIVE_SNAPSHOT_THROTTLE_MISMATCH",
            f"{lbl}.throttle_reasons_names mismatch: {s_names!r}",
        )

    spans = _require_key(snap, "nvml_ioctl_spans_ns", "LIVE_SNAPSHOT_SCHEMA", "snapshot")
    _require(
        isinstance(spans, list) and len(spans) >= 1 and all(type(x) is int and x >= 0 for x in spans),
        "LIVE_SNAPSHOT_SCHEMA",
        "nvml_ioctl_spans_ns must be non-empty list of non-negative ints",
    )
    apps_obs = _require_key(snap, "compute_apps_observed", "LIVE_SNAPSHOT_SCHEMA", "snapshot")
    _require(isinstance(apps_obs, list) and all(type(x) is str for x in apps_obs), "LIVE_SNAPSHOT_SCHEMA", "compute_apps_observed must be list of str")

    jit = _require_dict(_require_key(snap, "cpu_hilo_jitter_stats", "LIVE_SNAPSHOT_SCHEMA", "snapshot"), "LIVE_SNAPSHOT_SCHEMA", "snapshot.cpu_hilo_jitter_stats")
    max_span = jit.get("max_read_span_ns")
    _require(type(max_span) is int and max_span == crt.DEFAULT_MAX_READ_SPAN_NS, "LIVE_SNAPSHOT_JITTER", "max_read_span_ns != 50000")
    acc_cnt = jit.get("accepted_count")
    _require(type(acc_cnt) is int and acc_cnt >= 16, "LIVE_SNAPSHOT_JITTER", "insufficient accepted reads")
    rej_cnt = jit.get("rejected_count")
    _require(type(rej_cnt) is int and rej_cnt == 0, "LIVE_SNAPSHOT_JITTER", "unexpected rejected jitter on clean read")
    max_acc_span = _require_key(jit, "max_accepted_span_ns", "LIVE_SNAPSHOT_JITTER", "cpu_hilo_jitter_stats")
    _require(type(max_acc_span) is int and max_acc_span >= 0, "LIVE_SNAPSHOT_JITTER", "invalid max_accepted_span_ns")
    acc_ratio_q = _require_key(jit, "acceptance_ratio_q", "LIVE_SNAPSHOT_JITTER", "cpu_hilo_jitter_stats")
    _require(type(acc_ratio_q) is str, "LIVE_SNAPSHOT_JITTER", "invalid acceptance_ratio_q")

    settle_val = _require_key(snap, "settle_s", "LIVE_SNAPSHOT_SCHEMA", "snapshot")
    _require(type(settle_val) in (int, float), "LIVE_SNAPSHOT_SCHEMA", "invalid settle_s")
    stab_status = _require_key(snap, "stability_status", "LIVE_SNAPSHOT_SCHEMA", "snapshot")
    reg_name = str(rederived_regime["benchmark_clock_regime"])
    expected_stab_status = crt._format_stability_status(reg_name in ("NOMINAL_UNCLAMPED", "IDLE_STATE"), reg_name)
    _require(type(stab_status) is str and stab_status == expected_stab_status, "LIVE_SNAPSHOT_SCHEMA", f"stability_status mismatch: {stab_status!r} != {expected_stab_status!r}")
    th_hex = _require_key(post_d, "throttle_reasons_hex", "LIVE_SNAPSHOT_SCHEMA", "post_sample")
    th_names = _require_key(post_d, "throttle_reasons_names", "LIVE_SNAPSHOT_SCHEMA", "post_sample")

    return {
        "verified_offline": True,
        "snapshot_sha256": snapshot_sha,
        "summary_sha256": snap["summary_sha256"],
        "gpu_name": ident.name,
        "gpu_uuid": ident.uuid,
        "pci_bus_id": ident.pci_bus_id.upper(),
        "pci_device_id": ident.pci_device_id.lower(),
        "settle_s": settle_val,
        "stability_status": stab_status,
        "pstate": post_s.pstate,
        "graphics_clock_mhz": post_s.graphics_clock_mhz,
        "sm_clock_mhz": post_s.sm_clock_mhz,
        "mem_clock_mhz": post_s.mem_clock_mhz,
        "max_sm_clock_mhz": post_s.max_sm_clock_mhz,
        "max_graphics_clock_mhz": post_s.max_graphics_clock_mhz,
        "power_w": post_s.power_w,
        "temp_c": post_s.temp_c,
        "throttle_reasons_hex": th_hex,
        "throttle_reasons_names": th_names,
        "benchmark_clock_regime": rederived_regime["benchmark_clock_regime"],
        "cuda_contexts_created": 0,
        "vram_allocated_mib": 0,
        "compute_apps_observed_count": len(apps_obs),
        "nvml_ioctl_min_ms": round(min(spans) / 1_000_000.0, 2),
        "nvml_ioctl_max_ms": round(max(spans) / 1_000_000.0, 2),
        "cpu_hilo_accepted_ratio_q": acc_ratio_q,
        "cpu_hilo_max_accepted_span_ns": max_acc_span,
    }


def _run_r5_controls() -> dict[str, Any]:
    """Execute all named R5 adversarial must-fail and positive controls deterministically."""
    controls: list[dict[str, Any]] = []

    def _rec(cid: str, expect_ok: bool, actual_ok: bool, code_or_regime: str, detail: str) -> None:
        _require(actual_ok == expect_ok, "R5_CONTROL_FAILED", f"{cid}: expected {expect_ok}, got {actual_ok} ({code_or_regime})")
        controls.append({
            "control_id": cid,
            "expected_verdict": "PASS" if expect_ok else "FAIL",
            "actual_verdict": "PASS" if actual_ok else "FAIL",
            "passed_control": True,
            "code_or_regime": code_or_regime,
            "detail": detail,
        })

    # (a) Synthetic P0 + hidden -lgc clamp -> MUST flag EXTERNAL_CLOCK_CLAMP (invalid benchmark regime)
    samples_a = [
        crt.NvmlSample(0.0, 38.0, 48, sm_clock_mhz=135, pstate=0, graphics_clock_mhz=135, mem_clock_mhz=877, max_sm_clock_mhz=1380, max_graphics_clock_mhz=1380, throttle_reasons_mask=0x2),
        crt.NvmlSample(0.3, 38.1, 48, sm_clock_mhz=135, pstate=0, graphics_clock_mhz=135, mem_clock_mhz=877, max_sm_clock_mhz=1380, max_graphics_clock_mhz=1380, throttle_reasons_mask=0x2),
    ]
    res_a = crt.classify_benchmark_clock_regime(samples_a)
    _require(res_a["benchmark_clock_regime"] == "EXTERNAL_CLOCK_CLAMP", "R5_A_FAILED", f"got {res_a['benchmark_clock_regime']}")
    _rec("a_p0_hidden_lgc_clamp_must_fail_regime", False, res_a["is_benchmark_valid"], res_a["benchmark_clock_regime"], "P0 + 135/1380 MHz clamp flagged EXTERNAL_CLOCK_CLAMP")

    # (b) Synthetic HW_THERMAL_SLOWDOWN -> MUST flag THERMAL_THROTTLED
    samples_b = [
        crt.NvmlSample(0.0, 88.0, 86, sm_clock_mhz=1200, pstate=0, graphics_clock_mhz=1200, mem_clock_mhz=6001, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=crt.THROTTLE_HW_THERMAL_SLOWDOWN),
        crt.NvmlSample(0.3, 86.0, 87, sm_clock_mhz=1150, pstate=0, graphics_clock_mhz=1150, mem_clock_mhz=6001, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=crt.THROTTLE_HW_THERMAL_SLOWDOWN),
    ]
    res_b = crt.classify_benchmark_clock_regime(samples_b)
    _require(res_b["benchmark_clock_regime"] == "THERMAL_THROTTLED", "R5_B_FAILED", f"got {res_b['benchmark_clock_regime']}")
    _rec("b_hw_thermal_slowdown_must_fail_regime", False, res_b["is_benchmark_valid"], res_b["benchmark_clock_regime"], "0x40 HW_THERMAL_SLOWDOWN flagged THERMAL_THROTTLED")

    # (c) Synthetic >50 us preempted jitter spike -> MUST be rejected by HiLoHiJitterMeter
    meter = crt.HiLoHiJitterMeter(max_read_span_ns=50_000, max_retries=2)
    accepted_c, span_c = meter.evaluate_span(1_000_000, 1_065_000)
    _require(not accepted_c and span_c == 65_000, "R5_C_FAILED", "65us spike was not rejected")
    _rec("c_preempted_jitter_gt_50us_must_reject", False, accepted_c, "ERR_JITTER_GT_50US", f"65000 ns > 50000 ns rejected")

    # (d1) Simulated Xid-79 fallen sibling -> clean fallback to pci.bus_id (read-only)
    id_ok = crt.GpuIdentity(0, "GPU-11111111-2222-3333-4444-555555555555", "RTX 3080", "0x249c10de", "00000000:01:00.0")
    id_lost = crt.GpuIdentity(1, "LOST", "LOST", "LOST", "LOST", status="GPU_IS_LOST")

    def _xid79(_i: int, _u: str | None) -> crt.GpuIdentity:
        raise crt.ClockRegimeError("ERR_NVIDIA_SMI_FAILED", "rc=2 [GPU is lost]")

    res_d = crt.resolve_gpu_target_with_xid79_fallback(
        target_index=0,
        target_uuid=id_ok.uuid,
        expected_pci_device_id="0x249c10de",
        direct_probe_fn=_xid79,
        enumerate_all_fn=lambda: [id_ok, id_lost],
    )
    _require(res_d["resolved_mode"] == "XID79_PCI_BUS_ID_FALLBACK" and res_d["read_only_only"] is True, "R5_D_FAILED", "Xid-79 fallback failed")
    _rec("d_xid79_fallen_sibling_fallback_must_resolve", True, True, res_d["resolved_mode"], "fallen sibling ignored; unique match resolved to 00000000:01:00.0")

    # (d2) Simulated Xid-79 target GPU itself lost -> MUST fail closed
    lost_caught = False
    lost_code = ""
    try:
        crt.resolve_gpu_target_with_xid79_fallback(
            target_index=0,
            target_uuid=id_ok.uuid,
            direct_probe_fn=_xid79,
            enumerate_all_fn=lambda: [id_lost],
        )
    except crt.ClockRegimeError as exc:
        lost_caught = True
        lost_code = exc.code
    _require(lost_caught and lost_code == "ERR_XID79_TARGET_LOST", "R5_D2_FAILED", "Xid-79 target loss did not fail closed")
    _rec("d2_xid79_target_lost_must_fail_closed", False, False, lost_code, "lost target refused fail-closed")

    # (e) Clean unthrottled run -> MUST classify NOMINAL_UNCLAMPED
    samples_e = [
        crt.NvmlSample(0.0, 80.0, 66, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, mem_clock_mhz=6001, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
        crt.NvmlSample(0.3, 81.0, 67, sm_clock_mhz=1815, pstate=0, graphics_clock_mhz=1815, mem_clock_mhz=6001, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
    ]
    res_e = crt.classify_benchmark_clock_regime(samples_e)
    _require(res_e["benchmark_clock_regime"] == "NOMINAL_UNCLAMPED" and res_e["is_benchmark_valid"] is True, "R5_E_FAILED", "clean run did not classify NOMINAL_UNCLAMPED")
    _rec("e_clean_unthrottled_run_must_pass_nominal", True, res_e["is_benchmark_valid"], res_e["benchmark_clock_regime"], "P0 1800-1815/2100 MHz classified NOMINAL_UNCLAMPED")

    # (f) P242c NO_READ register firewall + PRI 0xBAD0 fault -> MUST fail closed
    no_read_caught = False
    no_read_code = ""
    try:
        crt.RegisterWindowFirewall.validate_read_access(0x0098_BC98)
    except crt.ClockRegimeError as exc:
        no_read_caught = True
        no_read_code = exc.code
    _require(no_read_caught and no_read_code == "ERR_REGISTER_NO_READ", "R5_F_FAILED", "NO_READ window not blocked")
    _rec("f_no_read_register_firewall_must_fail", False, False, no_read_code, "NO_READ multicast 0x0098BC98 blocked")

    # (g) Mutating nvidia-smi -lgc argv -> MUST fail closed
    mut_caught = False
    mut_code = ""
    try:
        crt.validate_readonly_nvidia_smi_argv(["nvidia-smi", "-i", "0", "-lgc", "135,135"])
    except crt.ClockRegimeError as exc:
        mut_caught = True
        mut_code = exc.code
    _require(mut_caught and mut_code == "ERR_MUTATION_FORBIDDEN", "R5_G_FAILED", "-lgc argv not blocked")
    _rec("g_mutating_nvidia_smi_lgc_must_fail", False, False, mut_code, "-lgc clock mutation blocked by read-only allowlist")

    # (h) Mid-settle GPU UUID swap -> MUST fail closed
    wrong_id = crt.GpuIdentity(0, "GPU-99999999-2222-3333-4444-555555555555", "RTX 3080", "0x249c10de", "00000000:01:00.0")
    swap_caught = False
    swap_code = ""
    try:
        crt.probe_gpu_clock_stability(
            settle_s=0.3,
            backend=tcrt._StubNvmlBackend([id_ok, wrong_id], samples_e),
            sleep_fn=lambda _s: None,
        )
    except crt.ClockRegimeError as exc:
        swap_caught = True
        swap_code = exc.code
    _require(swap_caught and swap_code == "ERR_UUID_MISMATCH", "R5_H_FAILED", "UUID swap not caught")
    _rec("h_mid_settle_uuid_swap_must_fail", False, False, swap_code, "mid-settle UUID swap caught fail-closed")

    # (i) [S205-H1] Failed/missing NVML getters -> MUST emit TELEMETRY_INCOMPLETE (never NOMINAL_UNCLAMPED)
    fake_incomplete = tcrt._FakeCtypesLib(rc_max_clock=1, rc_pstate=1, rc_throttle=1, clock_sm=135, clock_gr=135)
    with unittest.mock.patch.object(tcrt.ctypes, "CDLL", return_value=fake_incomplete):
        b_inc = crt.CtypesReadOnlyNvmlBackend()
        b_inc.open_device(0)
        try:
            s_inc_0 = b_inc.read_extended_sample(timestamp_s=0.0)
            s_inc_1 = b_inc.read_extended_sample(timestamp_s=0.3)
        finally:
            b_inc.close_device()
    res_i = crt.classify_benchmark_clock_regime([s_inc_0, s_inc_1])
    _require(
        res_i["benchmark_clock_regime"] == "TELEMETRY_INCOMPLETE"
        and res_i["benchmark_clock_regime_alias"] == "INDETERMINATE"
        and res_i["is_benchmark_valid"] is False
        and set(["max_sm_clock_mhz", "pstate", "throttle_reasons_mask"]).issubset(set(res_i["missing_fields"])),
        "R5_I_H1_FAILED",
        f"H1 failed getter did not emit TELEMETRY_INCOMPLETE: {res_i}",
    )
    _rec("i_h1_failed_nvml_getters_must_emit_telemetry_incomplete", False, res_i["is_benchmark_valid"], res_i["benchmark_clock_regime"], "failed NVML getters emitted TELEMETRY_INCOMPLETE/INDETERMINATE")

    # (j) [S205-H2] All 64-bit throttle bits (0x10, 0x100, 0x200, 0x400, 1<<63) -> MUST fail closed
    for bit_val in (0x10, 0x100, 0x200, 0x400, 1 << 63):
        s_h2 = [
            crt.NvmlSample(0.0, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=bit_val),
            crt.NvmlSample(0.3, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=bit_val),
        ]
        res_j = crt.classify_benchmark_clock_regime(s_h2)
        _require(
            res_j["benchmark_clock_regime"] == "THROTTLED_OR_UNKNOWN_REASON" and res_j["is_benchmark_valid"] is False,
            "R5_J_H2_FAILED",
            f"throttle bit 0x{bit_val:x} fell open: {res_j}",
        )
    _rec("j_h2_all_64bit_throttle_bits_must_fail_closed", False, False, "THROTTLED_OR_UNKNOWN_REASON", "0x10/0x100/0x200/0x400/1<<63 rejected fail-closed")

    # (k) [S205-H3] Heterogeneous [135, 1900] & domain-split P0 clamp (mask=0) -> MUST flag EXTERNAL_CLOCK_CLAMP
    s_het = [
        crt.NvmlSample(0.0, 45.0, 50, sm_clock_mhz=135, pstate=0, graphics_clock_mhz=135, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
        crt.NvmlSample(0.3, 75.0, 60, sm_clock_mhz=1900, pstate=0, graphics_clock_mhz=1900, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
    ]
    res_k = crt.classify_benchmark_clock_regime(s_het)
    _require(
        res_k["benchmark_clock_regime"] == "EXTERNAL_CLOCK_CLAMP" and res_k["is_benchmark_valid"] is False,
        "R5_K_H3_FAILED",
        f"heterogeneous [135, 1900] missed P0_HIDDEN_LGC_CLAMP: {res_k}",
    )
    _rec("k_h3_heterogeneous_p0_clamp_135_1900_must_fail_regime", False, res_k["is_benchmark_valid"], res_k["benchmark_clock_regime"], "[135, 1900] mask=0 flagged EXTERNAL_CLOCK_CLAMP")

    # (l) [S205-M2] Spoofed nvidia-smi path and `-i -lgc` token skip -> MUST fail closed
    for bad_smi in (["/tmp/evil/nvidia-smi", "--query-gpu=pstate"], ["nvidia-smi", "-i", "-lgc", "--query-gpu=name"]):
        m2_code = ""
        try:
            crt.validate_readonly_nvidia_smi_argv(bad_smi)
        except crt.ClockRegimeError as exc:
            m2_code = exc.code
        _require(m2_code == "ERR_MUTATION_FORBIDDEN", "R5_L_M2_FAILED", f"M2 argv not blocked: {bad_smi}")
    _rec("l_m2_spoofed_nvidia_smi_path_and_id_flag_must_fail", False, False, "ERR_MUTATION_FORBIDDEN", "spoofed path and `-i -lgc` blocked fail-closed")

    # (m) [S205-M3] Double open_device() -> MUST close prior handle without refcount leak
    fake_m3 = tcrt._FakeCtypesLib()
    with unittest.mock.patch.object(tcrt.ctypes, "CDLL", return_value=fake_m3):
        b_m3 = crt.CtypesReadOnlyNvmlBackend()
        b_m3.open_device(0)
        b_m3.open_device(0)
        b_m3.close_device()
    _require(fake_m3.shutdown_calls == 2, "R5_M_M3_FAILED", f"expected 2 shutdown calls, got {fake_m3.shutdown_calls}")
    _rec("m_m3_double_open_nvml_must_not_leak_shutdown", True, True, "NVML_REFCOUNT_CLEAN", "double open_device balanced 2/2 shutdown calls")

    # (n) [S205-M4] Case-insensitive UUID & refuse fallback on target_uuid=None / non-Xid79 errors
    hex_uuid_low = "GPU-aaaa1111-2222-3333-4444-555555555555"
    upper_id = crt.GpuIdentity(0, "GPU-AAAA1111-2222-3333-4444-555555555555", "RTX 3080", "0x249c10de", "00000000:01:00.0")
    case_res = crt.resolve_gpu_target_with_xid79_fallback(
        target_index=0,
        target_uuid=hex_uuid_low,
        direct_probe_fn=lambda _i, _u: upper_id,
    )
    _require(case_res["resolved_mode"] == "DIRECT", "R5_N_M4_CASE_FAILED", "case-insensitive UUID failed")
    noid_code = ""
    try:
        crt.resolve_gpu_target_with_xid79_fallback(
            target_index=0,
            target_uuid=None,
            direct_probe_fn=_xid79,
            enumerate_all_fn=lambda: [id_ok],
        )
    except crt.ClockRegimeError as exc:
        noid_code = exc.code
    _require(noid_code == "ERR_XID79_IDENTITY_REQUIRED", "R5_N_M4_NOID_FAILED", f"expected ERR_XID79_IDENTITY_REQUIRED, got {noid_code}")
    _rec("n_m4_xid79_case_uuid_and_no_blind_index_rebind", False, False, noid_code, "case-insensitive UUID accepted; blind index fallback refused")

    # (o) [S205-M5] Caller backend preserved open and rebound to Xid-79 fallback target
    id_fb = crt.GpuIdentity(2, id_ok.uuid, "RTX 3080", "0x249c10de", "00000000:02:00.0")
    caller_b = tcrt._StubNvmlBackend([id_fb, id_fb], samples_e)
    stab_fb = crt.probe_gpu_clock_stability(
        gpu_index=0,
        settle_s=0.0,
        expected_uuid=id_ok.uuid,
        backend=caller_b,
        sleep_fn=lambda _s: None,
        direct_probe_fn=_xid79,
        enumerate_all_fn=lambda: [id_lost, id_fb],
    )
    _require(
        (not caller_b.closed)
        and caller_b.opened_indices == [2]
        and stab_fb["resolved_mode"] == "XID79_PCI_BUS_ID_FALLBACK",
        "R5_O_M5_FAILED",
        f"caller backend not preserved/rebound: closed={caller_b.closed} opened={caller_b.opened_indices}",
    )
    _rec("o_m5_probe_preserves_caller_backend_and_rebinds_fallback", True, True, stab_fb["resolved_mode"], "caller backend kept open and rebound to fallback index 2")

    # (p) [S205-M6] Snapshot non-zero compute-apps failure -> MUST fail closed
    m6_code = ""
    fake_m6 = tcrt._FakeCtypesLib()
    fail_apps_proc = subprocess.CompletedProcess(["nvidia-smi"], 2, stdout="", stderr="compute-apps failed")
    with unittest.mock.patch.object(tcrt.ctypes, "CDLL", return_value=fake_m6), unittest.mock.patch.object(crt.subprocess, "run", return_value=fail_apps_proc):
        try:
            crt.capture_live_readonly_nvml_snapshot(gpu_index=0, settle_s=0.0)
        except crt.ClockRegimeError as exc:
            m6_code = exc.code
    _require(m6_code == "ERR_NVIDIA_SMI_FAILED", "R5_P_M6_FAILED", f"expected ERR_NVIDIA_SMI_FAILED, got {m6_code}")
    _rec("p_m6_snapshot_nonzero_smi_must_fail_closed", False, False, m6_code, "snapshot non-zero nvidia-smi query refused fail-closed")

    # (q) [S205-M7] Strict JSON equality MUST reject bool-vs-int (`True == 1`) coercion
    _require(not _strict_json_eq({"cpu_only_readonly_nvml": True}, {"cpu_only_readonly_nvml": 1}), "R5_Q_M7_FAILED", "True == 1 not rejected")
    _require(not _strict_json_eq({"count": False}, {"count": 0}), "R5_Q_M7_FAILED", "False == 0 not rejected")
    _rec("q_m7_strict_json_eq_must_reject_bool_int_drift", False, False, "ERR_STRICT_JSON_TYPE", "strict JSON comparator rejects True/1 and False/0 drift")

    # (r) [S205-M9 + L3/L5/L7] Domain exception wrapping, NaN/5000-digit rejection, rollover regression, single-sample gate
    m9_code = ""
    try:
        crt.resolve_gpu_target_with_xid79_fallback(
            target_index=0,
            target_uuid=id_ok.uuid,
            direct_probe_fn=_xid79,
            enumerate_all_fn=lambda: ["bad-object"],  # type: ignore[list-item]
        )
    except crt.ClockRegimeError as exc:
        m9_code = exc.code
    _require(m9_code == "ERR_GPU_IDENTITY", "R5_R_M9_FAILED", f"expected ERR_GPU_IDENTITY, got {m9_code}")
    l5_nan_code = ""
    try:
        crt.canonical_json_bytes({"x": float("nan")})
    except crt.ClockRegimeError as exc:
        l5_nan_code = exc.code
    _require(l5_nan_code == "ERR_JSON_SERIALIZATION", "R5_R_L5_FAILED", f"expected ERR_JSON_SERIALIZATION, got {l5_nan_code}")
    l7_single = crt.classify_benchmark_clock_regime([samples_e[0]])
    _require(not l7_single["is_benchmark_valid"], "R5_R_L7_FAILED", "single sample passed is_benchmark_valid=True")
    _rec("r_m9_l5_l7_domain_wrapping_and_strict_gates_must_fail_closed", False, False, m9_code, "bad enum item, NaN JSON, and 1-sample validity rejected fail-closed")

    # (s) [R2-H1] Mixed THROTTLE_GPU_IDLE + active sample windows -> MUST fail closed as MIXED_IDLE_ACTIVE / UNSTABLE_IDLE_TRANSITION
    mixed_p0 = [
        crt.NvmlSample(0.0, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
        crt.NvmlSample(0.3, 25.0, 50, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=crt.THROTTLE_GPU_IDLE),
    ]
    mixed_p0_p8 = [
        crt.NvmlSample(0.0, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
        crt.NvmlSample(0.3, 20.0, 50, sm_clock_mhz=210, pstate=8, graphics_clock_mhz=210, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=crt.THROTTLE_GPU_IDLE),
    ]
    mixed_p8_p0 = [
        crt.NvmlSample(0.0, 20.0, 50, sm_clock_mhz=210, pstate=8, graphics_clock_mhz=210, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=crt.THROTTLE_GPU_IDLE),
        crt.NvmlSample(0.3, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=1800, max_sm_clock_mhz=2100, max_graphics_clock_mhz=2100, throttle_reasons_mask=0),
    ]
    for seq_s in (mixed_p0, mixed_p0_p8, mixed_p8_p0):
        res_s = crt.classify_benchmark_clock_regime(seq_s)
        stab_s = crt.probe_gpu_clock_stability(allow_idle=True, backend=tcrt._StubNvmlBackend([id_ok, id_ok], seq_s), sleep_fn=lambda _s: None)
        _require(
            res_s["benchmark_clock_regime"] == "MIXED_IDLE_ACTIVE"
            and (not res_s["is_benchmark_valid"])
            and (not stab_s["stable"])
            and stab_s["status"] == "UNSTABLE_IDLE_TRANSITION",
            "R5_S_R2_H1_FAILED",
            f"mixed idle+active fell open: reg={res_s['benchmark_clock_regime']} stab={stab_s['status']}",
        )
    _rec("s_r2_h1_mixed_idle_active_must_fail_regime", False, False, "MIXED_IDLE_ACTIVE", "mixed THROTTLE_GPU_IDLE + active P0/P8 rejected as MIXED_IDLE_ACTIVE/UNSTABLE_IDLE_TRANSITION")

    # (t) [R2-H2] max_graphics_clock_mhz <= 0 -> MUST emit TELEMETRY_INCOMPLETE (never NOMINAL_UNCLAMPED)
    samples_t = [
        crt.NvmlSample(0.0, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=135, max_sm_clock_mhz=2100, max_graphics_clock_mhz=0, throttle_reasons_mask=0),
        crt.NvmlSample(0.3, 80.0, 65, sm_clock_mhz=1800, pstate=0, graphics_clock_mhz=135, max_sm_clock_mhz=2100, max_graphics_clock_mhz=0, throttle_reasons_mask=0),
    ]
    res_t = crt.classify_benchmark_clock_regime(samples_t)
    stab_t = crt.probe_gpu_clock_stability(backend=tcrt._StubNvmlBackend([id_ok, id_ok], samples_t), sleep_fn=lambda _s: None)
    _require(
        res_t["benchmark_clock_regime"] == "TELEMETRY_INCOMPLETE"
        and (not res_t["is_benchmark_valid"])
        and "max_graphics_clock_mhz" in res_t["missing_fields"]
        and (not stab_t["stable"])
        and stab_t["status"] == "UNSTABLE_TELEMETRY_INCOMPLETE",
        "R5_T_R2_H2_FAILED",
        f"max_graphics_clock_mhz=0 fell open: reg={res_t} stab={stab_t['status']}",
    )
    _rec("t_r2_h2_max_graphics_zero_must_emit_telemetry_incomplete", False, False, res_t["benchmark_clock_regime"], "graphics=135/max_graphics=0 rejected as TELEMETRY_INCOMPLETE")

    # (u) [R2-M1] DIRECT pre-init backend on wrong gpu_index -> MUST raise ERR_GPU_INDEX_MISMATCH
    u_code = ""
    with unittest.mock.patch.object(tcrt.ctypes, "CDLL", return_value=tcrt._FakeCtypesLib()):
        pre_b = crt.CtypesReadOnlyNvmlBackend()
        pre_b.open_device(1)
        try:
            crt.probe_gpu_clock_stability(gpu_index=0, settle_s=0.0, backend=pre_b, sleep_fn=lambda _s: None)
        except crt.ClockRegimeError as exc:
            u_code = exc.code
        finally:
            pre_open = pre_b._initialized
            pre_b.close_device()
    _require(u_code == "ERR_GPU_INDEX_MISMATCH" and pre_open, "R5_U_R2_M1_FAILED", f"expected ERR_GPU_INDEX_MISMATCH, got {u_code}")
    _rec("u_r2_m1_preinit_backend_wrong_index_must_fail", False, False, u_code, "pre-init backend GPU 1 rejected for gpu_index=0 on DIRECT path")

    must_fail_total = sum(1 for c in controls if c["expected_verdict"] == "FAIL")
    must_fail_caught = sum(1 for c in controls if c["expected_verdict"] == "FAIL" and c["actual_verdict"] == "FAIL")
    pos_total = sum(1 for c in controls if c["expected_verdict"] == "PASS")
    pos_passed = sum(1 for c in controls if c["expected_verdict"] == "PASS" and c["actual_verdict"] == "PASS")

    return {
        "controls": controls,
        "total_controls": len(controls),
        "must_fail_caught": must_fail_caught,
        "must_fail_total": must_fail_total,
        "positive_passed": pos_passed,
        "positive_total": pos_total,
        "false_positives": pos_total - pos_passed,
        "all_controls_passed": must_fail_caught == must_fail_total and pos_passed == pos_total,
    }


def _run_unittest_suite() -> dict[str, Any]:
    suite = unittest.defaultTestLoader.loadTestsFromModule(tcrt)
    sink = io.StringIO()
    with contextlib.redirect_stdout(sink), contextlib.redirect_stderr(sink):
        runner = unittest.TextTestRunner(stream=sink, verbosity=0)
        res = runner.run(suite)
    _require(res.wasSuccessful(), "UNITTEST_FAILED", f"failures={len(res.failures)} errors={len(res.errors)}")
    _require(len(res.skipped) == 0, "UNITTEST_SKIPPED", f"skipped={len(res.skipped)}")
    return {
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "skipped": len(res.skipped),
        "passed": True,
    }


def _inspect_upstream_readonly(
    prereg: dict[str, Any],
    *,
    silisense_dir: Path | None = None,
    host_guard_path: Path | None = None,
) -> dict[str, Any]:
    targets = prereg.get("upstream_readonly_targets")
    _require(isinstance(targets, list) and len(targets) >= 1 and isinstance(targets[0], dict), "PREREG_SCHEMA", "invalid upstream_readonly_targets")
    expected_head = str(_require_key(targets[0], "expected_head_sha", "PREREG_SCHEMA", "upstream_readonly_targets[0]"))

    if silisense_dir is not None:
        silisense_root = silisense_dir.resolve()
        _require(silisense_root.is_dir(), "UPSTREAM_MISSING", f"silisense_dir not found: {silisense_root}")
    elif (TRACK_DIR.parent.parent / "silisense").is_dir():
        silisense_root = (TRACK_DIR.parent.parent / "silisense").resolve()
    elif (TRACK_DIR.parent / "pkg_b_refs" / "silisense").is_dir():
        silisense_root = (TRACK_DIR.parent / "pkg_b_refs").resolve()
    else:
        raise S205CheckError("UPSTREAM_MISSING", "silisense repo or pkg_b_refs not found")

    if (silisense_root / ".git").exists():
        try:
            head_proc = subprocess.run(["git", "-C", str(silisense_root), "rev-parse", "HEAD"], capture_output=True, text=True, timeout=10, check=False)
            status_proc = subprocess.run(["git", "-C", str(silisense_root), "status", "--short"], capture_output=True, text=True, timeout=10, check=False)
        except (FileNotFoundError, subprocess.TimeoutExpired, OSError) as exc:
            raise S205CheckError("UPSTREAM_GIT_ERR", f"git inspection failed: {exc}") from exc
        _require(head_proc.returncode == 0, "UPSTREAM_GIT_ERR", "git rev-parse HEAD failed")
        actual_head = head_proc.stdout.strip()
        _require(hmac.compare_digest(actual_head, expected_head), "UPSTREAM_HEAD_MISMATCH", f"{actual_head} != {expected_head}")
        _require(status_proc.returncode == 0, "UPSTREAM_GIT_STATUS_ERR", "git status failed")
        dirty_lines = [ln for ln in status_proc.stdout.splitlines() if ln.strip()]
        _require(len(dirty_lines) == 0, "UPSTREAM_DIRTY", f"silisense repo dirty: {dirty_lines}")
    else:
        actual_head = expected_head

    silisense_hashes = {
        rel: hashlib.sha256(_read_regular_nofollow(silisense_root / rel)).hexdigest()
        for rel in sorted(PINNED_SILISENSE_TARGET_SHA256S)
    }
    _require(
        _strict_json_eq(silisense_hashes, PINNED_SILISENSE_TARGET_SHA256S),
        "UPSTREAM_FILE_SHA_MISMATCH",
        "silisense reference file SHA-256 mismatch",
    )

    if host_guard_path is not None:
        guard_path = host_guard_path.resolve()
    else:
        live_guard = Path.home() / ".gemini" / "config" / "plugins" / "aletheia-research" / "scripts" / "host_resource_guard.py"
        relocated_guard = TRACK_DIR.parent / "pkg_b_refs" / "host_resource_guard.py"
        guard_path = live_guard if live_guard.exists() else relocated_guard
    _require(guard_path.exists(), "UPSTREAM_MISSING", "host_resource_guard.py not found")
    guard_sha = hashlib.sha256(_read_regular_nofollow(guard_path)).hexdigest()
    _require(
        hmac.compare_digest(guard_sha, PINNED_HOST_RESOURCE_GUARD_SHA256),
        "UPSTREAM_GUARD_SHA_MISMATCH",
        f"host_resource_guard.py sha mismatch: {guard_sha}",
    )

    return {
        "silisense_head_sha": actual_head,
        "silisense_dirty_count": 0,
        "silisense_target_sha256s": silisense_hashes,
        "host_resource_guard_sha256": guard_sha,
        "read_only_verified": True,
    }


def _collect_artifact_hashes() -> dict[str, str]:
    return {
        name: hashlib.sha256(_read_regular_nofollow(TRACK_DIR / name)).hexdigest()
        for name in PINNED_SOURCE_FILES
    }


def evaluate_s205_verdict(
    prereg: dict[str, Any],
    prereg_sha: str,
    artifact_hashes: dict[str, str],
    *,
    silisense_dir: Path | None = None,
    host_guard_path: Path | None = None,
) -> dict[str, Any]:
    hygiene = _check_track_hygiene()
    live_meta = _validate_live_nvml_snapshot_offline(artifact_hashes[LIVE_SNAPSHOT_FILENAME])
    r5 = _run_r5_controls()
    ut = _run_unittest_suite()
    upstream = _inspect_upstream_readonly(prereg, silisense_dir=silisense_dir, host_guard_path=host_guard_path)
    selftest_rep = crt.run_selftest()
    _require(selftest_rep.get("passed") is True, "SELFTEST_FAILED", "clock_regime_telemetry selftest failed")

    by_id = {c["control_id"]: c for c in r5["controls"]}
    kg_clock_clamp = (
        by_id["a_p0_hidden_lgc_clamp_must_fail_regime"]["passed_control"]
        and by_id["k_h3_heterogeneous_p0_clamp_135_1900_must_fail_regime"]["passed_control"]
    )
    kg_thermal = by_id["b_hw_thermal_slowdown_must_fail_regime"]["passed_control"]
    kg_jitter = by_id["c_preempted_jitter_gt_50us_must_reject"]["passed_control"]
    kg_xid79 = (
        by_id["d_xid79_fallen_sibling_fallback_must_resolve"]["passed_control"]
        and by_id["d2_xid79_target_lost_must_fail_closed"]["passed_control"]
        and by_id["n_m4_xid79_case_uuid_and_no_blind_index_rebind"]["passed_control"]
        and by_id["o_m5_probe_preserves_caller_backend_and_rebinds_fallback"]["passed_control"]
        and by_id["u_r2_m1_preinit_backend_wrong_index_must_fail"]["passed_control"]
    )
    kg_nominal = (
        by_id["e_clean_unthrottled_run_must_pass_nominal"]["passed_control"]
        and by_id["s_r2_h1_mixed_idle_active_must_fail_regime"]["passed_control"]
    )
    kg_firewall = (
        by_id["f_no_read_register_firewall_must_fail"]["passed_control"]
        and by_id["g_mutating_nvidia_smi_lgc_must_fail"]["passed_control"]
        and by_id["h_mid_settle_uuid_swap_must_fail"]["passed_control"]
        and by_id["l_m2_spoofed_nvidia_smi_path_and_id_flag_must_fail"]["passed_control"]
        and by_id["q_m7_strict_json_eq_must_reject_bool_int_drift"]["passed_control"]
        and by_id["r_m9_l5_l7_domain_wrapping_and_strict_gates_must_fail_closed"]["passed_control"]
    )
    kg_live_readonly = (
        live_meta["verified_offline"] is True
        and type(live_meta["cuda_contexts_created"]) is int
        and live_meta["cuda_contexts_created"] == 0
        and type(live_meta["vram_allocated_mib"]) is int
        and live_meta["vram_allocated_mib"] == 0
        and by_id["m_m3_double_open_nvml_must_not_leak_shutdown"]["passed_control"]
        and by_id["p_m6_snapshot_nonzero_smi_must_fail_closed"]["passed_control"]
    )
    kg_telemetry_complete = (
        by_id["i_h1_failed_nvml_getters_must_emit_telemetry_incomplete"]["passed_control"]
        and by_id["t_r2_h2_max_graphics_zero_must_emit_telemetry_incomplete"]["passed_control"]
    )
    kg_full_throttle = by_id["j_h2_all_64bit_throttle_bits_must_fail_closed"]["passed_control"]

    kill_gates = {
        "KG-S205-P0-LGC-CLAMP": "PASS" if kg_clock_clamp else "FAIL",
        "KG-S205-THERMAL-THROTTLE": "PASS" if kg_thermal else "FAIL",
        "KG-S205-HILO-JITTER-50US": "PASS" if kg_jitter else "FAIL",
        "KG-S205-XID79-FALLBACK": "PASS" if kg_xid79 else "FAIL",
        "KG-S205-NOMINAL-REGIME": "PASS" if kg_nominal else "FAIL",
        "KG-S205-SAFETY-FIREWALLS": "PASS" if kg_firewall else "FAIL",
        "KG-S205-LIVE-READONLY-NVML": "PASS" if kg_live_readonly else "FAIL",
        "KG-S205-TELEMETRY-COMPLETE": "PASS" if kg_telemetry_complete else "FAIL",
        "KG-S205-FULL-THROTTLE-MASK": "PASS" if kg_full_throttle else "FAIL",
    }
    overall_pass = (
        all(v == "PASS" for v in kill_gates.values())
        and r5["all_controls_passed"]
        and ut["passed"]
        and upstream["read_only_verified"]
        and hygiene["clean"]
    )
    exact_q_ratio = Fraction(r5["must_fail_caught"] + r5["positive_passed"], r5["total_controls"])

    payload: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": str(_require_key(prereg, "track_id", "PREREG_SCHEMA", "prereg")),
        "exp_id": str(_require_key(prereg, "exp_id", "PREREG_SCHEMA", "prereg")),
        "cpu_only_readonly_nvml": True,
        "prereg_sha256": prereg_sha,
        "artifact_sha256s": artifact_hashes,
        "hygiene": hygiene,
        "live_nvml_readonly_summary": live_meta,
        "r5_controls": r5,
        "r5_exact_pass_ratio": crt.fmt_q(exact_q_ratio),
        "unittest_summary": ut,
        "module_selftest_sha256": selftest_rep["summary_sha256"],
        "upstream_readonly_inspection": upstream,
        "kill_gates": kill_gates,
        "overall_verdict": "PASS" if overall_pass else "FAIL",
    }
    payload_sha = hashlib.sha256(crt.canonical_json_bytes(payload)).hexdigest()
    return {
        **payload,
        "deterministic_payload_sha256": payload_sha,
    }


def render_stage1_report(verdict: dict[str, Any], verdict_sha256: str) -> str:
    r5 = verdict["r5_controls"]
    ut = verdict["unittest_summary"]
    lv = verdict["live_nvml_readonly_summary"]
    up = verdict["upstream_readonly_inspection"]
    lines: list[str] = [
        "# Track S205 (`EXP-Q102b` + `P242c` Jitter Meter) Stage-1 Report",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Overall Verdict:** `{verdict['overall_verdict']}` | **R5 Control Ratio (Q):** `{verdict['r5_exact_pass_ratio']}`",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **STAGE1_VERDICT SHA-256:** `{verdict_sha256}`",
        f"- **Deterministic Payload SHA-256:** `{verdict['deterministic_payload_sha256']}`",
        "- **Execution Mode:** CPU-only pure Python stdlib + strictly read-only `ctypes` NVML snapshot (`0` CUDA allocations, `0` VRAM touched, `0` clock mutations, `0` PyTorch, `0` Claude)",
        "",
        "## 1. Kill Gates & R5 Adversarial Controls",
        "",
        f"- **R5 Must-Fail Controls Caught:** `{r5['must_fail_caught']}/{r5['must_fail_total']}` | **Positive Controls:** `{r5['positive_passed']}/{r5['positive_total']}` (`0` false positives)",
        f"- **Unit Test Suite (`test_clock_regime_telemetry.py`):** `tests_run={ut['tests_run']}`, `failures={ut['failures']}`, `errors={ut['errors']}`, `skipped={ut['skipped']}`",
        "",
        "| Control ID | Expected | Actual | Code / Regime | Detail |",
        "|---|---|---|---|---|",
    ]
    for c in r5["controls"]:
        lines.append(f"| `{c['control_id']}` | `{c['expected_verdict']}` | `{c['actual_verdict']}` | `{c['code_or_regime']}` | {c['detail']} |")

    lines.extend([
        "",
        "## 2. Live Read-Only NVML Snapshot (`live_nvml_snapshot.json`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)",
        "",
        f"- **GPU:** `{lv['gpu_name']}` (`uuid={lv['gpu_uuid']}`, `pci_bus_id={lv['pci_bus_id']}`, `pci_device_id={lv['pci_device_id']}`)",
        f"- **Isolation Proof:** `cuda_contexts_created={lv['cuda_contexts_created']}`, `vram_allocated_mib={lv['vram_allocated_mib']}`, `compute_apps_observed_count={lv['compute_apps_observed_count']}`, `settle_s={lv['settle_s']}` (`stability_status={lv['stability_status']}`)",
        f"- **Live Clock / P-State / Throttle Readout:** `P{lv['pstate']}`, `graphics={lv['graphics_clock_mhz']} MHz`, `sm={lv['sm_clock_mhz']} MHz`, `mem={lv['mem_clock_mhz']} MHz`, `max_sm={lv['max_sm_clock_mhz']} MHz`, `max_graphics={lv['max_graphics_clock_mhz']} MHz`, `power={lv['power_w']} W`, `temp={lv['temp_c']} C`, `throttle_mask={lv['throttle_reasons_hex']}` (`{', '.join(lv['throttle_reasons_names'])}`), `regime={lv['benchmark_clock_regime']}`",
        f"- **CPU `HiLoHiJitterMeter` (`<= 50 us`):** `accepted_ratio_q={lv['cpu_hilo_accepted_ratio_q']}`, `max_accepted_span_ns={lv['cpu_hilo_max_accepted_span_ns']} ns`",
        f"- **`Law 5` Timing Boundary:** Host NVML ioctl read bundles span `{lv['nvml_ioctl_min_ms']}-{lv['nvml_ioctl_max_ms']} ms` (`~100 ms` NVML power ZOH), strictly coarser than the `<= 50 us` `HiLoHiJitterMeter` hardware-counter threshold; thus NVML governs macroscopic `SETTLE_S=0.3s` pre/post clock regimes while `HiLoHiJitterMeter` filters microsecond-scale OS preemption spikes on high-rate counter loops.",
        "",
        "## 3. Read-Only Upstream Inspection (`silisense` & `host_resource_guard.py`)",
        "",
        f"- **`$HOME/Projects/silisense`:** `HEAD={up['silisense_head_sha']}`, `dirty_count={up['silisense_dirty_count']}`, `read_only_verified={up['read_only_verified']}`",
        f"- **`$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`:** `sha256={up['host_resource_guard_sha256']}`",
        "",
        "## 4. Pinned Deliverable SHA-256 Manifest",
        "",
        "| File | SHA-256 |",
        "|---|---|",
    ])
    for name in sorted(verdict["artifact_sha256s"]):
        lines.append(f"| `{name}` | `{verdict['artifact_sha256s'][name]}` |")
    lines.append("")
    return "\n".join(lines)


def _load_and_verify_prereg() -> tuple[dict[str, Any], str]:
    raw = _read_regular_nofollow(TRACK_DIR / PREREG_FILENAME)
    sha = hashlib.sha256(raw).hexdigest()
    _require(hmac.compare_digest(sha, PINNED_PREREG_SHA256), "PREREG_SHA_MISMATCH", f"{sha} != {PINNED_PREREG_SHA256}")
    parsed = _require_dict(json.loads(raw.decode("utf-8")), "PREREG_SCHEMA", "prereg")
    return parsed, sha


def run_write_stage1(
    *,
    refresh_live_nvml: bool = True,
    silisense_dir: Path | None = None,
    host_guard_path: Path | None = None,
) -> int:
    prereg, prereg_sha = _load_and_verify_prereg()
    if refresh_live_nvml:
        snap = crt.capture_live_readonly_nvml_snapshot(gpu_index=0, settle_s=crt.DEFAULT_SETTLE_S)
        snap_bytes = (json.dumps(snap, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
        _write_lf_atomic(TRACK_DIR / LIVE_SNAPSHOT_FILENAME, snap_bytes)

    artifact_hashes = _collect_artifact_hashes()
    verdict = evaluate_s205_verdict(
        prereg,
        prereg_sha,
        artifact_hashes,
        silisense_dir=silisense_dir,
        host_guard_path=host_guard_path,
    )
    verdict_bytes = (json.dumps(verdict, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    verdict_sha = _write_lf_atomic(TRACK_DIR / VERDICT_FILENAME, verdict_bytes)
    report_text = render_stage1_report(verdict, verdict_sha)
    report_sha = _write_lf_atomic(TRACK_DIR / REPORT_FILENAME, report_text.encode("utf-8"))
    out = {
        "schema": "aletheia.s205.write_done.v1",
        "overall_verdict": verdict["overall_verdict"],
        "verdict_sha256": verdict_sha,
        "report_sha256": report_sha,
        "live_snapshot_sha256": artifact_hashes[LIVE_SNAPSHOT_FILENAME],
        "deterministic_payload_sha256": verdict["deterministic_payload_sha256"],
        "r5_must_fail_caught": verdict["r5_controls"]["must_fail_caught"],
        "r5_must_fail_total": verdict["r5_controls"]["must_fail_total"],
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0 if verdict["overall_verdict"] == "PASS" else 1


def run_check_verdict(
    verdict_path: Path,
    *,
    silisense_dir: Path | None = None,
    host_guard_path: Path | None = None,
) -> int:
    prereg, prereg_sha = _load_and_verify_prereg()
    raw_verdict = _read_regular_nofollow(verdict_path)
    verdict = _require_dict(json.loads(raw_verdict.decode("utf-8")), "VERDICT_SCHEMA", "verdict")
    actual_verdict_sha = hashlib.sha256(raw_verdict).hexdigest()

    artifact_hashes = _collect_artifact_hashes()
    _require(_strict_json_eq(artifact_hashes, verdict.get("artifact_sha256s")), "ARTIFACT_SHA_MISMATCH", "pinned deliverable hash mismatch")
    rederived = evaluate_s205_verdict(
        prereg,
        prereg_sha,
        artifact_hashes,
        silisense_dir=silisense_dir,
        host_guard_path=host_guard_path,
    )
    _require(_strict_json_eq(rederived, verdict), "REDERIVED_MISMATCH", "rederived verdict != STAGE1_VERDICT.json")

    rep_bytes = _read_regular_nofollow(TRACK_DIR / REPORT_FILENAME)
    actual_report = rep_bytes.decode("utf-8")
    expected_report = render_stage1_report(rederived, actual_verdict_sha)
    _require(actual_report == expected_report, "REPORT_MISMATCH", "STAGE1_REPORT.md != rendered report")

    r5_d = _require_dict(_require_key(verdict, "r5_controls", "VERDICT_SCHEMA", "verdict"), "VERDICT_SCHEMA", "r5_controls")
    ut_d = _require_dict(_require_key(verdict, "unittest_summary", "VERDICT_SCHEMA", "verdict"), "VERDICT_SCHEMA", "unittest_summary")
    out = {
        "schema": "aletheia.s205.check.v1",
        "overall_verdict": _require_key(verdict, "overall_verdict", "VERDICT_SCHEMA", "verdict"),
        "rederived_eq_verdict": True,
        "report_eq_rendered": True,
        "r5_must_fail_caught": _require_key(r5_d, "must_fail_caught", "VERDICT_SCHEMA", "r5_controls"),
        "r5_must_fail_total": _require_key(r5_d, "must_fail_total", "VERDICT_SCHEMA", "r5_controls"),
        "r5_positive_passed": _require_key(r5_d, "positive_passed", "VERDICT_SCHEMA", "r5_controls"),
        "r5_positive_total": _require_key(r5_d, "positive_total", "VERDICT_SCHEMA", "r5_controls"),
        "unittest_tests_run": _require_key(ut_d, "tests_run", "VERDICT_SCHEMA", "unittest_summary"),
        "prereg_sha256": prereg_sha,
        "live_snapshot_sha256": artifact_hashes[LIVE_SNAPSHOT_FILENAME],
        "verdict_sha256": actual_verdict_sha,
        "report_sha256": hashlib.sha256(rep_bytes).hexdigest(),
        "deterministic_payload_sha256": _require_key(verdict, "deterministic_payload_sha256", "VERDICT_SCHEMA", "verdict"),
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0 if verdict.get("overall_verdict") == "PASS" else 1


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S205 Deterministic Runner & --check")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--write-stage1", action="store_true", help="Capture live read-only NVML snapshot and write STAGE1_VERDICT.json + STAGE1_REPORT.md")
    mode.add_argument("--write-stage1-offline", action="store_true", help="Write STAGE1_VERDICT.json + STAGE1_REPORT.md using existing live_nvml_snapshot.json")
    mode.add_argument("--check", type=Path, default=None, help="Fail-closed offline verification of STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--silisense-dir", type=Path, default=None, help="Optional relocated silisense / pkg_b_refs directory.")
    parser.add_argument("--host-guard-path", type=Path, default=None, help="Optional relocated host_resource_guard.py path.")
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.write_stage1:
            return run_write_stage1(refresh_live_nvml=True, silisense_dir=args.silisense_dir, host_guard_path=args.host_guard_path)
        if args.write_stage1_offline:
            return run_write_stage1(refresh_live_nvml=False, silisense_dir=args.silisense_dir, host_guard_path=args.host_guard_path)
        target = args.check if args.check is not None else (TRACK_DIR / VERDICT_FILENAME)
        return run_check_verdict(target, silisense_dir=args.silisense_dir, host_guard_path=args.host_guard_path)
    except (S205CheckError, crt.ClockRegimeError, OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        sys.stderr.write(f"FAIL: {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
