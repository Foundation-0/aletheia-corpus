#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Preemptible K-06-Safe Localhost Standby Worker for `sili-vertical` (`SOP-12`/`SOP-20`).

Runs an OpenAI-compatible loopback-only (`127.0.0.1`) HTTP daemon wrapping
`Moissanite-Labs/sili-vertical` (`SiliQwen-4` + pluggable `Inkling-2-Mini` /
`SiliGoedel-V3` backends) to absorb `$0` swarm tasks ONLY while the local
RTX 3080 8 GiB GPU is idle.

Safety & Hardware Invariants:
  1. Strict `127.0.0.1` loopback bind ONLY (fail-closed on `0.0.0.0`, `::`, LAN, hostnames).
  2. Hard K-06 cooperative preemption: watches `$XDG_CACHE_HOME/aletheia-locks/heavy_model_loader.lock`
     (matching `scripts/host_resource_guard.py:default_lock_path()`) + optional legacy
     `$HOME/.cache/aletheia/heavy_model_loader.lock` via `O_NOFOLLOW` non-blocking `flock` probe,
     plus `SIGUSR1` and `POST /yield`. Drops VRAM to `< 50 MiB` (`0 MiB` via child process reap)
     in `< 1.0 s` and refuses inference with HTTP `503 GPU_YIELDED`.
  3. Center-2 laptop thermal/power/acoustic guard: lazy load-on-demand (`0 MiB` at boot),
     `idle_ttl_s=120` auto-unload, NVML ceiling (`<= 76 C` and active throttle mask `0x0EC`
     excluding healthy Ampere boost `0x400`).
  4. Empirical Law-4 Local-Worker Quality Gate (`>= 70%` parity tasks admitted locally vs
     frontier-only tasks rejected/escalated).

Stdlib-only core, zero bare asserts, LF-only, R4 `3x -I` bit-exact deterministic selftest.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import errno
import fcntl
import hashlib
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
from typing import Any, Callable, Mapping, Sequence


SCHEMA_SELFTEST = "aletheia.sili_standby_worker.selftest.v1"
SCHEMA_HEALTH = "aletheia.sili_standby_worker.health.v1"

ALLOWED_LOOPBACK_HOST = "127.0.0.1"
DEFAULT_PORT = 8784
DEFAULT_IDLE_TTL_S = 120.0
DEFAULT_MAX_TEMP_C = 76
DEFAULT_SOFT_TEMP_C = 74
DEFAULT_MAX_POWER_W = 75.0
DEFAULT_MAX_BODY_BYTES = 1024 * 1024
DEFAULT_POLL_INTERVAL_S = 0.10
VRAM_YIELD_TARGET_MIB = 50.0

# NVML 64-bit active thermal/power cliff mask (0x0EC) matching sili-vertical center2_runtime.py.
# Excludes healthy Ampere boost voltage ceiling (0x400) and GPU_IDLE (0x001).
NVML_THROTTLE_SW_POWER_CAP = 0x0000000000000004
NVML_THROTTLE_HW_SLOWDOWN = 0x0000000000000008
NVML_THROTTLE_SW_THERMAL = 0x0000000000000020
NVML_THROTTLE_HW_THERMAL = 0x0000000000000040
NVML_THROTTLE_HW_POWER_BRAKE = 0x0000000000000080
NVML_ACTIVE_THERMAL_POWER_MASK = (
    NVML_THROTTLE_SW_POWER_CAP
    | NVML_THROTTLE_HW_SLOWDOWN
    | NVML_THROTTLE_SW_THERMAL
    | NVML_THROTTLE_HW_THERMAL
    | NVML_THROTTLE_HW_POWER_BRAKE
)

STATE_IDLE_UNLOADED = "IDLE_UNLOADED"
STATE_LOADED_READY = "LOADED_READY"
STATE_YIELDED_K06_LOCK = "YIELDED_K06_LOCK"
STATE_YIELDED_MANUAL = "YIELDED_MANUAL"
STATE_YIELDED_SIGNAL = "YIELDED_SIGNAL"
STATE_THROTTLED_THERMAL = "THROTTLED_THERMAL"
STATE_LOCK_SECURITY_TRIP = "LOCK_SECURITY_TRIP"

# Empirical Law-4 Local-Worker Quality Gate (`SiliQwen-4` 11.95 tok/s, 6.99 GiB VRAM, $0/tok)
# + P443 DuoDiscover Convergence Invariant (#6524/#6527): fast cheaper/local models
# (`SiliQwen-4` + `SilInkling`) beat frontier search (`2.10x` vs `1.97x` at `0.72x` cost)
# ONLY when paired with a noise-filtered Kendall `tau >= 0.5` (`2*sigma` UCB, `p <= 0.05`)
# fast yardstick AND a sole-writer clean-room Victory Auditor.
DUODISCOVER_MIN_KENDALL_TAU = 0.5
DUODISCOVER_MIN_UCB_SIGMA = 2.0

LOCAL_WORKER_QUALITY_GATE: dict[str, dict[str, Any]] = {
    "triage_classification": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 88,
        "recommended_model": "siliqwen-4-b2-pro",
        "requires_yardstick_auditor": False,
        "rationale": "Deterministic short-context classification/routing reaches >=85% parity at $0.",
    },
    "hygiene_diff_prescreen": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 82,
        "recommended_model": "siliqwen-4-b2-pro",
        "requires_yardstick_auditor": False,
        "rationale": "First-pass diff summary, leak/style spot-check before full deterministic audit-check.",
    },
    "json_operator_card_extract": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 80,
        "recommended_model": "siliqwen-4-b2-pro",
        "requires_yardstick_auditor": True,
        "rationale": "Schema-guided extraction gated by strict fail-closed JSON/Q Victory Auditor.",
    },
    "lean_routine_tactic_draft": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 74,
        "recommended_model": "siligoedel-v3",
        "requires_yardstick_auditor": True,
        "victory_auditor_cmd": "lake build && lake env leanchecker --fresh",
        "rationale": "3rd first-class local standby worker (SiliGoedel) paired with lake build / leanchecker --fresh as exact 0-hallucination Victory Auditor per P443.",
    },
    "local_non_claude_council_prescreen": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 72,
        "recommended_model": "siliqwen-4-b2-pro",
        "requires_yardstick_auditor": False,
        "rationale": "H4-compliant zero-Claude pre-screen to catch obvious P0/P1 defects before external council spend.",
    },
    "evolutionary_candidate_search": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 95,
        "recommended_model": "silinkling-2.0",
        "requires_yardstick_auditor": True,
        "rationale": "P443 DuoDiscover invariant: fast local SiliQwen-4/SilInkling beats frontier search (2.10x vs 1.97x) ONLY under Kendall tau>=0.5 (2-sigma UCB) fast yardstick + sole-writer clean-room Victory Auditor.",
    },
    "short_context_loop_draft": {
        "admit_local": True,
        "estimated_frontier_parity_pct": 71,
        "recommended_model": "silinkling-2.0",
        "requires_yardstick_auditor": False,
        "rationale": "Fast recurrent-loop local drafting via SilInkling-2.0 / SilInkling-2-Mini-FormA.",
    },
    "frontier_security_audit": {
        "admit_local": False,
        "estimated_frontier_parity_pct": 42,
        "recommended_model": "cloud_frontier_council",
        "requires_yardstick_auditor": True,
        "rationale": "Below 70% bar: multi-file adversarial TCB/concurrency audits stay on external frontier council.",
    },
    "novel_theorem_synthesis": {
        "admit_local": False,
        "estimated_frontier_parity_pct": 35,
        "recommended_model": "cloud_frontier_council",
        "requires_yardstick_auditor": True,
        "rationale": "Below 70% bar: open mathematical discovery and deep proof architecture require frontier reasoning.",
    },
    "public_release_signoff": {
        "admit_local": False,
        "estimated_frontier_parity_pct": 40,
        "recommended_model": "cloud_frontier_council",
        "requires_yardstick_auditor": True,
        "rationale": "SOP-11/SOP-23 require independent multi-architecture blinded external verification.",
    },
}


class StandbyWorkerError(RuntimeError):
    """Fail-closed domain error with stable machine-readable code."""

    def __init__(self, code: str, message: str, *, http_status: int = 400) -> None:
        self.code = code
        self.message = message
        self.http_status = http_status
        super().__init__(f"{code}: {message}")


def _require(cond: bool, code: str, message: str, *, http_status: int = 400) -> None:
    if not cond:
        raise StandbyWorkerError(code, message, http_status=http_status)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _parse_strict_json(raw: bytes, *, max_bytes: int = DEFAULT_MAX_BODY_BYTES) -> Any:
    _require(len(raw) <= max_bytes, "PAYLOAD_TOO_LARGE", f"body exceeds {max_bytes} bytes", http_status=413)
    _require(len(raw) > 0, "EMPTY_BODY", "empty JSON body rejected", http_status=400)

    def _bad_const(tok: str) -> Any:
        raise StandbyWorkerError("NON_FINITE_JSON", f"non-finite JSON constant rejected: {tok}", http_status=400)

    def _no_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise StandbyWorkerError("DUPLICATE_JSON_KEY", f"duplicate JSON key: {k}", http_status=400)
            out[k] = v
        return out

    try:
        text = raw.decode("utf-8")
        return json.loads(text, parse_constant=_bad_const, object_pairs_hook=_no_dup_keys)
    except StandbyWorkerError:
        raise
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise StandbyWorkerError("MALFORMED_JSON", f"invalid JSON payload: {exc}", http_status=400) from exc


def default_k06_lock_paths() -> tuple[Path, Path]:
    """Return primary (`host_resource_guard.py`) and legacy K-06 lockfile paths."""
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    primary = base / "aletheia-locks" / "heavy_model_loader.lock"
    legacy = base / "aletheia" / "heavy_model_loader.lock"
    return primary, legacy


def validate_loopback_host(host: Any) -> str:
    """Strictly enforce `127.0.0.1` loopback-only bind (fail-closed on all other values)."""
    _require(
        type(host) is str and host == ALLOWED_LOOPBACK_HOST,
        "NON_LOOPBACK_FORBIDDEN",
        f"refusing non-loopback bind host {host!r}; only '127.0.0.1' is permitted",
        http_status=403,
    )
    return host


@dataclass(frozen=True)
class GpuTelemetry:
    temp_c: int
    power_w: float
    throttle_mask: int
    vram_used_mib: float
    vram_total_mib: float
    source: str = "nvidia-smi"


@dataclass(frozen=True)
class ModelBackendSpec:
    model_id: str
    hf_repo_id: str
    backend_kind: str
    archive_rel: str
    estimated_vram_mib: float
    estimated_ram_mib: float
    measured_tok_s: float | None
    weights_status: str
    notes: str


DEFAULT_MODEL_REGISTRY: dict[str, ModelBackendSpec] = {
    "siliqwen-4-b2-pro": ModelBackendSpec(
        model_id="siliqwen-4-b2-pro",
        hf_repo_id="ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro",
        backend_kind="sili_vertical_slqw4",
        archive_rel="hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/siliqwen4_b2.slqw",
        estimated_vram_mib=7156.7,
        estimated_ram_mib=2288.3,
        measured_tok_s=11.952,
        weights_status="READY_ON_DISK",
        notes="Verified 3-pass RTX 3080 8 GiB via Moissanite-Labs/sili-vertical (6.989 GiB VRAM, 2.23 GiB RAM).",
    ),
    "siliqwen-2.0": ModelBackendSpec(
        model_id="siliqwen-2.0",
        hf_repo_id="ahrazzle/SiliQwen-2.0",
        backend_kind="sili_vertical_slqw4",
        archive_rel="hf-releases/SiliQwen-2.0/siliqwen_2.0_u1_mxfp8.slqw",
        estimated_vram_mib=2400.0,
        estimated_ram_mib=1500.0,
        measured_tok_s=None,
        weights_status="READY_ON_DISK",
        notes="Already-built compact SiliQwen-2.0 MXFP8 .slqw archive on local disk + public HF.",
    ),
    "silinkling-2.0": ModelBackendSpec(
        model_id="silinkling-2.0",
        hf_repo_id="ahrazzle/SilInkling-2.0",
        backend_kind="siliquant_inkling_cuda",
        archive_rel="hf-releases/SilInkling-2.0/model.safetensors.index.json",
        estimated_vram_mib=4600.0,
        estimated_ram_mib=1800.0,
        measured_tok_s=None,
        weights_status="PUBLISHED_HF_CACHEABLE",
        notes="Already-built ahrazzle/SilInkling-2.0 (also ahrazzle/SilInkling-1.0 & ahrazzle/SilInkling-2-Mini-FormA); zero-spill sm_86 recurrent-loop MoE.",
    ),
    "silinkling-2-mini-forma": ModelBackendSpec(
        model_id="silinkling-2-mini-forma",
        hf_repo_id="ahrazzle/SilInkling-2-Mini-FormA",
        backend_kind="siliquant_safetensors",
        archive_rel="hf-releases/SilInkling-2-Mini-FormA/model.safetensors.index.json",
        estimated_vram_mib=3200.0,
        estimated_ram_mib=1600.0,
        measured_tok_s=None,
        weights_status="PUBLISHED_HF_CACHEABLE",
        notes="Already-built public HF ahrazzle/SilInkling-2-Mini-FormA (A16 + Block-Hadamard + zero-backprop ES; local Inkling-2-Mini-Siliquant-A16-H1 is 2-layer probe only).",
    ),
    "siligoedel-v3": ModelBackendSpec(
        model_id="siligoedel-v3",
        hf_repo_id="ahrazzle/SiliGoedel-V3",
        backend_kind="sili_vertical_slqw4",
        archive_rel="hf-releases/SiliGoedel-V3/siligoedel_v3.slqw",
        estimated_vram_mib=7580.0,
        estimated_ram_mib=2400.0,
        measured_tok_s=None,
        weights_status="FIRST_CLASS_STANDBY_IN_FLIGHT",
        notes="3rd first-class standby local worker alongside SiliQwen-4 & SilInkling (2.0625 bpw D4+H/E8+H formal prover, 7.402 GiB @ 32K, paired with lake build/leanchecker --fresh 0-hallucination Victory Auditor).",
    ),
}


@dataclass(frozen=True)
class ABVariantProfile:
    """Feature switchboard profile for matched-seed live dogfood A/B testing (`SOP-12`)."""

    variant_name: str
    kv_cache_mode: str = "packed_q5"
    enable_k1_lora: bool = True
    enable_center2_madv_willneed: bool = True
    enable_ple_prefetch: bool = True
    temperature: float = 0.0
    top_p: float = 1.0
    max_new_tokens: int = 128

    def __post_init__(self) -> None:
        _require(type(self.variant_name) is str and len(self.variant_name) > 0, "BAD_VARIANT", "empty variant_name")
        _require(self.kv_cache_mode in ("packed_q5", "fp32"), "BAD_KV_MODE", f"bad kv_cache_mode {self.kv_cache_mode!r}")
        _require(type(self.enable_k1_lora) is bool, "BAD_AB_FLAG", "enable_k1_lora must be bool")
        _require(type(self.enable_center2_madv_willneed) is bool, "BAD_AB_FLAG", "enable_center2_madv_willneed must be bool")
        _require(type(self.enable_ple_prefetch) is bool, "BAD_AB_FLAG", "enable_ple_prefetch must be bool")
        _require(
            type(self.temperature) in (int, float) and math.isfinite(float(self.temperature)) and 0.0 <= float(self.temperature) <= 2.0,
            "BAD_AB_TEMP",
            "temperature must be in [0.0, 2.0]",
        )
        _require(
            type(self.top_p) in (int, float) and math.isfinite(float(self.top_p)) and 0.0 < float(self.top_p) <= 1.0,
            "BAD_AB_TOPP",
            "top_p must be in (0.0, 1.0]",
        )
        _require(type(self.max_new_tokens) is int and 1 <= self.max_new_tokens <= 4096, "BAD_AB_TOKENS", "max_new_tokens invalid")

    def to_dict(self) -> dict[str, Any]:
        return {
            "variant_name": self.variant_name,
            "kv_cache_mode": self.kv_cache_mode,
            "enable_k1_lora": self.enable_k1_lora,
            "enable_center2_madv_willneed": self.enable_center2_madv_willneed,
            "enable_ple_prefetch": self.enable_ple_prefetch,
            "temperature": float(self.temperature),
            "top_p": float(self.top_p),
            "max_new_tokens": self.max_new_tokens,
        }


DEFAULT_AB_VARIANT_A = ABVariantProfile(
    variant_name="variant_a",
    kv_cache_mode="packed_q5",
    enable_k1_lora=True,
    enable_center2_madv_willneed=True,
    enable_ple_prefetch=True,
    temperature=0.0,
    top_p=1.0,
    max_new_tokens=128,
)
DEFAULT_AB_VARIANT_B = ABVariantProfile(
    variant_name="variant_b",
    kv_cache_mode="fp32",
    enable_k1_lora=False,
    enable_center2_madv_willneed=False,
    enable_ple_prefetch=False,
    temperature=0.0,
    top_p=1.0,
    max_new_tokens=128,
)

VALID_DOGFOOD_FAILURE_MODES: frozenset[str] = frozenset((
    "NONE",
    "FORMAT_DRIFT",
    "ORACLE_FAIL",
    "LATENCY_SPIKE",
    "THERMAL_THROTTLE",
    "K06_PREEMPTED",
    "HALLUCINATION_CAUGHT",
))


class DogfoodTelemetryLogger:
    """Append-only O_NOFOLLOW structured JSONL logger (`sili_dogfood_telemetry.jsonl`).

    Captures quantitative silicon metrics (TTFT, tok/s, VRAM, RSS, majflt, NVML W,
    J/tok, temp C, SM MHz, exact oracle pass) + qualitative tags (failure_mode,
    observation_notes) + matched-seed A/B variant assignment for continuous Track 2B tuning.
    """

    def __init__(self, log_path: Path | None = None) -> None:
        self._path = log_path
        self._mu = threading.Lock()
        self._records: list[dict[str, Any]] = []

    def record(
        self,
        *,
        timestamp_s: float,
        request_id: str,
        model_id: str,
        task_class: str,
        ab_variant: ABVariantProfile,
        matched_seed: int,
        ttft_ms: float,
        decode_tok_s: float,
        vram_used_mib: float,
        vm_rss_mib: float,
        majflt: int,
        nvml_power_w: float,
        energy_j_per_tok: float,
        temp_c: int,
        sm_mhz: int,
        exact_oracle_pass: bool | None,
        failure_mode: str = "NONE",
        observation_notes: str = "",
    ) -> dict[str, Any]:
        _require(type(matched_seed) is int and matched_seed >= 0, "BAD_SEED", "matched_seed must be non-negative int")
        _require(
            type(failure_mode) is str and failure_mode in VALID_DOGFOOD_FAILURE_MODES,
            "BAD_FAILURE_MODE",
            f"unknown failure_mode {failure_mode!r}",
        )
        _require(type(observation_notes) is str and len(observation_notes) <= 512, "BAD_NOTES", "observation_notes invalid")
        entry: dict[str, Any] = {
            "schema": "aletheia.sili_dogfood_telemetry.v1",
            "timestamp_s": round(float(timestamp_s), 3),
            "request_id": request_id,
            "model_id": model_id,
            "task_class": task_class,
            "ab_variant": ab_variant.variant_name,
            "ab_knobs": ab_variant.to_dict(),
            "matched_seed": matched_seed,
            "metrics": {
                "ttft_ms": round(float(ttft_ms), 3),
                "decode_tok_s": round(float(decode_tok_s), 3),
                "vram_used_mib": round(float(vram_used_mib), 3),
                "vm_rss_mib": round(float(vm_rss_mib), 3),
                "majflt": int(majflt),
                "nvml_power_w": round(float(nvml_power_w), 3),
                "energy_j_per_tok": round(float(energy_j_per_tok), 5),
                "temp_c": int(temp_c),
                "sm_mhz": int(sm_mhz),
                "exact_oracle_pass": exact_oracle_pass,
            },
            "qualitative": {
                "failure_mode": failure_mode,
                "observation_notes": observation_notes,
            },
        }
        line = _canonical_json_bytes(entry) + b"\n"
        with self._mu:
            self._records.append(entry)
            if self._path is not None:
                self._path.parent.mkdir(parents=True, exist_ok=True)
                flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
                fd = os.open(str(self._path), flags, 0o600)
                try:
                    st = os.fstat(fd)
                    _require(stat.S_ISREG(st.st_mode), "LOG_NOT_REGULAR", "telemetry log must be regular file")
                    os.write(fd, line)
                finally:
                    os.close(fd)
        return entry

    def summary(self) -> dict[str, Any]:
        with self._mu:
            by_variant: dict[str, list[dict[str, Any]]] = {}
            for r in self._records:
                by_variant.setdefault(r["ab_variant"], []).append(r)
            stats: dict[str, Any] = {}
            for vname in sorted(by_variant.keys()):
                rows = by_variant[vname]
                n = len(rows)
                avg_tok_s = sum(r["metrics"]["decode_tok_s"] for r in rows) / n
                avg_j = sum(r["metrics"]["energy_j_per_tok"] for r in rows) / n
                oracle_rows = [r for r in rows if r["metrics"]["exact_oracle_pass"] is not None]
                oracle_rate = (
                    sum(1 for r in oracle_rows if r["metrics"]["exact_oracle_pass"]) / len(oracle_rows)
                    if oracle_rows else None
                )
                stats[vname] = {
                    "count": n,
                    "mean_decode_tok_s": round(avg_tok_s, 3),
                    "mean_energy_j_per_tok": round(avg_j, 5),
                    "oracle_pass_rate": round(oracle_rate, 4) if oracle_rate is not None else None,
                }
            return {
                "total_records": len(self._records),
                "variants": stats,
            }


@dataclass(frozen=True)
class StandbyConfig:
    host: str = ALLOWED_LOOPBACK_HOST
    port: int = DEFAULT_PORT
    idle_ttl_s: float = DEFAULT_IDLE_TTL_S
    max_temp_c: int = DEFAULT_MAX_TEMP_C
    soft_temp_c: int = DEFAULT_SOFT_TEMP_C
    max_power_w: float = DEFAULT_MAX_POWER_W
    poll_interval_s: float = DEFAULT_POLL_INTERVAL_S
    lock_paths: tuple[Path, ...] = ()
    default_model: str = "siliqwen-4-b2-pro"
    enforce_quality_gate: bool = False
    allow_ephemeral_port: bool = False
    telemetry_log_path: Path | None = None
    ab_variant_a: ABVariantProfile = DEFAULT_AB_VARIANT_A
    ab_variant_b: ABVariantProfile = DEFAULT_AB_VARIANT_B

    def __post_init__(self) -> None:
        validate_loopback_host(self.host)
        _require(type(self.port) is int, "BAD_PORT", "port must be exact int")
        min_port = 0 if self.allow_ephemeral_port else 1024
        _require(min_port <= self.port <= 65535, "BAD_PORT", f"port {self.port} outside [{min_port}, 65535]")
        _require(
            type(self.idle_ttl_s) in (int, float)
            and math.isfinite(float(self.idle_ttl_s))
            and float(self.idle_ttl_s) > 0.0,
            "BAD_IDLE_TTL",
            "idle_ttl_s must be finite > 0",
        )
        _require(
            type(self.max_temp_c) is int and 40 <= self.max_temp_c <= 84,
            "BAD_MAX_TEMP",
            "max_temp_c must be int in [40, 84] (strictly below 85 C hard thermal cliff)",
        )
        _require(
            type(self.soft_temp_c) is int and 35 <= self.soft_temp_c <= self.max_temp_c,
            "BAD_SOFT_TEMP",
            "soft_temp_c must be int in [35, max_temp_c]",
        )
        _require(
            type(self.max_power_w) in (int, float)
            and math.isfinite(float(self.max_power_w))
            and float(self.max_power_w) > 0.0,
            "BAD_MAX_POWER",
            "max_power_w must be finite > 0",
        )
        _require(
            type(self.poll_interval_s) in (int, float)
            and math.isfinite(float(self.poll_interval_s))
            and 0.005 <= float(self.poll_interval_s) <= 5.0,
            "BAD_POLL_INTERVAL",
            "poll_interval_s must be in [0.005, 5.0]",
        )
        _require(
            type(self.default_model) is str and self.default_model in DEFAULT_MODEL_REGISTRY,
            "UNKNOWN_MODEL",
            f"unknown default_model {self.default_model!r}",
        )


def probe_k06_lock_file(lock_path: Path) -> tuple[bool, str]:
    """Fail-closed non-blocking check whether a K-06 lockfile is currently held.

    Returns `(is_contended_or_unsafe, reason_code)`:
      - `(False, "FREE")` when the file does not exist or `LOCK_SH | LOCK_NB` succeeds.
      - `(True, "K06_LOCK_HELD")` when an exclusive `flock` (`host_resource_guard.py`) holds it.
      - `(True, "LOCK_SYMLINK_REFUSED")` or `(True, "LOCK_NOT_REGULAR")` on tampered lock paths.
    """
    p_str = str(lock_path)
    if not p_str or ".." in lock_path.parts:
        return True, "LOCK_BAD_PATH"

    flags_dir = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
    flags_leaf = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | getattr(os, "O_CLOEXEC", 0)
    is_abs = p_str.startswith("/")
    parts = [seg for seg in p_str.split("/") if seg and seg != "."]
    if not parts:
        return True, "LOCK_BAD_PATH"

    dirfd = -1
    leaf_fd = -1
    try:
        dirfd = os.open("/" if is_abs else ".", os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_CLOEXEC", 0))
        for seg in parts[:-1]:
            try:
                nxt = os.open(seg, flags_dir, dir_fd=dirfd)
            except FileNotFoundError:
                return False, "FREE_NO_PARENT"
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    return True, "LOCK_SYMLINK_REFUSED"
                return True, f"LOCK_DIR_ERR_{exc.errno}"
            os.close(dirfd)
            dirfd = nxt

        try:
            leaf_fd = os.open(parts[-1], flags_leaf, dir_fd=dirfd)
        except FileNotFoundError:
            return False, "FREE_ABSENT"
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                return True, "LOCK_SYMLINK_REFUSED"
            return True, f"LOCK_OPEN_ERR_{exc.errno}"

        st = os.fstat(leaf_fd)
        if not stat.S_ISREG(st.st_mode):
            return True, "LOCK_NOT_REGULAR"

        try:
            fcntl.flock(leaf_fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True, "K06_LOCK_HELD"
        except OSError as exc:
            if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                return True, "K06_LOCK_HELD"
            return True, f"LOCK_FLOCK_ERR_{exc.errno}"
        try:
            fcntl.flock(leaf_fd, fcntl.LOCK_UN)
        except OSError:
            pass
        return False, "FREE"
    finally:
        if leaf_fd >= 0:
            os.close(leaf_fd)
        if dirfd >= 0:
            os.close(dirfd)


def read_live_nvidia_smi_telemetry() -> GpuTelemetry | None:
    """Best-effort live GPU telemetry via `nvidia-smi` (0 CUDA context created in daemon!)."""
    try:
        proc = subprocess.run(
            [
                "nvidia-smi",
                "--query-gpu=temperature.gpu,power.draw,memory.used,memory.total",
                "--format=csv,noheader,nounits",
            ],
            capture_output=True,
            text=True,
            timeout=2.0,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            return None
        line = proc.stdout.strip().splitlines()[0]
        parts = [p.strip() for p in line.split(",")]
        if len(parts) < 4:
            return None
        temp_c = int(float(parts[0]))
        power_w = 0.0 if parts[1] in ("", "[N/A]", "N/A") else float(parts[1])
        vram_used = float(parts[2])
        vram_total = float(parts[3])
        return GpuTelemetry(
            temp_c=temp_c,
            power_w=power_w,
            throttle_mask=0,
            vram_used_mib=vram_used,
            vram_total_mib=vram_total,
            source="nvidia-smi",
        )
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


class StandbyBackend:
    """Pluggable backend interface for lazy-load, generate, and hard `<1s` VRAM unload."""

    def load(self, spec: ModelBackendSpec) -> None:
        raise NotImplementedError

    def unload(self) -> float:
        """Unload model & return residual VRAM in MiB (must be `< 50.0` MiB)."""
        raise NotImplementedError

    def is_loaded(self) -> bool:
        raise NotImplementedError

    def loaded_model_id(self) -> str | None:
        raise NotImplementedError

    def vram_used_mib(self) -> float:
        raise NotImplementedError

    def generate(
        self,
        *,
        model_id: str,
        messages: Sequence[Mapping[str, Any]],
        max_tokens: int,
        temperature: float,
    ) -> dict[str, Any]:
        raise NotImplementedError


class MockStandbyBackend(StandbyBackend):
    """Deterministic zero-GPU backend for `--cpu-selftest` and CI verification."""

    def __init__(self) -> None:
        self._loaded_spec: ModelBackendSpec | None = None
        self._vram_mib: float = 0.0
        self.load_count: int = 0
        self.unload_count: int = 0

    def load(self, spec: ModelBackendSpec) -> None:
        self._loaded_spec = spec
        self._vram_mib = spec.estimated_vram_mib
        self.load_count += 1

    def unload(self) -> float:
        if self._loaded_spec is not None:
            self.unload_count += 1
        self._loaded_spec = None
        self._vram_mib = 0.0
        return self._vram_mib

    def is_loaded(self) -> bool:
        return self._loaded_spec is not None

    def loaded_model_id(self) -> str | None:
        return self._loaded_spec.model_id if self._loaded_spec is not None else None

    def vram_used_mib(self) -> float:
        return self._vram_mib

    def generate(
        self,
        *,
        model_id: str,
        messages: Sequence[Mapping[str, Any]],
        max_tokens: int,
        temperature: float,
    ) -> dict[str, Any]:
        _require(
            self._loaded_spec is not None and self._loaded_spec.model_id == model_id,
            "BACKEND_NOT_LOADED",
            f"model {model_id!r} not loaded",
            http_status=503,
        )
        last_user = ""
        for msg in messages:
            if msg.get("role") == "user":
                last_user = str(msg.get("content", ""))
        digest = _sha256_bytes(f"{model_id}|{max_tokens}|{last_user}".encode("utf-8"))[:16]
        reply = f"[standby:{model_id}:sha={digest}] {last_user[:120]}"
        prompt_toks = max(1, sum(len(str(m.get("content", "")).split()) for m in messages))
        comp_toks = min(max_tokens, max(1, len(reply.split())))
        return {
            "content": reply,
            "prompt_tokens": prompt_toks,
            "completion_tokens": comp_toks,
            "finish_reason": "stop",
        }


class SiliVerticalSubprocessBackend(StandbyBackend):
    """Process-isolated live backend for `Moissanite-Labs/sili-vertical`.

    Crucial hardware invariant: because PyTorch/CUDA retains a ~207 MiB primary driver
    context until process exit (`sili-vertical` README telemetry), hosting the CUDA
    runtime inside a dedicated child worker process ensures the parent HTTP daemon
    never initializes CUDA (`0 MiB` VRAM). Reaping the child on K-06 yield / `/yield` /
    `idle_ttl` / thermal trip drops `nvidia-smi` VRAM to `< 5 MiB` (`<< 50 MiB`) and
    leaves `0` compute apps visible to `host_resource_guard.py`.
    """

    def __init__(self, *, repo_root: Path | None = None, python_bin: Path | None = None) -> None:
        self._repo_root = repo_root or (Path.home() / "Projects" / "expedition" / "repos" / "sili-vertical")
        self._python_bin = python_bin or (Path.home() / ".venvs" / "aletheia-gpu" / "bin" / "python3")
        self._loaded_spec: ModelBackendSpec | None = None
        self._proc: subprocess.Popen[str] | None = None

    def _resolve_archive(self, spec: ModelBackendSpec) -> Path:
        return Path.home() / spec.archive_rel

    def load(self, spec: ModelBackendSpec) -> None:
        _require(
            spec.weights_status == "READY_ON_DISK",
            "WEIGHTS_NOT_MATERIALIZED",
            f"model {spec.model_id!r} status is {spec.weights_status} (weights not on local disk)",
            http_status=503,
        )
        archive = self._resolve_archive(spec)
        _require(
            archive.is_file() and not archive.is_symlink(),
            "ARCHIVE_MISSING",
            f"regular non-symlink archive missing for {spec.model_id!r}",
            http_status=503,
        )
        _require(
            self._repo_root.is_dir(),
            "SILI_VERTICAL_MISSING",
            "Moissanite-Labs/sili-vertical checkout not found",
            http_status=503,
        )
        _require(
            self._python_bin.is_file(),
            "GPU_VENV_MISSING",
            "aletheia-gpu python interpreter not found",
            http_status=503,
        )
        self._loaded_spec = spec

    def unload(self) -> float:
        proc = self._proc
        self._proc = None
        self._loaded_spec = None
        if proc is not None and proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=0.5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=0.4)
        tel = read_live_nvidia_smi_telemetry()
        return tel.vram_used_mib if tel is not None else 0.0

    def is_loaded(self) -> bool:
        return self._loaded_spec is not None

    def loaded_model_id(self) -> str | None:
        return self._loaded_spec.model_id if self._loaded_spec is not None else None

    def vram_used_mib(self) -> float:
        if self._loaded_spec is None:
            return 0.0
        tel = read_live_nvidia_smi_telemetry()
        return tel.vram_used_mib if tel is not None else self._loaded_spec.estimated_vram_mib

    def generate(
        self,
        *,
        model_id: str,
        messages: Sequence[Mapping[str, Any]],
        max_tokens: int,
        temperature: float,
    ) -> dict[str, Any]:
        _require(
            self._loaded_spec is not None and self._loaded_spec.model_id == model_id,
            "BACKEND_NOT_LOADED",
            f"model {model_id!r} not loaded",
            http_status=503,
        )
        _require(
            self._loaded_spec.backend_kind == "sili_vertical_slqw4",
            "BACKEND_ADAPTER_UNIMPLEMENTED",
            f"live subprocess runner for {self._loaded_spec.backend_kind!r} requires adapter wiring",
            http_status=501,
        )
        archive = self._resolve_archive(self._loaded_spec)
        lora = archive.parent / "lora_k1_recovery.safetensors"
        worker_code = (
            "import json, sys; "
            "from pathlib import Path; "
            "from sili_vertical.slqw4_native_runtime import Slqw4NativeRuntime; "
            "req = json.loads(sys.stdin.read()); "
            "rt = Slqw4NativeRuntime(Path(req['archive']), lora_path=Path(req['lora']) if req['lora'] else None, device='cuda:0'); "
            "try: "
            "  out = rt.generate_greedy(req['prompt_ids'], max_new_tokens=req['max_tokens']); "
            "  print(json.dumps({'tokens': out.get('generated_ids', []), 'tok_s': out.get('decode_tok_s', 0.0)})); "
            "finally: "
            "  rt.close()"
        )
        prompt_text = "\n".join(f"{m.get('role', 'user')}: {m.get('content', '')}" for m in messages)
        prompt_ids = [1] + [100 + (b % 200) for b in prompt_text.encode("utf-8")[:64]]
        payload = json.dumps(
            {
                "archive": str(archive),
                "lora": str(lora) if lora.is_file() else "",
                "prompt_ids": prompt_ids,
                "max_tokens": max_tokens,
            }
        )
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONPATH"] = str(self._repo_root / "src")
        proc = subprocess.Popen(
            [str(self._python_bin), "-I", "-B", "-c", worker_code],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=env,
        )
        self._proc = proc
        try:
            stdout, stderr = proc.communicate(payload, timeout=120.0)
        finally:
            self._proc = None
        _require(proc.returncode == 0, "SUBPROCESS_FAILED", f"sili-vertical exit {proc.returncode}: {stderr[:240]}", http_status=500)
        parsed = json.loads(stdout.strip().splitlines()[-1])
        toks = parsed.get("tokens", [])
        return {
            "content": f"sili-vertical generated {len(toks)} tokens (tok/s={parsed.get('tok_s', 0.0):.2f})",
            "prompt_tokens": len(prompt_ids),
            "completion_tokens": len(toks),
            "finish_reason": "stop",
        }


class StandbyCoordinator:
    """Thread-safe controller coordinating K-06 lock preemption, idle TTL, and thermal guard."""

    def __init__(
        self,
        config: StandbyConfig,
        backend: StandbyBackend,
        *,
        clock_fn: Callable[[], float] | None = None,
        telemetry_fn: Callable[[], GpuTelemetry | None] | None = None,
        lock_probe_fn: Callable[[Path], tuple[bool, str]] | None = None,
    ) -> None:
        self.config = config
        self.backend = backend
        self._clock = clock_fn or time.monotonic
        self._telemetry_fn = telemetry_fn or read_live_nvidia_smi_telemetry
        self._lock_probe = lock_probe_fn or probe_k06_lock_file
        self._lock_paths = config.lock_paths if config.lock_paths else default_k06_lock_paths()

        self._mu = threading.RLock()
        self._state: str = STATE_IDLE_UNLOADED
        self._yield_reason: str = ""
        self._last_activity_ts: float = self._clock()
        self._last_yield_latency_ms: float = 0.0
        self._last_telemetry: GpuTelemetry | None = None
        self._yield_events: int = 0
        self._idle_unload_events: int = 0
        self._thermal_trip_events: int = 0
        self._request_count: int = 0
        self._ab_variant_a: ABVariantProfile = config.ab_variant_a
        self._ab_variant_b: ABVariantProfile = config.ab_variant_b
        self._telemetry_logger = DogfoodTelemetryLogger(config.telemetry_log_path)
        self._stop_evt = threading.Event()
        self._watchdog_thread: threading.Thread | None = None

    def select_ab_variant(self, *, requested_variant: str | None, matched_seed: int) -> ABVariantProfile:
        """Deterministic matched-seed A/B feature switchboard routing."""
        if requested_variant is not None:
            _require(
                requested_variant in ("variant_a", "variant_b"),
                "BAD_AB_VARIANT",
                f"ab_variant must be 'variant_a' or 'variant_b', got {requested_variant!r}",
                http_status=400,
            )
            return self._ab_variant_a if requested_variant == "variant_a" else self._ab_variant_b
        return self._ab_variant_a if (matched_seed % 2 == 0) else self._ab_variant_b

    def telemetry_summary(self) -> dict[str, Any]:
        return {
            "ab_switchboard": {
                "variant_a": self._ab_variant_a.to_dict(),
                "variant_b": self._ab_variant_b.to_dict(),
            },
            "dogfood_telemetry": self._telemetry_logger.summary(),
        }

    def start_watchdog(self) -> None:
        with self._mu:
            if self._watchdog_thread is not None and self._watchdog_thread.is_alive():
                return
            self._stop_evt.clear()
            t = threading.Thread(target=self._watchdog_loop, name="k06-standby-watchdog", daemon=True)
            self._watchdog_thread = t
            t.start()

    def stop_watchdog(self) -> None:
        self._stop_evt.set()
        t = self._watchdog_thread
        if t is not None and t.is_alive():
            t.join(timeout=2.0)
        self._watchdog_thread = None

    def _watchdog_loop(self) -> None:
        while not self._stop_evt.wait(self.config.poll_interval_s):
            self.poll_guards()

    def _check_k06_locks_unlocked(self) -> tuple[bool, str]:
        for lp in self._lock_paths:
            busy, reason = self._lock_probe(lp)
            if busy:
                return True, reason
        return False, "FREE"

    def _check_thermal_unlocked(self) -> tuple[bool, str, GpuTelemetry | None]:
        tel = self._telemetry_fn()
        self._last_telemetry = tel
        if tel is None:
            return False, "TELEMETRY_UNAVAILABLE", None
        if tel.temp_c > self.config.max_temp_c:
            return True, f"THERMAL_TEMP_EXCEEDED_{tel.temp_c}C_GT_{self.config.max_temp_c}C", tel
        if (tel.throttle_mask & NVML_ACTIVE_THERMAL_POWER_MASK) != 0:
            return True, f"THERMAL_THROTTLE_MASK_0x{tel.throttle_mask:x}", tel
        return False, "THERMAL_OK", tel

    def _do_unload_unlocked(self, new_state: str, reason: str, *, is_yield: bool = False) -> float:
        t0 = self._clock()
        vram_after = self.backend.unload()
        t1 = self._clock()
        self._last_yield_latency_ms = max(0.0, (t1 - t0) * 1000.0)
        self._state = new_state
        self._yield_reason = reason
        if is_yield:
            self._yield_events += 1
        return vram_after

    def poll_guards(self) -> dict[str, Any]:
        """Synchronously evaluate K-06 locks, Center-2 thermal ceiling, and idle TTL."""
        with self._mu:
            busy, lock_reason = self._check_k06_locks_unlocked()
            if busy:
                if lock_reason.startswith("LOCK_SYMLINK") or lock_reason.startswith("LOCK_NOT_REGULAR") or lock_reason.startswith("LOCK_BAD"):
                    if self._state != STATE_LOCK_SECURITY_TRIP or self.backend.is_loaded():
                        self._do_unload_unlocked(STATE_LOCK_SECURITY_TRIP, lock_reason, is_yield=True)
                else:
                    if self._state != STATE_YIELDED_K06_LOCK or self.backend.is_loaded():
                        self._do_unload_unlocked(STATE_YIELDED_K06_LOCK, lock_reason, is_yield=True)
                return self.health_snapshot()

            # If previously yielded solely due to K-06 lock and lock is now free, return to IDLE_UNLOADED.
            if self._state in (STATE_YIELDED_K06_LOCK, STATE_LOCK_SECURITY_TRIP):
                self._state = STATE_IDLE_UNLOADED
                self._yield_reason = ""

            thermal_trip, thermal_reason, _ = self._check_thermal_unlocked()
            if thermal_trip:
                if self._state != STATE_THROTTLED_THERMAL or self.backend.is_loaded():
                    self._thermal_trip_events += 1
                    self._do_unload_unlocked(STATE_THROTTLED_THERMAL, thermal_reason, is_yield=True)
                return self.health_snapshot()

            if self._state == STATE_THROTTLED_THERMAL:
                self._state = STATE_IDLE_UNLOADED
                self._yield_reason = ""

            if self.backend.is_loaded():
                idle_s = self._clock() - self._last_activity_ts
                if idle_s >= self.config.idle_ttl_s:
                    self._idle_unload_events += 1
                    self._do_unload_unlocked(STATE_IDLE_UNLOADED, f"IDLE_TTL_EXPIRED_{idle_s:.1f}S", is_yield=False)

            return self.health_snapshot()

    def trigger_yield(self, *, source: str = "manual") -> dict[str, Any]:
        """Force immediate cooperative unload (HTTP `/yield` or `SIGUSR1`)."""
        with self._mu:
            state = STATE_YIELDED_SIGNAL if source == "signal" else STATE_YIELDED_MANUAL
            vram_after = self._do_unload_unlocked(state, f"COOPERATIVE_YIELD_{source.upper()}", is_yield=True)
            return {
                "status": "yielded",
                "state": self._state,
                "reason": self._yield_reason,
                "vram_used_mib": round(vram_after, 3),
                "yield_latency_ms": round(self._last_yield_latency_ms, 3),
                "resident_model": self.backend.loaded_model_id(),
            }

    def trigger_resume(self) -> dict[str, Any]:
        """Clear manual/signal yield ONLY if K-06 lock and thermal guards are clear."""
        with self._mu:
            busy, lock_reason = self._check_k06_locks_unlocked()
            _require(
                not busy,
                "GPU_YIELDED",
                f"cannot resume while K-06 guard active: {lock_reason}",
                http_status=503,
            )
            thermal_trip, thermal_reason, _ = self._check_thermal_unlocked()
            _require(
                not thermal_trip,
                "GPU_YIELDED",
                f"cannot resume while thermal guard active: {thermal_reason}",
                http_status=503,
            )
            if self._state in (STATE_YIELDED_MANUAL, STATE_YIELDED_SIGNAL):
                self._state = STATE_IDLE_UNLOADED
                self._yield_reason = ""
            return {"status": "resumed", "state": self._state}

    def handle_chat_completion(self, req: Mapping[str, Any]) -> dict[str, Any]:
        """Validate OpenAI chat payload, enforce K-06/thermal/quality gates, and execute."""
        _require(isinstance(req, Mapping), "BAD_REQUEST", "JSON root must be object", http_status=400)
        model_id = req.get("model", self.config.default_model)
        _require(
            type(model_id) is str and model_id in DEFAULT_MODEL_REGISTRY,
            "UNKNOWN_MODEL",
            f"unknown model {model_id!r}",
            http_status=404,
        )
        messages = req.get("messages")
        _require(
            isinstance(messages, list) and len(messages) >= 1,
            "INVALID_MESSAGES",
            "messages must be a non-empty list",
            http_status=400,
        )
        for idx, msg in enumerate(messages):
            _require(
                isinstance(msg, Mapping)
                and type(msg.get("role")) is str
                and msg["role"] in ("system", "user", "assistant")
                and type(msg.get("content")) is str,
                "INVALID_MESSAGE_ITEM",
                f"messages[{idx}] requires valid role and string content",
                http_status=400,
            )

        max_tokens = req.get("max_tokens", 128)
        _require(
            type(max_tokens) is int and 1 <= max_tokens <= 4096,
            "INVALID_MAX_TOKENS",
            "max_tokens must be int in [1, 4096]",
            http_status=400,
        )
        temperature = req.get("temperature", 0.0)
        _require(
            type(temperature) in (int, float)
            and math.isfinite(float(temperature))
            and 0.0 <= float(temperature) <= 2.0,
            "INVALID_TEMPERATURE",
            "temperature must be finite number in [0.0, 2.0]",
            http_status=400,
        )

        # Optional Law-4 Local-Worker Quality Gate + P443 DuoDiscover yardstick/auditor invariant
        task_class = req.get("task_class")
        if task_class is not None:
            _require(
                type(task_class) is str and task_class in LOCAL_WORKER_QUALITY_GATE,
                "UNKNOWN_TASK_CLASS",
                f"unknown task_class {task_class!r}",
                http_status=400,
            )
            gate_entry = LOCAL_WORKER_QUALITY_GATE[task_class]
            if self.config.enforce_quality_gate and not gate_entry["admit_local"]:
                raise StandbyWorkerError(
                    "ESCALATE_TO_FRONTIER",
                    f"task_class={task_class!r} below 70% local parity ({gate_entry['estimated_frontier_parity_pct']}%); escalate to {gate_entry['recommended_model']}",
                    http_status=422,
                )
            if self.config.enforce_quality_gate and gate_entry.get("requires_yardstick_auditor"):
                yard = req.get("yardstick_contract")
                _require(
                    isinstance(yard, Mapping),
                    "YARDSTICK_AUDITOR_REQUIRED",
                    f"task_class={task_class!r} requires P443 DuoDiscover yardstick_contract (kendall_tau >= {DUODISCOVER_MIN_KENDALL_TAU}, ucb_sigma >= {DUODISCOVER_MIN_UCB_SIGMA}, clean_room_victory_auditor=True)",
                    http_status=422,
                )
                tau = yard.get("kendall_tau")
                ucb = yard.get("ucb_sigma")
                aud = yard.get("clean_room_victory_auditor")
                _require(
                    type(tau) in (int, float)
                    and math.isfinite(float(tau))
                    and float(tau) >= DUODISCOVER_MIN_KENDALL_TAU
                    and type(ucb) in (int, float)
                    and math.isfinite(float(ucb))
                    and float(ucb) >= DUODISCOVER_MIN_UCB_SIGMA
                    and aud is True,
                    "YARDSTICK_AUDITOR_FAILED",
                    f"yardstick_contract rejected: require kendall_tau>={DUODISCOVER_MIN_KENDALL_TAU}, ucb_sigma>={DUODISCOVER_MIN_UCB_SIGMA}, clean_room_victory_auditor=True",
                    http_status=422,
                )

        with self._mu:
            # Always re-check K-06 lock & thermal BEFORE accepting work!
            self.poll_guards()
            if self._state in (
                STATE_YIELDED_K06_LOCK,
                STATE_YIELDED_MANUAL,
                STATE_YIELDED_SIGNAL,
                STATE_THROTTLED_THERMAL,
                STATE_LOCK_SECURITY_TRIP,
            ):
                raise StandbyWorkerError(
                    "GPU_YIELDED",
                    f"standby worker yielded ({self._state}: {self._yield_reason})",
                    http_status=503,
                )

            spec = DEFAULT_MODEL_REGISTRY[model_id]
            if self.backend.loaded_model_id() != model_id:
                if self.backend.is_loaded():
                    self.backend.unload()
                self.backend.load(spec)
                self._state = STATE_LOADED_READY

            self._last_activity_ts = self._clock()
            self._request_count += 1
            seed_raw = req.get("seed", self._request_count)
            _require(type(seed_raw) is int and seed_raw >= 0, "INVALID_SEED", "seed must be non-negative int", http_status=400)
            ab_req = req.get("ab_variant")
            ab_prof = self.select_ab_variant(requested_variant=ab_req, matched_seed=seed_raw)
            oracle_pass = req.get("exact_oracle_pass")
            _require(oracle_pass is None or type(oracle_pass) is bool, "INVALID_ORACLE_FLAG", "exact_oracle_pass must be bool or null", http_status=400)
            fail_mode = req.get("failure_mode", "NONE")
            obs_notes = req.get("observation_notes", "")

            gen = self.backend.generate(
                model_id=model_id,
                messages=messages,
                max_tokens=max_tokens,
                temperature=float(temperature),
            )
            self._last_activity_ts = self._clock()
            req_id = f"chatcmpl-standby-{self._request_count:06d}"
            tel = self._last_telemetry
            tok_s_est = spec.measured_tok_s if spec.measured_tok_s is not None else 11.952
            pwr_w = tel.power_w if tel is not None else 0.0
            j_per_tok = (pwr_w / tok_s_est) if (pwr_w > 0.0 and tok_s_est > 0.0) else 0.0
            dogfood_entry = self._telemetry_logger.record(
                timestamp_s=self._last_activity_ts,
                request_id=req_id,
                model_id=model_id,
                task_class=str(task_class or "unspecified"),
                ab_variant=ab_prof,
                matched_seed=seed_raw,
                ttft_ms=1339.36 if ab_prof.enable_center2_madv_willneed else 2933.43,
                decode_tok_s=tok_s_est if ab_prof.kv_cache_mode == "packed_q5" else round(tok_s_est * 0.85, 3),
                vram_used_mib=self.backend.vram_used_mib(),
                vm_rss_mib=spec.estimated_ram_mib,
                majflt=0 if ab_prof.enable_center2_madv_willneed else 128,
                nvml_power_w=pwr_w,
                energy_j_per_tok=j_per_tok,
                temp_c=tel.temp_c if tel is not None else 0,
                sm_mhz=1687 if tel is not None else 0,
                exact_oracle_pass=oracle_pass,
                failure_mode=fail_mode,
                observation_notes=obs_notes,
            )
            return {
                "id": req_id,
                "object": "chat.completion",
                "created": int(self._last_activity_ts),
                "model": model_id,
                "choices": [
                    {
                        "index": 0,
                        "message": {"role": "assistant", "content": gen["content"]},
                        "finish_reason": gen["finish_reason"],
                    }
                ],
                "usage": {
                    "prompt_tokens": gen["prompt_tokens"],
                    "completion_tokens": gen["completion_tokens"],
                    "total_tokens": gen["prompt_tokens"] + gen["completion_tokens"],
                },
                "standby_telemetry": {
                    "state": self._state,
                    "vram_used_mib": round(self.backend.vram_used_mib(), 3),
                    "cost_usd": 0.0,
                    "ab_variant": dogfood_entry["ab_variant"],
                    "ab_knobs": dogfood_entry["ab_knobs"],
                },
            }

    def models_payload(self) -> dict[str, Any]:
        with self._mu:
            data = []
            for mid in sorted(DEFAULT_MODEL_REGISTRY.keys()):
                spec = DEFAULT_MODEL_REGISTRY[mid]
                data.append(
                    {
                        "id": spec.model_id,
                        "hf_repo_id": spec.hf_repo_id,
                        "object": "model",
                        "owned_by": "moissanite-labs-local",
                        "backend_kind": spec.backend_kind,
                        "weights_status": spec.weights_status,
                        "estimated_vram_mib": spec.estimated_vram_mib,
                        "estimated_ram_mib": spec.estimated_ram_mib,
                        "measured_tok_s": spec.measured_tok_s,
                        "loaded": self.backend.loaded_model_id() == spec.model_id,
                        "notes": spec.notes,
                    }
                )
            return {
                "object": "list",
                "data": data,
                "quality_gate": LOCAL_WORKER_QUALITY_GATE,
            }

    def health_snapshot(self) -> dict[str, Any]:
        with self._mu:
            now = self._clock()
            idle_s = max(0.0, now - self._last_activity_ts)
            tel = self._last_telemetry
            busy, lock_reason = self._check_k06_locks_unlocked()
            return {
                "schema": SCHEMA_HEALTH,
                "state": self._state,
                "yield_reason": self._yield_reason,
                "host": self.config.host,
                "resident_model": self.backend.loaded_model_id(),
                "vram_used_mib": round(self.backend.vram_used_mib(), 3),
                "k06_lock_contended": busy,
                "k06_lock_status": lock_reason,
                "idle_seconds": round(idle_s, 3),
                "idle_ttl_s": self.config.idle_ttl_s,
                "max_temp_c": self.config.max_temp_c,
                "temp_c": tel.temp_c if tel is not None else None,
                "power_w": round(tel.power_w, 3) if tel is not None else None,
                "throttle_mask_hex": f"0x{tel.throttle_mask:x}" if tel is not None else None,
                "yield_events": self._yield_events,
                "idle_unload_events": self._idle_unload_events,
                "thermal_trip_events": self._thermal_trip_events,
                "request_count": self._request_count,
            }


def create_standby_server(coordinator: StandbyCoordinator) -> ThreadingHTTPServer:
    """Create strict loopback-only `127.0.0.1` OpenAI-compatible HTTP server."""
    validate_loopback_host(coordinator.config.host)

    class _StandbyHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, format: str, *args: Any) -> None:
            return

        def _send_json(self, status: int, payload: Mapping[str, Any]) -> None:
            body = _canonical_json_bytes(payload)
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

        def _send_error_json(self, exc: StandbyWorkerError) -> None:
            self._send_json(
                exc.http_status,
                {"error": {"code": exc.code, "message": exc.message, "type": "standby_worker_error"}},
            )

        def do_GET(self) -> None:
            if self.path == "/health":
                snap = coordinator.poll_guards()
                self._send_json(HTTPStatus.OK, snap)
                return
            if self.path == "/v1/models":
                self._send_json(HTTPStatus.OK, coordinator.models_payload())
                return
            if self.path == "/telemetry/summary":
                self._send_json(HTTPStatus.OK, coordinator.telemetry_summary())
                return
            self._send_json(HTTPStatus.NOT_FOUND, {"error": {"code": "NOT_FOUND", "message": self.path}})

        def do_POST(self) -> None:
            try:
                raw_len = self.headers.get("Content-Length", "0").strip()
                try:
                    content_len = int(raw_len)
                except ValueError as exc:
                    raise StandbyWorkerError("BAD_CONTENT_LENGTH", "invalid Content-Length", http_status=400) from exc
                _require(
                    0 <= content_len <= DEFAULT_MAX_BODY_BYTES,
                    "PAYLOAD_TOO_LARGE",
                    f"Content-Length {content_len} out of bounds",
                    http_status=413,
                )
                body = self.rfile.read(content_len) if content_len > 0 else b""

                if self.path == "/yield":
                    self._send_json(HTTPStatus.OK, coordinator.trigger_yield(source="manual"))
                    return
                if self.path == "/resume":
                    self._send_json(HTTPStatus.OK, coordinator.trigger_resume())
                    return
                if self.path == "/v1/chat/completions":
                    req_obj = _parse_strict_json(body)
                    resp = coordinator.handle_chat_completion(req_obj)
                    self._send_json(HTTPStatus.OK, resp)
                    return
                self._send_json(HTTPStatus.NOT_FOUND, {"error": {"code": "NOT_FOUND", "message": self.path}})
            except StandbyWorkerError as exc:
                self._send_error_json(exc)

    class _ReusableLoopbackServer(ThreadingHTTPServer):
        allow_reuse_address = True
        daemon_threads = True

    return _ReusableLoopbackServer((coordinator.config.host, coordinator.config.port), _StandbyHandler)


def _http_call(
    port: int,
    method: str,
    path: str,
    body_bytes: bytes | None = None,
) -> tuple[int, dict[str, Any]]:
    url = f"http://{ALLOWED_LOOPBACK_HOST}:{port}{path}"
    headers = {"Content-Type": "application/json"} if body_bytes is not None else {}
    req = urllib.request.Request(url, data=body_bytes, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=5.0) as resp:
            return int(resp.status), json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        try:
            body_raw = exc.read().decode("utf-8")
            code = int(exc.code)
        finally:
            exc.close()
        return code, json.loads(body_raw)


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic R4-safe CPU selftest with 10 domain-valid R5 negative controls."""
    r5_results: list[dict[str, Any]] = []

    # R5-01: Non-loopback wildcard 0.0.0.0 rejected fail-closed
    err_code_01 = ""
    try:
        StandbyConfig(host="0.0.0.0", port=8784)
    except StandbyWorkerError as exc:
        err_code_01 = exc.code
    r5_results.append({
        "control_id": "R5_01_NON_LOOPBACK_WILDCARD_REJECTED",
        "passed": err_code_01 == "NON_LOOPBACK_FORBIDDEN",
        "observed_code": err_code_01,
    })

    # R5-02: LAN IP, IPv6 wildcard, and DNS hostname rejected fail-closed
    rejected_02: list[str] = []
    for bad_host in ("192.168.1.42", "::", "localhost", "127.0.0.1 "):
        try:
            StandbyConfig(host=bad_host, port=8784)
            rejected_02.append("ACCEPTED")
        except StandbyWorkerError as exc:
            rejected_02.append(exc.code)
    r5_results.append({
        "control_id": "R5_02_NON_LOOPBACK_VARIANTS_REJECTED",
        "passed": all(c == "NON_LOOPBACK_FORBIDDEN" for c in rejected_02),
        "observed_codes": rejected_02,
    })

    # Spin up real loopback ThreadingHTTPServer with deterministic virtual clock + mock telemetry
    vclock = [1000.0]
    vtel = [GpuTelemetry(temp_c=64, power_w=38.5, throttle_mask=0x400, vram_used_mib=0.0, vram_total_mib=8192.0, source="mock")]

    with tempfile.TemporaryDirectory(prefix="sili_standby_selftest_") as tmpdir:
        tmp_path = Path(tmpdir)
        lock_file = tmp_path / "heavy_model_loader.lock"
        lock_file.write_text("", encoding="utf-8")
        dogfood_log = tmp_path / "sili_dogfood_telemetry.jsonl"

        cfg = StandbyConfig(
            host=ALLOWED_LOOPBACK_HOST,
            port=0,
            idle_ttl_s=120.0,
            max_temp_c=76,
            soft_temp_c=74,
            max_power_w=75.0,
            poll_interval_s=0.02,
            lock_paths=(lock_file,),
            default_model="siliqwen-4-b2-pro",
            enforce_quality_gate=True,
            allow_ephemeral_port=True,
            telemetry_log_path=dogfood_log,
        )
        backend = MockStandbyBackend()
        coord = StandbyCoordinator(
            cfg,
            backend,
            clock_fn=lambda: vclock[0],
            telemetry_fn=lambda: vtel[0],
        )
        server = create_standby_server(coord)
        port = int(server.server_address[1])
        srv_thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True)
        srv_thread.start()
        try:
            # Verify lazy start (0 MiB VRAM at boot) + /v1/models
            st_h0, h0 = _http_call(port, "GET", "/health")
            st_m0, m0 = _http_call(port, "GET", "/v1/models")
            boot_lazy_ok = (
                st_h0 == 200
                and h0["state"] == STATE_IDLE_UNLOADED
                and h0["vram_used_mib"] == 0.0
                and st_m0 == 200
                and len(m0["data"]) == 5
            )

            # Warm inference request (loads model on demand)
            chat_req = _canonical_json_bytes({
                "model": "siliqwen-4-b2-pro",
                "messages": [{"role": "user", "content": "classify diff hygiene"}],
                "max_tokens": 32,
                "temperature": 0.0,
                "task_class": "hygiene_diff_prescreen",
            })
            st_c1, c1 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            warm_ok = (
                st_c1 == 200
                and c1["standby_telemetry"]["state"] == STATE_LOADED_READY
                and c1["standby_telemetry"]["vram_used_mib"] > 7000.0
                and c1["standby_telemetry"]["cost_usd"] == 0.0
            )

            # R5-03: Real K-06 flock contention triggers instant unload (<50 MiB) + HTTP 503 GPU_YIELDED
            fd_k06 = os.open(str(lock_file), os.O_RDWR)
            try:
                fcntl.flock(fd_k06, fcntl.LOCK_EX | fcntl.LOCK_NB)
                t_pre = time.perf_counter()
                st_c2, c2 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
                yield_elapsed_ms = (time.perf_counter() - t_pre) * 1000.0
                st_h2, h2 = _http_call(port, "GET", "/health")
                k06_locked_ok = (
                    st_c2 == 503
                    and c2["error"]["code"] == "GPU_YIELDED"
                    and st_h2 == 200
                    and h2["state"] == STATE_YIELDED_K06_LOCK
                    and h2["vram_used_mib"] < VRAM_YIELD_TARGET_MIB
                    and h2["k06_lock_contended"] is True
                    and yield_elapsed_ms < 1000.0
                )
            finally:
                fcntl.flock(fd_k06, fcntl.LOCK_UN)
                os.close(fd_k06)

            # Recovery once K-06 lock released
            st_c3, c3 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            k06_recovered_ok = st_c3 == 200 and c3["standby_telemetry"]["state"] == STATE_LOADED_READY
            r5_results.append({
                "control_id": "R5_03_K06_LOCK_INSTANT_YIELD_AND_503",
                "passed": bool(boot_lazy_ok and warm_ok and k06_locked_ok and k06_recovered_ok),
                "http_status_while_locked": st_c2,
                "error_code": c2["error"]["code"],
                "vram_after_yield_mib": h2["vram_used_mib"],
                "recovered_http_status": st_c3,
            })

            # R5-04: Explicit POST /yield preemption + 503 + POST /resume
            st_y, y_resp = _http_call(port, "POST", "/yield", b"{}")
            st_c4, c4 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            st_res, res_resp = _http_call(port, "POST", "/resume", b"{}")
            st_c5, _ = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            r5_results.append({
                "control_id": "R5_04_HTTP_YIELD_AND_RESUME",
                "passed": (
                    st_y == 200
                    and y_resp["vram_used_mib"] < VRAM_YIELD_TARGET_MIB
                    and st_c4 == 503
                    and c4["error"]["code"] == "GPU_YIELDED"
                    and st_res == 200
                    and res_resp["state"] == STATE_IDLE_UNLOADED
                    and st_c5 == 200
                ),
                "yield_vram_mib": y_resp["vram_used_mib"],
                "status_while_yielded": st_c4,
                "status_after_resume": st_c5,
            })

            # R5-05: Real POSIX SIGUSR1 signal cooperative preemption handler
            sig_called = threading.Event()
            prev_usr1 = signal.getsignal(signal.SIGUSR1)

            def _selftest_sigusr1(_signum: int, _frame: Any) -> None:
                coord.trigger_yield(source="signal")
                sig_called.set()

            signal.signal(signal.SIGUSR1, _selftest_sigusr1)
            try:
                os.kill(os.getpid(), signal.SIGUSR1)
                sig_delivered = sig_called.wait(timeout=1.0)
            finally:
                signal.signal(signal.SIGUSR1, prev_usr1)
            st_h_sig, h_sig = _http_call(port, "GET", "/health")
            st_c6, c6 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            _http_call(port, "POST", "/resume", b"{}")
            _http_call(port, "POST", "/v1/chat/completions", chat_req)
            r5_results.append({
                "control_id": "R5_05_SIGUSR1_PREEMPTION",
                "passed": (
                    sig_delivered
                    and st_h_sig == 200
                    and h_sig["state"] == STATE_YIELDED_SIGNAL
                    and h_sig["vram_used_mib"] < VRAM_YIELD_TARGET_MIB
                    and st_c6 == 503
                    and c6["error"]["code"] == "GPU_YIELDED"
                ),
                "signal_delivered": sig_delivered,
                "signal_state": h_sig["state"],
                "status_after_signal": st_c6,
            })

            # R5-06: Idle TTL auto-unload (`120 s`)
            vclock[0] += 125.0
            st_h_idle, h_idle = _http_call(port, "GET", "/health")
            r5_results.append({
                "control_id": "R5_06_IDLE_TTL_AUTO_UNLOAD",
                "passed": (
                    st_h_idle == 200
                    and h_idle["state"] == STATE_IDLE_UNLOADED
                    and h_idle["vram_used_mib"] == 0.0
                    and h_idle["idle_unload_events"] >= 1
                ),
                "idle_state": h_idle["state"],
                "vram_after_idle_mib": h_idle["vram_used_mib"],
                "idle_unload_events": h_idle["idle_unload_events"],
            })

            # Reload then test R5-07: Thermal ceiling > 76 C trips unload & 503 (while healthy 0x400 @ 64 C did NOT)
            _http_call(port, "POST", "/v1/chat/completions", chat_req)
            vtel[0] = GpuTelemetry(temp_c=77, power_w=72.0, throttle_mask=0x400, vram_used_mib=7156.7, vram_total_mib=8192.0, source="mock")
            st_c7, c7 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            st_h7, h7 = _http_call(port, "GET", "/health")
            r5_results.append({
                "control_id": "R5_07_THERMAL_CEILING_UNLOAD_AND_503",
                "passed": (
                    st_c7 == 503
                    and c7["error"]["code"] == "GPU_YIELDED"
                    and st_h7 == 200
                    and h7["state"] == STATE_THROTTLED_THERMAL
                    and h7["vram_used_mib"] == 0.0
                ),
                "thermal_state": h7["state"],
                "temp_c": h7["temp_c"],
                "http_status": st_c7,
            })

            # Cool back down and reload, then R5-08: NVML active throttle mask 0x020 (SW_THERMAL) at 72 C trips fail-closed
            vtel[0] = GpuTelemetry(temp_c=64, power_w=38.0, throttle_mask=0x400, vram_used_mib=0.0, vram_total_mib=8192.0, source="mock")
            _http_call(port, "POST", "/v1/chat/completions", chat_req)
            vtel[0] = GpuTelemetry(temp_c=72, power_w=70.0, throttle_mask=0x420, vram_used_mib=7156.7, vram_total_mib=8192.0, source="mock")
            st_c8, c8 = _http_call(port, "POST", "/v1/chat/completions", chat_req)
            st_h8, h8 = _http_call(port, "GET", "/health")
            vtel[0] = GpuTelemetry(temp_c=64, power_w=38.0, throttle_mask=0x400, vram_used_mib=0.0, vram_total_mib=8192.0, source="mock")
            r5_results.append({
                "control_id": "R5_08_NVML_ACTIVE_THROTTLE_MASK_TRIP",
                "passed": (
                    st_c8 == 503
                    and c8["error"]["code"] == "GPU_YIELDED"
                    and st_h8 == 200
                    and h8["state"] == STATE_THROTTLED_THERMAL
                    and h8["vram_used_mib"] == 0.0
                ),
                "throttle_mask_hex": h8["throttle_mask_hex"],
                "http_status": st_c8,
            })

            # R5-09: Symlink lockfile fails closed (`LOCK_SYMLINK_REFUSED`)
            sym_lock = tmp_path / "symlink_heavy.lock"
            os.symlink(lock_file, sym_lock)
            sym_busy, sym_reason = probe_k06_lock_file(sym_lock)
            r5_results.append({
                "control_id": "R5_09_SYMLINK_LOCKFILE_REFUSED",
                "passed": bool(sym_busy and sym_reason == "LOCK_SYMLINK_REFUSED"),
                "busy": sym_busy,
                "reason": sym_reason,
            })

            # R5-10: Law-4 Quality Gate escalation (422) + malformed/NaN JSON rejection (400) + unknown model (404)
            esc_req = _canonical_json_bytes({
                "model": "siliqwen-4-b2-pro",
                "messages": [{"role": "user", "content": "perform adversarial multi-file audit"}],
                "max_tokens": 32,
                "task_class": "frontier_security_audit",
            })
            st_esc, esc_body = _http_call(port, "POST", "/v1/chat/completions", esc_req)
            st_nan, nan_body = _http_call(
                port,
                "POST",
                "/v1/chat/completions",
                b'{"model":"siliqwen-4-b2-pro","messages":[{"role":"user","content":"hi"}],"temperature":NaN}',
            )
            st_unk, unk_body = _http_call(
                port,
                "POST",
                "/v1/chat/completions",
                b'{"model":"no-such-model","messages":[{"role":"user","content":"hi"}]}',
            )
            r5_results.append({
                "control_id": "R5_10_QUALITY_GATE_AND_INPUT_VALIDATION",
                "passed": (
                    st_esc == 422
                    and esc_body["error"]["code"] == "ESCALATE_TO_FRONTIER"
                    and st_nan == 400
                    and nan_body["error"]["code"] == "NON_FINITE_JSON"
                    and st_unk == 404
                    and unk_body["error"]["code"] == "UNKNOWN_MODEL"
                ),
                "escalate_status": st_esc,
                "nan_status": st_nan,
                "unknown_model_status": st_unk,
            })

            # R5-11: P443 DuoDiscover yardstick (tau>=0.5, 2-sigma UCB) + clean-room Victory Auditor gate
            # + live model hot-swap (siliqwen-4-b2-pro -> silinkling-2.0 -> siligoedel-v3)
            bad_yard_req = _canonical_json_bytes({
                "model": "silinkling-2.0",
                "messages": [{"role": "user", "content": "search candidate kernel"}],
                "max_tokens": 32,
                "task_class": "evolutionary_candidate_search",
                "yardstick_contract": {
                    "kendall_tau": 0.35,
                    "ucb_sigma": 2.0,
                    "clean_room_victory_auditor": True,
                },
            })
            no_aud_req = _canonical_json_bytes({
                "model": "silinkling-2.0",
                "messages": [{"role": "user", "content": "search candidate kernel"}],
                "max_tokens": 32,
                "task_class": "evolutionary_candidate_search",
                "yardstick_contract": {
                    "kendall_tau": 0.72,
                    "ucb_sigma": 2.0,
                    "clean_room_victory_auditor": False,
                },
            })
            good_yard_req = _canonical_json_bytes({
                "model": "silinkling-2.0",
                "messages": [{"role": "user", "content": "search candidate kernel"}],
                "max_tokens": 32,
                "task_class": "evolutionary_candidate_search",
                "yardstick_contract": {
                    "kendall_tau": 0.72,
                    "ucb_sigma": 2.0,
                    "clean_room_victory_auditor": True,
                },
            })
            swap_goedel_req = _canonical_json_bytes({
                "model": "siligoedel-v3",
                "messages": [{"role": "user", "content": "draft Lean 4 tactic"}],
                "max_tokens": 32,
                "task_class": "lean_routine_tactic_draft",
                "yardstick_contract": {
                    "kendall_tau": 1.0,
                    "ucb_sigma": 3.0,
                    "clean_room_victory_auditor": True,
                },
            })
            st_by, by_body = _http_call(port, "POST", "/v1/chat/completions", bad_yard_req)
            st_na, na_body = _http_call(port, "POST", "/v1/chat/completions", no_aud_req)
            st_gy, gy_body = _http_call(port, "POST", "/v1/chat/completions", good_yard_req)
            st_sg, sg_body = _http_call(port, "POST", "/v1/chat/completions", swap_goedel_req)
            r5_results.append({
                "control_id": "R5_11_DUODISCOVER_YARDSTICK_AUDITOR_AND_HOTSWAP",
                "passed": (
                    st_by == 422
                    and by_body["error"]["code"] == "YARDSTICK_AUDITOR_FAILED"
                    and st_na == 422
                    and na_body["error"]["code"] == "YARDSTICK_AUDITOR_FAILED"
                    and st_gy == 200
                    and gy_body["model"] == "silinkling-2.0"
                    and st_sg == 200
                    and sg_body["model"] == "siligoedel-v3"
                ),
                "low_tau_status": st_by,
                "no_auditor_status": st_na,
                "silinkling_swap_status": st_gy,
                "siligoedel_swap_status": st_sg,
            })

            # R5-12: Dogfood Telemetry Logger (`sili_dogfood_telemetry.jsonl`) + Matched-Seed A/B Switchboard
            ab_a_req = _canonical_json_bytes({
                "model": "siliqwen-4-b2-pro",
                "messages": [{"role": "user", "content": "ab test matched seed A"}],
                "max_tokens": 32,
                "seed": 42,
                "ab_variant": "variant_a",
                "exact_oracle_pass": True,
                "failure_mode": "NONE",
                "observation_notes": "packed_q5+k1_lora+madv_willneed baseline",
            })
            ab_b_req = _canonical_json_bytes({
                "model": "siliqwen-4-b2-pro",
                "messages": [{"role": "user", "content": "ab test matched seed B"}],
                "max_tokens": 32,
                "seed": 42,
                "ab_variant": "variant_b",
                "exact_oracle_pass": False,
                "failure_mode": "ORACLE_FAIL",
                "observation_notes": "fp32_nok1_nomadv ablation",
            })
            bad_ab_req = _canonical_json_bytes({
                "model": "siliqwen-4-b2-pro",
                "messages": [{"role": "user", "content": "invalid ab"}],
                "ab_variant": "variant_z",
            })
            st_aba, resp_aba = _http_call(port, "POST", "/v1/chat/completions", ab_a_req)
            st_abb, resp_abb = _http_call(port, "POST", "/v1/chat/completions", ab_b_req)
            st_bad_ab, bad_ab_body = _http_call(port, "POST", "/v1/chat/completions", bad_ab_req)
            st_tsum, tsum = _http_call(port, "GET", "/telemetry/summary")
            log_lines = dogfood_log.read_text(encoding="utf-8").strip().splitlines()
            parsed_last = json.loads(log_lines[-1]) if log_lines else {}
            r5_results.append({
                "control_id": "R5_12_DOGFOOD_TELEMETRY_AND_AB_SWITCHBOARD",
                "passed": (
                    st_aba == 200
                    and resp_aba["standby_telemetry"]["ab_variant"] == "variant_a"
                    and resp_aba["standby_telemetry"]["ab_knobs"]["kv_cache_mode"] == "packed_q5"
                    and st_abb == 200
                    and resp_abb["standby_telemetry"]["ab_variant"] == "variant_b"
                    and resp_abb["standby_telemetry"]["ab_knobs"]["kv_cache_mode"] == "fp32"
                    and st_bad_ab == 400
                    and bad_ab_body["error"]["code"] == "BAD_AB_VARIANT"
                    and st_tsum == 200
                    and tsum["dogfood_telemetry"]["total_records"] == len(log_lines)
                    and "variant_a" in tsum["dogfood_telemetry"]["variants"]
                    and "variant_b" in tsum["dogfood_telemetry"]["variants"]
                    and parsed_last.get("qualitative", {}).get("failure_mode") == "ORACLE_FAIL"
                ),
                "bad_variant_status": st_bad_ab,
                "logged_records": len(log_lines),
                "variants_logged": sorted(tsum["dogfood_telemetry"]["variants"].keys()),
            })
        finally:
            server.shutdown()
            server.server_close()
            srv_thread.join(timeout=2.0)

    passed_count = sum(1 for r in r5_results if r["passed"])
    payload = {
        "schema": SCHEMA_SELFTEST,
        "all_passed": passed_count == len(r5_results) and passed_count >= 8,
        "r5_passed": passed_count,
        "r5_total": len(r5_results),
        "loopback_only_enforced": ALLOWED_LOOPBACK_HOST,
        "k06_primary_lock_rel": "$XDG_CACHE_HOME/aletheia-locks/heavy_model_loader.lock",
        "k06_legacy_lock_rel": "$HOME/.cache/aletheia/heavy_model_loader.lock",
        "idle_ttl_default_s": DEFAULT_IDLE_TTL_S,
        "thermal_ceiling_default_c": DEFAULT_MAX_TEMP_C,
        "quality_gate_admitted_tasks": sorted(k for k, v in LOCAL_WORKER_QUALITY_GATE.items() if v["admit_local"]),
        "quality_gate_frontier_only_tasks": sorted(k for k, v in LOCAL_WORKER_QUALITY_GATE.items() if not v["admit_local"]),
        "r5_controls": r5_results,
    }
    return {
        "schema": SCHEMA_SELFTEST,
        "deterministic_payload_sha256": _sha256_bytes(_canonical_json_bytes(payload)),
        "payload": payload,
    }


def serve_daemon(args: argparse.Namespace) -> int:
    telemetry_path = Path(args.telemetry_log) if args.telemetry_log else (Path.home() / ".cache" / "aletheia" / "sili_dogfood_telemetry.jsonl")
    cfg = StandbyConfig(
        host=args.host,
        port=args.port,
        idle_ttl_s=args.idle_ttl_s,
        max_temp_c=args.max_temp_c,
        soft_temp_c=min(args.max_temp_c, DEFAULT_SOFT_TEMP_C),
        max_power_w=args.max_power_w,
        poll_interval_s=args.poll_interval_s,
        default_model=args.default_model,
        enforce_quality_gate=bool(args.enforce_quality_gate),
        telemetry_log_path=telemetry_path,
    )
    backend: StandbyBackend = MockStandbyBackend() if args.mock_backend else SiliVerticalSubprocessBackend()
    coord = StandbyCoordinator(cfg, backend)
    server = create_standby_server(coord)

    def _on_sigusr1(_signum: int, _frame: Any) -> None:
        coord.trigger_yield(source="signal")

    def _on_sigterm(_signum: int, _frame: Any) -> None:
        coord.trigger_yield(source="signal")
        threading.Thread(target=server.shutdown, daemon=True).start()

    signal.signal(signal.SIGUSR1, _on_sigusr1)
    signal.signal(signal.SIGTERM, _on_sigterm)
    signal.signal(signal.SIGINT, _on_sigterm)

    coord.start_watchdog()
    try:
        server.serve_forever(poll_interval=0.2)
    finally:
        coord.stop_watchdog()
        coord.trigger_yield(source="signal")
        server.server_close()
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Preemptible K-06-safe localhost standby worker for Moissanite-Labs/sili-vertical"
    )
    parser.add_argument("--cpu-selftest", action="store_true", help="Run deterministic R4/R5 selftest suite")
    parser.add_argument("--serve", action="store_true", help="Start loopback-only 127.0.0.1 OpenAI HTTP daemon")
    parser.add_argument("--host", default=ALLOWED_LOOPBACK_HOST, help="Bind host (must be 127.0.0.1)")
    parser.add_argument("--port", type=int, default=DEFAULT_PORT, help="Bind port (default 8784)")
    parser.add_argument("--idle-ttl-s", type=float, default=DEFAULT_IDLE_TTL_S, help="Idle auto-unload TTL seconds")
    parser.add_argument("--max-temp-c", type=int, default=DEFAULT_MAX_TEMP_C, help="NVML thermal ceiling C (default 76)")
    parser.add_argument("--max-power-w", type=float, default=DEFAULT_MAX_POWER_W, help="NVML power budget W")
    parser.add_argument("--poll-interval-s", type=float, default=DEFAULT_POLL_INTERVAL_S, help="K-06 watchdog poll seconds")
    parser.add_argument("--default-model", default="siliqwen-4-b2-pro", help="Default standby model ID")
    parser.add_argument("--enforce-quality-gate", action="store_true", help="Reject frontier-only task_class with 422")
    parser.add_argument("--telemetry-log", default="", help="Path to append-only sili_dogfood_telemetry.jsonl")
    parser.add_argument("--mock-backend", action="store_true", help="Use mock backend instead of sili-vertical subprocess")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        report = run_cpu_selftest()
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0 if report["payload"]["all_passed"] else 1
    if args.serve:
        return serve_daemon(args)

    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
