#!/usr/bin/env python3
"""Zero-secret White Circle HALO REST API client for Aletheia & Expedition workflows.

Reads the White Circle API key strictly in-memory from
``$HOME/Documents/aletheia/setup/chabi/halo.txt`` via ``os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK``
and ``encoding="utf-8-sig"``, authenticates via ``Authorization: Bearer`` and
``whitecircle-version: 2026-06-01`` headers, and enforces zero secret printing/logging,
``H4`` zero-Claude model discipline, ``#327`` token-bucket event pacing (``<= 5 events/s``
promo tier default), and ``#322`` assistant tool-call schema guards.

Note: White Circle's ``$500`` API (``https://us.whitecircle.com`` / ``https://eu.whitecircle.com``)
is a Policy/Guardrail Verification API (``/api/usage``, ``/api/policy/*``, ``/api/metric/*``,
``/api/condition/*``, ``/api/event``, ``/api/events``, ``/api/runs/*/graph``), NOT an LLM
chat-completion gateway (``GET /v1/models`` returns HTTP 404). Non-Claude model families for
HALO ``v1.3.0`` post-training & optimization are tracked explicitly under ``H4``.

Stdlib-only, zero bare asserts, safe under ``python3 -I -B / -I -O -B / -I -B -W error``.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import date
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence
import urllib.error
import urllib.parse
import urllib.request

API_VERSION = "2026-06-01"
API_VERSION_HEADER = "whitecircle-version"
REGION_BASE_URLS: dict[str, str] = {
    "us": "https://us.whitecircle.com",
    "eu": "https://eu.whitecircle.com",
}
DEFAULT_KEY_FILE = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "halo.txt"
DEFAULT_PROMO_BUDGET_USD = 500.0
DEFAULT_PROMO_BUDGET_MICROS = 500_000_000
DEFAULT_UNIT_RATE_MICROS = 2500
MAX_EVENTS_PER_REQUEST = 50
DEFAULT_MAX_EVENTS_PER_SEC = 5.0

_USAGE_MODALITY_SPECS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("message", ("message",)),
    ("tool", ("tool",)),
    ("agent", ("agent",)),
    ("function", ("function",)),
    ("reasoning", ("reasoning",)),
    ("artifact_image", ("artifact", "image")),
    ("artifact_video", ("artifact", "video")),
    ("artifact_website", ("artifact", "website")),
)


def _extract_modality_counts(data: dict[str, Any], *, status: int) -> dict[str, int]:
    """Extract non-negative event counts across all White Circle usage modalities."""
    artifact_root = data.get("artifact")
    if artifact_root is not None and not isinstance(artifact_root, dict):
        raise HaloAPIError(
            status,
            f"Malformed GET /api/usage payload: invalid 'artifact' container ({type(artifact_root).__name__}).",
        )
    counts: dict[str, int] = {}
    for flat_key, path in _USAGE_MODALITY_SPECS:
        node: Any = data
        for seg in path:
            if node is None:
                node = None
                break
            if not isinstance(node, dict):
                raise HaloAPIError(
                    status,
                    f"Malformed GET /api/usage payload: invalid container for '{flat_key}'.",
                )
            node = node.get(seg)
        if node is None:
            counts[flat_key] = 0
            continue
        if not isinstance(node, dict):
            raise HaloAPIError(
                status,
                f"Malformed GET /api/usage payload: modality '{flat_key}' must be an object.",
            )
        raw_count = node.get("count", 0)
        if isinstance(raw_count, bool) or not isinstance(raw_count, int) or raw_count < 0:
            raise HaloAPIError(
                status,
                f"Malformed GET /api/usage payload: invalid '{flat_key}.count' value ({type(raw_count).__name__}).",
            )
        counts[flat_key] = raw_count
    return counts

# Prefix regex used strictly for defensive redaction (matches real keys >= 10 chars,
# never touches placeholder strings like `wc-...` in documentation).
_KEY_PATTERN = re.compile(r"\bwc(?:eu)?(?:_ag_|-)[A-Za-z0-9_-]{6,}")
_META_KEY_PATTERN = re.compile(r"(?i)\bLLM\|[A-Za-z0-9|_-]{4,}")
_BEARER_PATTERN = re.compile(r"(?i)(Authorization\s*:\s*Bearer\s+)(\S+)")

# Verified from whitecircle/halo@competition (v1.3.0) human-docs/models.md & supported-matrix.md.
# Strict H4: ZERO Anthropic / Claude models allowed or present.
HALO_NON_CLAUDE_MODEL_FAMILIES: tuple[dict[str, Any], ...] = (
    {
        "family": "Gemma 4 MoE / Dense",
        "track": "ft-gemma / opt-gemma",
        "examples": ("google/gemma-4-26B-A4B-it", "google/gemma-4-31B-it"),
        "rl_support": ("online_grpo_vllm", "async_grpo_vllm", "async_grpo_sglang", "offline_grpo"),
        "notes": "BOS=2 guard required; attn_implementation=sdpa + FlexAttention sliding; H200 Flagship #1 target",
    },
    {
        "family": "Qwen4 Experimental (Qwen3.8-Flash-Next) & Qwen3.5/3.6/3",
        "track": "ft-hf / opt-hf",
        "examples": ("Qwen/Qwen4-35B-A3B", "Qwen/Qwen3.8-Flash-Next", "Qwen/Qwen3.5-35B-A3B", "Qwen/Qwen3-30B-A3B-Instruct-2507"),
        "rl_support": ("online_grpo_vllm", "async_grpo_vllm", "async_grpo_sglang", "offline_grpo"),
        "notes": "256E MoE + GDN + CPU-offloadable PLE; target for Brev sm_120a + DetReduce-Core",
    },
    {
        "family": "Meta Muse Glimmer & Muse Spark Open",
        "track": "ft-meta / opt-meta",
        "examples": ("meta-models/Muse-Glimmer-30B", "unsloth/Muse-Spark-Open-816B-A42B"),
        "rl_support": ("sft", "smpo", "dpo", "offline_grpo"),
        "notes": "Composite VLM; Co-Entry #2 Exo-MDE CST + pre-Dec-9 Meta API ($93.37 rem)",
    },
    {
        "family": "NVIDIA Nemotron-H (3.5 Super VL / Lightning)",
        "track": "ft-nemotron / opt-nemotron",
        "examples": ("nvidia/NVIDIA-Nemotron-3.5-Super-VL-120B-A12B-BF16", "nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16"),
        "rl_support": ("sft", "smpo", "offline_grpo"),
        "notes": "Hybrid Mamba-2 + gateless MoE + MTP; no online RL rollout sync",
    },
    {
        "family": "Thinking Machines Inkling-2 & Inkling-2-Mini",
        "track": "ft-inkling / opt-inkling",
        "examples": ("thinkingmachines/Inkling-2-Mini", "thinkingmachines/Inkling-2-Small"),
        "rl_support": ("sft", "offline_grpo", "async_grpo_inkling2_small_only"),
        "notes": "Looped layers 6..17 + NVFP4/MXFP8 frozen expert bank; weighted loop-depth #340",
    },
    {
        "family": "DeepSeek-V4",
        "track": "ft-hf / opt-hf",
        "examples": ("deepseek-ai/DeepSeek-V4-Flash",),
        "rl_support": ("sft", "offline_grpo"),
        "notes": "Eager attention only; no packing/padding_free",
    },
    {
        "family": "GLM-4 MoE Lite & GLM-5 Next",
        "track": "ft-hf / opt-hf",
        "examples": ("zai-org/GLM-4.7-Flash", "zai-org/GLM-5.3-Flash"),
        "rl_support": ("online_grpo_vllm", "async_grpo_vllm", "async_grpo_sglang", "offline_grpo"),
        "notes": "MLA compressed attention / VLM SDPA",
    },
    {
        "family": "OpenAI GPT-OSS",
        "track": "ft-gpt-oss / opt-gpt-oss",
        "examples": ("unsloth/gpt-oss-20b-BF16", "openai/gpt-oss-120b"),
        "rl_support": ("online_grpo_vllm", "async_grpo_vllm", "async_grpo_sglang", "offline_grpo"),
        "notes": "Trainable attention sinks; single grouped_mm #267",
    },
    {
        "family": "Mistral Small 4 & Ministral 3",
        "track": "ft-mistral / opt-mistral",
        "examples": ("mistralai/Mistral-Small-4-119B-2603", "mistralai/Ministral-3-8B-Instruct-2512-BF16"),
        "rl_support": ("sft", "offline_grpo", "async_grpo_ministral3"),
        "notes": "MLA + 128E MoE / composite VLM",
    },
)


def _redact(text: str, secret: str | None = None) -> str:
    """Scrub any White Circle key material, Meta LLM| key, or Bearer token from diagnostics."""
    out = text
    if secret:
        out = out.replace(secret, "[REDACTED_WHITECIRCLE_KEY]")
    out = _BEARER_PATTERN.sub(r"\1[REDACTED_WHITECIRCLE_KEY]", out)
    out = _META_KEY_PATTERN.sub("[REDACTED_META_KEY]", out)
    return _KEY_PATTERN.sub("[REDACTED_WHITECIRCLE_KEY]", out)


_META_KEY_PREFIX_RE = re.compile(r"^[\s\u200b\ufeff\x00]*LLM\|", re.IGNORECASE)
_KEY_STRIP_CHARS = " \t\r\n\v\f\ufeff\u200b\x00"


def _assert_not_meta_key(api_key: str) -> None:
    """R7 P1-2 + R8 P2: Strict secret-domain isolation — reject Meta Model API credentials (`LLM|...`) after BOM/NUL/ZWSP normalization."""
    if _META_KEY_PREFIX_RE.match(api_key):
        raise ValueError("META_KEY_REJECTED_FOR_HALO_CLIENT")


def _infer_region_from_key(api_key: str) -> str | None:
    """Infer region in-memory from key prefix without exposing prefix characters."""
    if api_key.startswith(("wceu-", "wceu_ag_")):
        return "eu"
    if api_key.startswith(("wc-", "wc_ag_")):
        return "us"
    return None


def _parse_key_text(raw: str, source_label: str) -> str:
    """Extract API key from utf-8-sig decoded key file content (BOM/ZWSP/NUL-normalized before LLM| check)."""
    cleaned = raw.lstrip("\ufeff\u200b\x00")
    for line in cleaned.splitlines():
        val = line.strip(_KEY_STRIP_CHARS)
        if not val or val.startswith("#"):
            continue
        _assert_not_meta_key(val)
        if "=" in val and not val.startswith(("wc-", "wceu-", "wc_ag_", "wceu_ag_")):
            _, rhs = val.split("=", 1)
            val = rhs.strip(_KEY_STRIP_CHARS).strip('"').strip("'").strip(_KEY_STRIP_CHARS)
        if val:
            _assert_not_meta_key(val)
            if any(ch.isspace() or ch in ("\ufeff", "\u200b", "\x00") for ch in val):
                raise RuntimeError(f"White Circle key file contains invalid whitespace/control char: {source_label}")
            return val
    raise RuntimeError(f"White Circle key file is empty: {source_label}")


def inspect_key_file_permissions(key_file: str | Path | None = None) -> dict[str, Any]:
    """Check key file existence, non-symlink regular file status, and chmod 600 hygiene."""
    target = Path(key_file).expanduser() if key_file is not None else DEFAULT_KEY_FILE
    label = "$HOME/Documents/aletheia/setup/chabi/halo.txt" if target == DEFAULT_KEY_FILE else target.name
    try:
        st = os.lstat(target)
    except OSError as exc:
        return {
            "label": label,
            "exists": False,
            "is_symlink": False,
            "is_regular": False,
            "mode_octal": None,
            "chmod_600_ok": False,
            "error": type(exc).__name__,
        }
    is_symlink = stat.S_ISLNK(st.st_mode)
    is_regular = stat.S_ISREG(st.st_mode)
    mode = stat.S_IMODE(st.st_mode)
    return {
        "label": label,
        "exists": True,
        "is_symlink": is_symlink,
        "is_regular": is_regular,
        "size_bytes": int(st.st_size),
        "mode_octal": f"0o{mode:03o}",
        "chmod_600_ok": bool(is_regular and not is_symlink and (mode & 0o077) == 0),
    }


def _read_regular_nofollow_utf8_sig(path: Path, source_label: str) -> tuple[str, int]:
    """Open key file strictly with O_RDONLY|O_NOFOLLOW|O_NONBLOCK and decode utf-8-sig."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise RuntimeError(f"White Circle key path is not a regular file: {source_label}")
        perm_mode = stat.S_IMODE(st.st_mode)
        fh = os.fdopen(fd, "r", encoding="utf-8-sig")
    except Exception:
        try:
            os.close(fd)
        except OSError:
            pass
        raise
    with fh:
        raw = fh.read()
    return raw, perm_mode


def load_key_in_memory(key_file: str | Path | None = None) -> tuple[str, str, int | None]:
    """Load White Circle API key strictly in-memory.

    Returns ``(api_key, source_label, file_mode)`` with zero secret material in
    ``source_label``. Checks explicit ``key_file``, ``HALO_KEY_FILE`` /
    ``WHITECIRCLE_KEY_FILE`` env vars, canonical ``chabi/halo.txt``, and finally
    ``WHITECIRCLE_API_KEY`` / ``HALO_API_KEY`` env vars.
    """
    candidates: list[tuple[Path, str]] = []
    if key_file is not None:
        p = Path(key_file).expanduser()
        candidates.append((p, p.name if p != DEFAULT_KEY_FILE else "$HOME/Documents/aletheia/setup/chabi/halo.txt"))
    else:
        for env_name in ("HALO_KEY_FILE", "WHITECIRCLE_KEY_FILE"):
            env_path = os.environ.get(env_name, "").strip()
            if env_path:
                p = Path(env_path).expanduser()
                candidates.append((p, f"${env_name}/{p.name}"))
        candidates.append((DEFAULT_KEY_FILE, "$HOME/Documents/aletheia/setup/chabi/halo.txt"))

    for path, label in candidates:
        if path.exists() or path.is_symlink():
            raw, perm_mode = _read_regular_nofollow_utf8_sig(path, label)
            key = _parse_key_text(raw, label)
            return key, label, perm_mode

    for env_name in ("WHITECIRCLE_API_KEY", "HALO_API_KEY"):
        env_key = os.environ.get(env_name, "").strip()
        if env_key:
            _assert_not_meta_key(env_key)
            return env_key, f"env:{env_name}", None

    raise FileNotFoundError(
        "White Circle API key not found in $HOME/Documents/aletheia/setup/chabi/halo.txt, "
        "HALO_KEY_FILE/WHITECIRCLE_KEY_FILE, or WHITECIRCLE_API_KEY/HALO_API_KEY."
    )


def verify_h4_no_claude_models(models: Sequence[Mapping[str, Any]] | None = None) -> dict[str, Any]:
    """Enforce H4 zero-Claude rule across reported or curated model families."""
    items = list(models) if models is not None else list(HALO_NON_CLAUDE_MODEL_FAMILIES)
    claude_hits: list[str] = []
    non_claude_count = 0
    for item in items:
        blob = json.dumps(item, sort_keys=True).lower()
        if "claude" in blob or "anthropic" in blob:
            claude_hits.append(str(item.get("family") or item.get("id") or "unknown"))
        else:
            non_claude_count += 1
    return {
        "h4_zero_claude_pass": len(claude_hits) == 0,
        "claude_hits": claude_hits,
        "non_claude_count": non_claude_count,
    }


def validate_tool_call_messages(messages: Sequence[Mapping[str, Any]]) -> list[str]:
    """Validate `#322`: messages carrying ``tool_calls`` must preserve ``role == 'assistant'``."""
    errors: list[str] = []
    if not messages:
        return ["messages must be non-empty"]
    for idx, msg in enumerate(messages):
        role = msg.get("role")
        if not isinstance(role, str) or not role:
            errors.append(f"message[{idx}]: missing role")
        if msg.get("tool_calls") and role != "assistant":
            errors.append(f"message[{idx}]: tool_calls requires role='assistant' (got {role!r})")
    return errors


@dataclass(frozen=True)
class EventsRateLimit:
    """Per-second Event limiter state parsed from ``x-ratelimit-events-*`` headers."""

    limit: int
    remaining: int
    reset: float
    window: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "limit": self.limit,
            "remaining": self.remaining,
            "reset": self.reset,
            "window": self.window,
        }


def parse_events_rate_limit(headers: Mapping[str, str]) -> EventsRateLimit | None:
    """Parse White Circle ``x-ratelimit-events-*`` response headers safely."""
    lowered = {str(k).lower(): str(v) for k, v in headers.items()}
    raw_limit = lowered.get("x-ratelimit-events-limit")
    raw_remaining = lowered.get("x-ratelimit-events-remaining")
    raw_reset = lowered.get("x-ratelimit-events-reset")
    raw_window = lowered.get("x-ratelimit-events-window")
    if raw_limit is None or raw_remaining is None or raw_reset is None or raw_window is None:
        return None
    try:
        limit = int(raw_limit)
        remaining = int(raw_remaining)
        reset = float(raw_reset)
        window = float(raw_window)
    except ValueError:
        return None
    if (
        limit < 0
        or remaining < 0
        or not math.isfinite(reset)
        or reset < 0
        or not math.isfinite(window)
        or window <= 0
    ):
        return None
    return EventsRateLimit(limit=limit, remaining=remaining, reset=reset, window=window)


class TokenBucketLimiter:
    """Deterministic thread-safe token bucket enforcing ``<= 5 events/s`` (#327 guard)."""

    def __init__(
        self,
        *,
        rate_per_sec: float = DEFAULT_MAX_EVENTS_PER_SEC,
        capacity: float = DEFAULT_MAX_EVENTS_PER_SEC,
        clock_fn: Callable[[], float] | None = None,
        sleep_fn: Callable[[float], None] | None = None,
    ) -> None:
        if not math.isfinite(rate_per_sec) or rate_per_sec <= 0.0:
            raise ValueError(f"rate_per_sec must be positive finite float, got {rate_per_sec!r}")
        if not math.isfinite(capacity) or capacity < 1.0:
            raise ValueError(f"capacity must be >= 1.0, got {capacity!r}")
        self._rate = float(rate_per_sec)
        self._capacity = float(capacity)
        self._tokens = float(capacity)
        self._clock = clock_fn if clock_fn is not None else time.monotonic
        self._sleep = sleep_fn if sleep_fn is not None else time.sleep
        self._last = float(self._clock())
        self._lock = threading.Lock()

    def acquire(self, count: int = 1) -> float:
        """Consume ``count`` tokens, returning total sleep duration in seconds."""
        if not isinstance(count, int) or isinstance(count, bool) or count < 1:
            raise ValueError(f"count must be positive int, got {count!r}")
        if float(count) > self._capacity:
            raise ValueError(f"Requested {count} tokens exceeds bucket capacity {self._capacity}")
        total_slept = 0.0
        with self._lock:
            while True:
                now = float(self._clock())
                elapsed = max(0.0, now - self._last)
                self._tokens = min(self._capacity, self._tokens + elapsed * self._rate)
                self._last = now
                if self._tokens >= float(count):
                    self._tokens -= float(count)
                    return round(total_slept, 6)
                wait_s = (float(count) - self._tokens) / self._rate
                self._sleep(wait_s)
                total_slept += wait_s


class HaloAPIError(RuntimeError):
    """Sanitized HTTP/network error from White Circle HALO API (guaranteed key-free)."""

    def __init__(self, status: int | None, message: str) -> None:
        self.status = status
        super().__init__(message)


class HaloClient:
    """Minimal zero-secret White Circle HALO REST API client."""

    def __init__(
        self,
        key_file: str | Path | None = None,
        *,
        api_key: str | None = None,
        key_source: str | None = None,
        region: str | None = None,
        base_url: str | None = None,
        environment_id: str | None = None,
        timeout: float = 30.0,
        max_events_per_sec: float = DEFAULT_MAX_EVENTS_PER_SEC,
    ) -> None:
        self._timeout = float(timeout)
        if api_key is not None:
            src_label = (key_source or "explicit:api_key").strip() or "explicit:api_key"
            self._api_key = _parse_key_text(api_key, src_label)
            self.key_source = src_label
            self.key_file_mode = None
        else:
            self._api_key, self.key_source, self.key_file_mode = load_key_in_memory(key_file)
        _assert_not_meta_key(self._api_key)
        resolved_region = (
            (region or "").strip().lower()
            or os.environ.get("WHITECIRCLE_REGION", "").strip().lower()
            or _infer_region_from_key(self._api_key)
        )
        resolved_base = (
            (base_url or "").strip().rstrip("/")
            or os.environ.get("WHITECIRCLE_BASE_URL", "").strip().rstrip("/")
        )
        if not resolved_base:
            if resolved_region not in REGION_BASE_URLS:
                raise ValueError(
                    "Unable to determine White Circle region/base_url; pass region='us'|'eu' or base_url."
                )
            resolved_base = REGION_BASE_URLS[resolved_region]
        self.region = resolved_region or "custom"
        self._base_url = resolved_base
        self.environment_id = (
            (environment_id or "").strip()
            or os.environ.get("WHITECIRCLE_ENVIRONMENT_ID", "").strip()
            or None
        )
        bucket_cap = max(float(max_events_per_sec), 1.0)
        self._limiter = TokenBucketLimiter(rate_per_sec=float(max_events_per_sec), capacity=bucket_cap)

    @classmethod
    def from_chabi(
        cls,
        key_file: str | Path | None = None,
        *,
        region: str | None = None,
        environment_id: str | None = None,
        timeout: float = 30.0,
        max_events_per_sec: float = DEFAULT_MAX_EVENTS_PER_SEC,
    ) -> "HaloClient":
        return cls(
            key_file=key_file,
            region=region,
            environment_id=environment_id,
            timeout=timeout,
            max_events_per_sec=max_events_per_sec,
        )

    def __repr__(self) -> str:
        return (
            f"HaloClient(region={self.region!r}, base_url={self._base_url!r}, "
            f"key_source={self.key_source!r}, environment_id={self.environment_id!r})"
        )

    def _headers(self, *, has_body: bool) -> dict[str, str]:
        _assert_not_meta_key(self._api_key)
        headers = {
            "Authorization": f"Bearer {self._api_key}",
            API_VERSION_HEADER: API_VERSION,
            "Accept": "application/json",
            "User-Agent": "Aletheia-Expedition-HaloClient/1.0",
        }
        if has_body:
            headers["Content-Type"] = "application/json"
        return headers

    def request_json(
        self,
        method: str,
        endpoint: str,
        *,
        params: Mapping[str, Any] | None = None,
        payload: Mapping[str, Any] | None = None,
        allow_404: bool = False,
    ) -> tuple[int, Any, float, dict[str, str]]:
        """Execute a REST call returning ``(http_status, parsed_json, elapsed_ms, headers)``."""
        path = "/" + endpoint.lstrip("/")
        if params:
            clean_params = {str(k): str(v) for k, v in params.items() if v is not None}
            if clean_params:
                path = f"{path}?{urllib.parse.urlencode(clean_params)}"
        url = f"{self._base_url}{path}"
        data = None
        if payload is not None:
            cleaned = {k: v for k, v in payload.items() if v is not None}
            data = json.dumps(cleaned).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=data,
            headers=self._headers(has_body=data is not None),
            method=method.upper(),
        )
        t0 = time.monotonic()
        try:
            with urllib.request.urlopen(req, timeout=self._timeout) as resp:
                status = int(resp.status)
                resp_headers = {k.lower(): v for k, v in resp.headers.items()}
                body = resp.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as exc:
            try:
                err_body = ""
                try:
                    err_body = exc.read().decode("utf-8", errors="replace")[:800]
                except Exception:
                    err_body = ""
                elapsed_ms = (time.monotonic() - t0) * 1000.0
                if allow_404 and int(exc.code) == 404:
                    headers_dict = {k.lower(): v for k, v in exc.headers.items()}
                    return 404, {"detail": "Not Found"}, elapsed_ms, headers_dict
                safe_msg = _redact(f"HTTP {exc.code} on {endpoint}: {err_body}", self._api_key)
                raise HaloAPIError(int(exc.code), safe_msg) from None
            finally:
                exc.close()
        except urllib.error.URLError as exc:
            safe_msg = _redact(f"Network error on {endpoint}: {exc.reason}", self._api_key)
            raise HaloAPIError(None, safe_msg) from None
        elapsed_ms = (time.monotonic() - t0) * 1000.0
        try:
            parsed = json.loads(body) if body.strip() else {}
        except json.JSONDecodeError:
            parsed = {"raw_text": _redact(body[:800], self._api_key)}
        return status, parsed, elapsed_ms, resp_headers

    def usage(
        self,
        *,
        period: int | None = 30,
        from_date: date | None = None,
        to_date: date | None = None,
    ) -> tuple[int, dict[str, Any], float]:
        """GET /api/usage (read-only usage/cost accounting in integer micros)."""
        if (from_date is None) != (to_date is None):
            raise ValueError("Pass from_date and to_date together.")
        if from_date is not None:
            params: dict[str, Any] = {"from": from_date.isoformat(), "to": to_date.isoformat()}
        else:
            params = {"period": period}
        status, data, elapsed_ms, _ = self.request_json("GET", "/api/usage", params=params)
        return status, data, elapsed_ms

    def credit_summary(
        self,
        *,
        budget_usd: float = DEFAULT_PROMO_BUDGET_USD,
        unit_rate_micros: int = DEFAULT_UNIT_RATE_MICROS,
        period: int = 30,
    ) -> tuple[int, dict[str, Any], float]:
        """Compute dual-metered API-billed micros and notional event-rate burn vs promo credit pool."""
        if isinstance(unit_rate_micros, bool) or not isinstance(unit_rate_micros, int) or unit_rate_micros < 0:
            raise ValueError(f"unit_rate_micros must be a non-negative integer, got {unit_rate_micros!r}")
        status, data, elapsed_ms = self.usage(period=period)
        budget_micros = int(round(float(budget_usd) * 1_000_000))
        if not isinstance(data, dict) or "total_micros" not in data:
            raise HaloAPIError(
                status,
                "Malformed GET /api/usage payload: missing integer 'total_micros' field.",
            )
        raw_total = data["total_micros"]
        if isinstance(raw_total, bool) or not isinstance(raw_total, int) or raw_total < 0:
            raise HaloAPIError(
                status,
                f"Malformed GET /api/usage payload: invalid 'total_micros' value ({type(raw_total).__name__}).",
            )
        modality_counts = _extract_modality_counts(data, status=status)
        total_events = sum(modality_counts.values())
        spent_micros = raw_total
        remaining_micros = budget_micros - spent_micros
        notional_spent_micros = total_events * unit_rate_micros
        notional_remaining_micros = max(0, budget_micros - notional_spent_micros)
        notional_spent_usd = round(notional_spent_micros / 1_000_000.0, 6)
        notional_remaining_usd = round(notional_remaining_micros / 1_000_000.0, 6)
        utilization_pct = round((notional_spent_micros * 100.0) / budget_micros, 4) if budget_micros > 0 else 0.0
        promo_zero_billing_detected = bool(total_events > 0 and spent_micros == 0)
        accounting_warning = (
            f"PROMO_ZERO_BILLING_DETECTED: GET /api/usage reports total_micros=0 across {total_events} live events; "
            f"API-billed remaining_usd stays at ${round(remaining_micros / 1_000_000.0, 2):.2f}, while notional "
            f"event-metered burn at ${unit_rate_micros / 1_000_000.0:.4f}/event is ${notional_spent_usd:.4f} "
            f"(notional remaining ${notional_remaining_usd:.4f}, {utilization_pct:.2f}% utilized)."
            if promo_zero_billing_detected
            else None
        )
        summary = {
            "budget_usd": round(budget_micros / 1_000_000.0, 6),
            "budget_micros": budget_micros,
            "spent_micros": spent_micros,
            "spent_usd": round(spent_micros / 1_000_000.0, 6),
            "remaining_micros": remaining_micros,
            "remaining_usd": round(remaining_micros / 1_000_000.0, 6),
            "total_events": total_events,
            "modality_counts": modality_counts,
            "unit_rate_micros_default": unit_rate_micros,
            "notional_spent_micros": notional_spent_micros,
            "notional_spent_usd": notional_spent_usd,
            "notional_remaining_micros": notional_remaining_micros,
            "notional_remaining_usd": notional_remaining_usd,
            "utilization_pct": utilization_pct,
            "promo_zero_billing_detected": promo_zero_billing_detected,
            "accounting_warning": accounting_warning,
            "usage_report": data,
            "accounting_note": (
                "Dual-metered accounting: White Circle GET /api/usage reports API-billed total_micros (preserved in "
                "spent_micros/remaining_micros) and per-modality event counts; notional event-metered burn uses "
                "$0.0025/event (2500 micros/event) across all modalities so promo zero-billed traffic never masquerades as $0 spent."
            ),
        }
        return status, summary, elapsed_ms

    def list_policies(self, *, mode: str | None = None) -> tuple[int, list[dict[str, Any]], float]:
        """GET /api/policy/list (read-only)."""
        status, data, elapsed_ms, _ = self.request_json("GET", "/api/policy/list", params={"mode": mode})
        return status, list(data) if isinstance(data, list) else [], elapsed_ms

    def get_policy(self, policy_id: str) -> tuple[int, dict[str, Any], float]:
        """GET /api/policy/get_by_id (read-only)."""
        status, data, elapsed_ms, _ = self.request_json("GET", "/api/policy/get_by_id", params={"id": policy_id})
        return status, data, elapsed_ms

    def list_metrics(self, *, mode: str | None = None) -> tuple[int, list[dict[str, Any]], float]:
        """GET /api/metric/list (read-only)."""
        status, data, elapsed_ms, _ = self.request_json("GET", "/api/metric/list", params={"mode": mode})
        return status, list(data) if isinstance(data, list) else [], elapsed_ms

    def list_conditions(
        self,
        *,
        environment_id: str | None = None,
        state: str | None = None,
    ) -> tuple[int, list[dict[str, Any]], float]:
        """GET /api/condition/list (read-only)."""
        params = {"environment_id": environment_id, "state": state}
        status, data, elapsed_ms, _ = self.request_json("GET", "/api/condition/list", params=params)
        return status, list(data) if isinstance(data, list) else [], elapsed_ms

    def create_policy(
        self,
        *,
        name: str,
        rules: Sequence[Mapping[str, Any]],
        content_type: str = "any",
        applies_to: str = "output",
        mode: str = "prod",
    ) -> tuple[int, dict[str, Any], float]:
        """POST /api/policy/create (White Circle policy management API; $0.00 inference spend)."""
        payload = {
            "name": name,
            "rules": [dict(r) for r in rules],
            "content_type": content_type,
            "applies_to": applies_to,
            "mode": mode,
        }
        status, data, elapsed_ms, _ = self.request_json("POST", "/api/policy/create", payload=payload)
        return status, data if isinstance(data, dict) else {}, elapsed_ms

    def create_condition(
        self,
        *,
        name: str,
        environment_ids: Sequence[str],
        policy_ids: Sequence[str],
    ) -> tuple[int, dict[str, Any], float]:
        """POST /api/condition/create (White Circle condition management API; $0.00 inference spend)."""
        payload = {
            "name": name,
            "environment_ids": list(environment_ids),
            "policy_ids": list(policy_ids),
        }
        status, data, elapsed_ms, _ = self.request_json("POST", "/api/condition/create", payload=payload)
        return status, data if isinstance(data, dict) else {}, elapsed_ms

    def update_condition(
        self,
        condition_id: str,
        *,
        environment_ids: Sequence[str] | None = None,
        policy_ids: Sequence[str] | None = None,
        name: str | None = None,
    ) -> tuple[int, dict[str, Any], float]:
        """POST /api/condition/update (White Circle condition management API; $0.00 inference spend)."""
        payload: dict[str, Any] = {"id": condition_id}
        if environment_ids is not None:
            payload["environment_ids"] = list(environment_ids)
        if policy_ids is not None:
            payload["policy_ids"] = list(policy_ids)
        if name is not None:
            payload["name"] = name
        status, data, elapsed_ms, _ = self.request_json("POST", "/api/condition/update", payload=payload)
        return status, data if isinstance(data, dict) else {}, elapsed_ms

    def get_event(self, internal_event_id: str, *, include_shadow: bool | None = None) -> tuple[int, dict[str, Any], float]:
        """GET /api/event/{internal_event_id} (read-only)."""
        safe_id = urllib.parse.quote(internal_event_id, safe="")
        params = {"include_shadow": str(include_shadow).lower()} if include_shadow is not None else None
        status, data, elapsed_ms, _ = self.request_json("GET", f"/api/event/{safe_id}", params=params)
        return status, data, elapsed_ms

    def get_run_graph(
        self,
        run_id: str,
        *,
        environment_id: str | None = None,
        limit: int | None = None,
        after: str | None = None,
    ) -> tuple[int, dict[str, Any], float]:
        """GET /api/runs/{run_id}/graph (read-only)."""
        env_id = environment_id or self.environment_id
        if not env_id:
            raise ValueError("environment_id is required for get_run_graph.")
        safe_run = urllib.parse.quote(run_id, safe="")
        params = {"environment_id": env_id, "limit": limit, "after": after}
        status, data, elapsed_ms, _ = self.request_json("GET", f"/api/runs/{safe_run}/graph", params=params)
        return status, data, elapsed_ms

    def probe_models_endpoint(self) -> dict[str, Any]:
        """Verify whether /v1/models exists (expected 404 for Policy Guard API) + return H4 non-Claude catalog."""
        status, _, elapsed_ms, _ = self.request_json("GET", "/v1/models", allow_404=True)
        h4 = verify_h4_no_claude_models(HALO_NON_CLAUDE_MODEL_FAMILIES)
        return {
            "v1_models_http_status": status,
            "elapsed_ms": round(elapsed_ms, 2),
            "is_hosted_llm_gateway": status == 200,
            "service_surface": (
                "White Circle Policy Guardrail API (/api/usage, /api/policy/*, /api/condition/*, /api/events)"
                if status != 200
                else "OpenAI-compatible + Policy API"
            ),
            "h4_audit": h4,
            "halo_v130_non_claude_families": list(HALO_NON_CLAUDE_MODEL_FAMILIES),
        }

    def probe_readonly(self, *, budget_usd: float = DEFAULT_PROMO_BUDGET_USD) -> dict[str, Any]:
        """Run complete $0.00 read-only auth, credit, policy/condition, and H4 model check."""
        u_status, credit, u_ms = self.credit_summary(budget_usd=budget_usd, period=30)
        p_status, policies, p_ms = self.list_policies()
        m_status, metrics, m_ms = self.list_metrics()
        c_status, conditions, c_ms = self.list_conditions()
        models_probe = self.probe_models_endpoint()
        perm_info = inspect_key_file_permissions(
            DEFAULT_KEY_FILE if self.key_source.endswith("chabi/halo.txt") else None
        )

        env_ids = sorted(
            {
                str(env_id)
                for cond in conditions
                for env_id in (cond.get("environment_ids") or [])
                if env_id
            }
        )
        attached_policy_count = sum(len(cond.get("policy_ids") or []) for cond in conditions)
        return {
            "auth_verified": all(code == 200 for code in (u_status, p_status, m_status, c_status)),
            "http_statuses": {
                "usage": u_status,
                "policy_list": p_status,
                "metric_list": m_status,
                "condition_list": c_status,
                "v1_models": models_probe["v1_models_http_status"],
            },
            "latencies_ms": {
                "usage": round(u_ms, 2),
                "policy_list": round(p_ms, 2),
                "metric_list": round(m_ms, 2),
                "condition_list": round(c_ms, 2),
                "v1_models": models_probe["elapsed_ms"],
            },
            "region": self.region,
            "base_url": self._base_url,
            "api_version": API_VERSION,
            "key_source": self.key_source,
            "key_permissions": perm_info,
            "credits": {
                "budget_usd": credit["budget_usd"],
                "spent_usd": credit["spent_usd"],
                "remaining_usd": credit["remaining_usd"],
                "budget_micros": credit["budget_micros"],
                "spent_micros": credit["spent_micros"],
                "remaining_micros": credit["remaining_micros"],
                "total_events": credit["total_events"],
                "modality_counts": credit["modality_counts"],
                "unit_rate_micros_default": credit["unit_rate_micros_default"],
                "notional_spent_micros": credit["notional_spent_micros"],
                "notional_spent_usd": credit["notional_spent_usd"],
                "notional_remaining_micros": credit["notional_remaining_micros"],
                "notional_remaining_usd": credit["notional_remaining_usd"],
                "utilization_pct": credit["utilization_pct"],
                "promo_zero_billing_detected": credit["promo_zero_billing_detected"],
                "accounting_warning": credit["accounting_warning"],
                "window_from": credit["usage_report"].get("from"),
                "window_to": credit["usage_report"].get("to"),
                "message_count": credit["modality_counts"]["message"],
                "tool_count": credit["modality_counts"]["tool"],
                "artifact_image_count": credit["modality_counts"]["artifact_image"],
            },
            "policies_summary": [
                {
                    "id": pol.get("id"),
                    "name": pol.get("name"),
                    "mode": pol.get("mode"),
                    "state": pol.get("state"),
                    "applies_to": pol.get("applies_to"),
                    "role_list": pol.get("role_list"),
                }
                for pol in policies
            ],
            "metrics_count": len(metrics),
            "conditions_summary": [
                {
                    "id": cond.get("id"),
                    "name": cond.get("name"),
                    "state": cond.get("state"),
                    "environment_ids": cond.get("environment_ids"),
                    "policy_ids_count": len(cond.get("policy_ids") or []),
                    "metric_ids_count": len(cond.get("metric_ids") or []),
                }
                for cond in conditions
            ],
            "environment_ids_discovered": env_ids,
            "operational_catches": {
                "default_condition_unlinked_policies": bool(policies and attached_policy_count == 0),
                "note": (
                    "Existing active policy is not yet linked in Default condition policy_ids=[]; "
                    "attach via condition update or pass inline_policies when calling POST /api/events."
                    if (policies and attached_policy_count == 0)
                    else "Policies attached to active condition."
                ),
            },
            "models_and_h4": models_probe,
        }

    def check_event(
        self,
        event: Mapping[str, Any],
        *,
        environment_id: str | None = None,
        run_id: str | None = None,
        external_session_id: str | None = None,
        role: str | None = None,
        include_shadow: bool | None = None,
        inline_policies: Sequence[Mapping[str, Any]] | None = None,
        skip: bool | None = None,
    ) -> tuple[int, dict[str, Any], float, EventsRateLimit | None]:
        """POST /api/event (rate-paced; fail-closed on status != completed unless skipped/ref)."""
        env_id = environment_id or self.environment_id
        if not env_id:
            raise ValueError("environment_id is required for check_event.")
        self._limiter.acquire(1)
        payload: dict[str, Any] = {
            "environment_id": env_id,
            "run_id": run_id,
            "external_session_id": external_session_id,
            "role": role,
            "include_shadow": include_shadow,
            "inline_policies": list(inline_policies) if inline_policies is not None else None,
            "skip": skip,
            "event": dict(event),
        }
        status, data, elapsed_ms, headers = self.request_json("POST", "/api/event", payload=payload)
        rl = parse_events_rate_limit(headers)
        ev = data.get("event") if isinstance(data, dict) else None
        if isinstance(ev, dict) and ev.get("status") == "failed":
            raise HaloAPIError(status, _redact(f"POST /api/event returned status=failed: {data.get('note')}", self._api_key))
        return status, data, elapsed_ms, rl

    def check_events(
        self,
        events: Sequence[Mapping[str, Any]],
        *,
        environment_id: str | None = None,
        run_id: str | None = None,
        external_session_id: str | None = None,
        role: str | None = None,
        include_shadow: bool | None = None,
        inline_policies: Sequence[Mapping[str, Any]] | None = None,
        skip: bool | None = None,
    ) -> list[tuple[int, dict[str, Any], float, EventsRateLimit | None]]:
        """POST /api/events in chunks of <= 50 events with promo rate-limit pacing (#327)."""
        env_id = environment_id or self.environment_id
        if not env_id:
            raise ValueError("environment_id is required for check_events.")
        if not events:
            raise ValueError("events must be non-empty.")
        results: list[tuple[int, dict[str, Any], float, EventsRateLimit | None]] = []
        chunk_cap = min(MAX_EVENTS_PER_REQUEST, max(1, int(self._limiter._capacity)))
        for start in range(0, len(events), chunk_cap):
            chunk = [dict(ev) for ev in events[start : start + chunk_cap]]
            self._limiter.acquire(len(chunk))
            payload: dict[str, Any] = {
                "environment_id": env_id,
                "run_id": run_id,
                "external_session_id": external_session_id,
                "role": role,
                "include_shadow": include_shadow,
                "inline_policies": list(inline_policies) if inline_policies is not None else None,
                "skip": skip,
                "events": chunk,
            }
            status, data, elapsed_ms, headers = self.request_json("POST", "/api/events", payload=payload)
            rl = parse_events_rate_limit(headers)
            if isinstance(data, dict):
                for bucket in ("messages", "artifacts", "tools", "functions", "agents", "reasoning", "resets"):
                    for item in data.get(bucket) or []:
                        if isinstance(item, dict) and item.get("status") == "failed":
                            raise HaloAPIError(
                                status,
                                _redact(
                                    f"POST /api/events failed item {item.get('event_id')}: {item.get('note')}",
                                    self._api_key,
                                ),
                            )
            results.append((status, data, elapsed_ms, rl))
        return results


def run_selftest() -> dict[str, Any]:
    """Deterministic CPU-only self-test (0 network calls, 0 keys read, 0 bare asserts)."""
    checks: list[dict[str, Any]] = []

    def _rec(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    # 1. Redaction guarantees
    fake_us = "wc-test-secret-0123456789abcdef"
    fake_eu = "wceu-test-secret-fedcba9876543210"
    msg_in = f"Authorization: Bearer {fake_us} failed with {fake_eu} and doc placeholder wc-..."
    redacted = _redact(msg_in, fake_us)
    redacted_clean = (
        fake_us not in redacted
        and fake_eu not in redacted
        and "wc-..." in redacted
        and "[REDACTED_WHITECIRCLE_KEY]" in redacted
    )
    _rec("secret_redaction", redacted_clean, "raw secret + Bearer + regex scrubbed; doc wc-... preserved")

    # 2. BOM utf-8-sig + KEY=val parsing + region inference
    bom_payload = "\ufeff# comment\nWHITECIRCLE_API_KEY='[REDACTED_SECRET:env_secret]'\n"
    parsed_key = _parse_key_text(bom_payload, "selftest")
    region_ok = parsed_key == "wceu-demo-key-123456" and _infer_region_from_key(parsed_key) == "eu"
    _rec("utf8_sig_and_region", region_ok, "utf-8-sig BOM stripped, EU region inferred without key output")

    # 3. Token bucket pacing (#327 <= 5 events/s)
    fake_now = [0.0]
    sleeps: list[float] = []

    def _clock() -> float:
        return fake_now[0]

    def _sleep(dt: float) -> None:
        sleeps.append(round(dt, 6))
        fake_now[0] += dt

    limiter = TokenBucketLimiter(rate_per_sec=5.0, capacity=5.0, clock_fn=_clock, sleep_fn=_sleep)
    w1 = limiter.acquire(5)
    w2 = limiter.acquire(2)
    _rec("token_bucket_327", w1 == 0.0 and abs(w2 - 0.4) < 1e-9 and sleeps == [0.4], f"w1={w1}, w2={w2}")

    # 4. #322 assistant role validation on tool_calls
    bad_msgs = [{"role": "user", "content": "x", "tool_calls": [{"id": "c1"}]}]
    good_msgs = [{"role": "assistant", "content": "", "tool_calls": [{"id": "c1"}]}]
    errs_bad = validate_tool_call_messages(bad_msgs)
    errs_good = validate_tool_call_messages(good_msgs)
    _rec("tool_call_role_322", len(errs_bad) == 1 and len(errs_good) == 0, "rejects non-assistant tool_calls")

    # 5. Rate-limit header parsing
    rl = parse_events_rate_limit(
        {
            "X-RateLimit-Events-Limit": "5",
            "X-RateLimit-Events-Remaining": "4",
            "X-RateLimit-Events-Reset": "0.8",
            "X-RateLimit-Events-Window": "1.0",
        }
    )
    rl_bad = parse_events_rate_limit({"x-ratelimit-events-limit": "-1", "x-ratelimit-events-remaining": "0", "x-ratelimit-events-reset": "1", "x-ratelimit-events-window": "1"})
    _rec("rate_limit_header_parse", rl is not None and rl.limit == 5 and rl_bad is None, "parses valid headers, rejects negative")

    # 6. H4 zero-Claude check + negative control
    h4_ok = verify_h4_no_claude_models(HALO_NON_CLAUDE_MODEL_FAMILIES)
    h4_neg = verify_h4_no_claude_models([{"family": "Anthropic Claude Test", "examples": ("claude-sonnet",)}])
    _rec(
        "h4_zero_claude",
        bool(h4_ok["h4_zero_claude_pass"]) and h4_ok["non_claude_count"] == len(HALO_NON_CLAUDE_MODEL_FAMILIES) and not h4_neg["h4_zero_claude_pass"],
        f"families={h4_ok['non_claude_count']}, neg_caught={h4_neg['claude_hits']}",
    )

    # 7. Exact integer micros accounting
    budget_micros = DEFAULT_PROMO_BUDGET_MICROS
    spent_micros = 125_000
    rem_micros = budget_micros - spent_micros
    _rec("exact_micros_math", budget_micros == 500_000_000 and rem_micros == 499_875_000, f"rem_micros={rem_micros}")

    # 8. Real temp file utf-8-sig BOM + O_NOFOLLOW symlink rejection (no real secrets)
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        key_p = tmp / "fake_key.txt"
        key_p.write_bytes(b"\xef\xbb\xbfwc-fake-local-test-0001\n")
        os.chmod(key_p, 0o600)
        loaded_k, _, loaded_mode = load_key_in_memory(key_p)
        perm_ok = inspect_key_file_permissions(key_p)
        sym_p = tmp / "sym_key.txt"
        sym_p.symlink_to(key_p)
        sym_rejected = False
        try:
            load_key_in_memory(sym_p)
        except OSError:
            sym_rejected = True
        _rec(
            "nofollow_and_chmod600",
            loaded_k == "wc-fake-local-test-0001"
            and loaded_mode == 0o600
            and bool(perm_ok.get("chmod_600_ok"))
            and sym_rejected,
            "utf-8-sig byte BOM read, mode 0o600 verified, symlink rejected via O_NOFOLLOW",
        )

    # 9. R6 P1-2 + P2-4: In-memory api_key bypasses chabi/halo.txt & credit_summary fails closed on malformed payloads
    inmem_client = HaloClient(api_key="wc-fake-inmem-selftest-0001", key_source="env:WHITECIRCLE_API_KEY")
    bad_payloads: list[Any] = [
        {},
        {"total_micros": None},
        {"total_micros": True},
        {"total_micros": -1},
        {"total_micros": "12"},
        {"total_micros": 0, "message": "bad"},
        {"total_micros": 0, "message": {"count": -1}},
        {"total_micros": 0, "artifact": []},
        [],
    ]
    bad_rejected = 0
    for bad_p in bad_payloads:
        inmem_client.usage = lambda *, period=30, from_date=None, to_date=None, _p=bad_p: (200, _p, 1.0)  # type: ignore[method-assign]
        try:
            inmem_client.credit_summary()
        except HaloAPIError:
            bad_rejected += 1
    billed_payload = {
        "total_micros": 125_000,
        "message": {"cost_micros": 125_000, "count": 50},
    }
    inmem_client.usage = lambda *, period=30, from_date=None, to_date=None: (200, billed_payload, 1.0)  # type: ignore[method-assign]
    ok_st, ok_sum, _ = inmem_client.credit_summary()
    _rec(
        "inmem_key_and_credit_summary_failclosed",
        inmem_client.key_source == "env:WHITECIRCLE_API_KEY"
        and inmem_client.key_file_mode is None
        and bad_rejected == len(bad_payloads)
        and ok_st == 200
        and ok_sum["spent_micros"] == 125_000
        and ok_sum["remaining_micros"] == 499_875_000
        and ok_sum["total_events"] == 50
        and ok_sum["notional_spent_micros"] == 125_000
        and ok_sum["notional_remaining_usd"] == 499.875
        and ok_sum["promo_zero_billing_detected"] is False
        and ok_sum["accounting_warning"] is None,
        f"bad_rejected={bad_rejected}/{len(bad_payloads)}, billed_spent={ok_sum['spent_micros']}, promo_flag={ok_sum['promo_zero_billing_detected']}",
    )

    # 10. SOP-26 Dual-metered notional accounting detects promo zero-billing across modalities
    promo_payload = {
        "from": "2026-11-12",
        "to": "2026-12-11",
        "total_micros": 0,
        "message": {"cost_micros": 0, "count": 15_095},
        "tool": {"cost_micros": 0, "count": 0},
        "agent": {"cost_micros": 0, "count": 0},
        "function": {"cost_micros": 0, "count": 0},
        "reasoning": {"cost_micros": 0, "count": 0},
        "artifact": {
            "image": {"cost_micros": 0, "count": 0},
            "video": {"cost_micros": 0, "count": 0},
            "website": {"cost_micros": 0, "count": 0},
        },
    }
    inmem_client.usage = lambda *, period=30, from_date=None, to_date=None: (200, promo_payload, 1.0)  # type: ignore[method-assign]
    promo_st, promo_sum, _ = inmem_client.credit_summary()
    multi_payload = {
        "total_micros": 0,
        "message": {"cost_micros": 0, "count": 200_000},
        "tool": {"cost_micros": 0, "count": 1},
        "agent": {"cost_micros": 0, "count": 2},
        "function": {"cost_micros": 0, "count": 3},
        "reasoning": {"cost_micros": 0, "count": 4},
        "artifact": {
            "image": {"cost_micros": 0, "count": 5},
            "video": {"cost_micros": 0, "count": 6},
            "website": {"cost_micros": 0, "count": 7},
        },
    }
    inmem_client.usage = lambda *, period=30, from_date=None, to_date=None: (200, multi_payload, 1.0)  # type: ignore[method-assign]
    _, multi_sum, _ = inmem_client.credit_summary()
    expected_promo_counts = {
        "message": 15_095,
        "tool": 0,
        "agent": 0,
        "function": 0,
        "reasoning": 0,
        "artifact_image": 0,
        "artifact_video": 0,
        "artifact_website": 0,
    }
    _rec(
        "dual_metered_promo_zero_billing",
        promo_st == 200
        and promo_sum["spent_micros"] == 0
        and promo_sum["remaining_micros"] == 500_000_000
        and promo_sum["total_events"] == 15_095
        and promo_sum["modality_counts"] == expected_promo_counts
        and promo_sum["unit_rate_micros_default"] == 2500
        and promo_sum["notional_spent_micros"] == 37_737_500
        and promo_sum["notional_spent_usd"] == 37.7375
        and promo_sum["notional_remaining_micros"] == 462_262_500
        and promo_sum["notional_remaining_usd"] == 462.2625
        and promo_sum["utilization_pct"] == 7.5475
        and promo_sum["promo_zero_billing_detected"] is True
        and isinstance(promo_sum["accounting_warning"], str)
        and "PROMO_ZERO_BILLING_DETECTED" in promo_sum["accounting_warning"]
        and multi_sum["total_events"] == 200_028
        and multi_sum["notional_remaining_micros"] == 0
        and multi_sum["notional_remaining_usd"] == 0.0
        and multi_sum["utilization_pct"] == 100.014,
        f"promo_events={promo_sum['total_events']}, notional_usd={promo_sum['notional_spent_usd']}, rem_usd={promo_sum['notional_remaining_usd']}, util={promo_sum['utilization_pct']}%, clamped_rem={multi_sum['notional_remaining_usd']}",
    )

    # 10. R7 P1-2: Strict secret-domain isolation — LLM| Meta keys rejected fail-closed with 0 HTTP calls
    meta_rej_init = False
    meta_rej_region = False
    meta_rej_file = False
    meta_rej_req = False
    http_attempts = 0
    orig_urlopen = urllib.request.urlopen

    def _forbidden_urlopen(*args: Any, **kwargs: Any) -> Any:
        nonlocal http_attempts
        http_attempts += 1
        raise RuntimeError("UNEXPECTED_HTTP_CALL_FOR_META_KEY")

    urllib.request.urlopen = _forbidden_urlopen  # type: ignore[assignment]
    try:
        try:
            HaloClient(api_key="LLM|synthetic-meta-test-0001")
        except ValueError as exc:
            meta_rej_init = str(exc) == "META_KEY_REJECTED_FOR_HALO_CLIENT"
        try:
            HaloClient(api_key="LLM|synthetic-meta-test-0002", region="us", base_url="https://us.whitecircle.com")
        except ValueError as exc:
            meta_rej_region = str(exc) == "META_KEY_REJECTED_FOR_HALO_CLIENT"
        with tempfile.TemporaryDirectory() as tmp_meta_dir:
            meta_p = Path(tmp_meta_dir) / "fake_meta.txt"
            meta_p.write_text("LLM|synthetic-meta-file-0003\n", encoding="utf-8")
            os.chmod(meta_p, 0o600)
            try:
                load_key_in_memory(meta_p)
            except ValueError as exc:
                meta_rej_file = str(exc) == "META_KEY_REJECTED_FOR_HALO_CLIENT"
        c_mut = HaloClient(api_key="wc-fake-inmem-selftest-0002", key_source="env:WHITECIRCLE_API_KEY")
        c_mut._api_key = " \ufeffLLM|synthetic-mutated-0004"
        try:
            c_mut.request_json("GET", "/api/usage")
        except ValueError as exc:
            meta_rej_req = str(exc) == "META_KEY_REJECTED_FOR_HALO_CLIENT"
        exotic_meta_samples = (
            " \ufeffLLM|synthetic-ws-bom-0005",
            "\x00LLM|synthetic-nul-0006",
            "\u200bLLM|synthetic-zwsp-0007",
            "API_KEY=\ufeffLLM|synthetic-eq-bom-0008",
            'API_KEY="\ufeffLLM|synthetic-q-eq-bom-0009"',
        )
        exotic_rejected = 0
        for bad_sample in exotic_meta_samples:
            try:
                HaloClient(api_key=bad_sample, region="us")
            except ValueError as exc:
                if str(exc) == "META_KEY_REJECTED_FOR_HALO_CLIENT":
                    exotic_rejected += 1
    finally:
        urllib.request.urlopen = orig_urlopen  # type: ignore[assignment]
    _rec(
        "meta_key_domain_isolation",
        meta_rej_init
        and meta_rej_region
        and meta_rej_file
        and meta_rej_req
        and exotic_rejected == len(exotic_meta_samples)
        and http_attempts == 0,
        f"init={meta_rej_init}, region={meta_rej_region}, file={meta_rej_file}, req={meta_rej_req}, exotic={exotic_rejected}/{len(exotic_meta_samples)}, http={http_attempts}",
    )

    all_passed = all(c["ok"] for c in checks)
    return {
        "selftest_pass": all_passed,
        "checks_passed": sum(1 for c in checks if c["ok"]),
        "checks_total": len(checks),
        "checks": checks,
    }


def _build_parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--key-file", default=argparse.SUPPRESS, help="Optional path to key file (default: chabi/halo.txt).")
    common.add_argument("--region", choices=("us", "eu"), default=argparse.SUPPRESS, help="White Circle API region.")
    common.add_argument("--base-url", default=argparse.SUPPRESS, help="Override White Circle API base URL.")
    common.add_argument("--environment-id", default=argparse.SUPPRESS, help="Optional White Circle environment ID.")
    common.add_argument("--timeout", type=float, default=argparse.SUPPRESS, help="HTTP timeout in seconds.")
    common.add_argument("--out", default=argparse.SUPPRESS, help="Write JSON output to this file.")

    p = argparse.ArgumentParser(
        description="Zero-secret White Circle HALO REST API helper (reads chabi/halo.txt in-memory).",
        parents=[common],
    )
    p.set_defaults(
        key_file=None,
        region=None,
        base_url=None,
        environment_id=None,
        timeout=30.0,
        out=None,
        budget_usd=DEFAULT_PROMO_BUDGET_USD,
    )
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest", parents=[common], help="Run CPU-only zero-network deterministic self-tests.")
    sub.add_parser("check-perms", parents=[common], help="Inspect key file chmod 600 hygiene without reading secret.")

    pu = sub.add_parser("usage", parents=[common], help="Read billed usage and $500 promo balance (GET /api/usage).")
    pu.add_argument("--period", type=int, default=30, help="Trailing UTC days (1..365).")
    pu.add_argument("--budget-usd", type=float, default=DEFAULT_PROMO_BUDGET_USD)

    pp = sub.add_parser("policies", parents=[common], help="List configured policies (GET /api/policy/list).")
    pp.add_argument("--mode", choices=("prod", "shadow"), default=None)

    sub.add_parser("metrics", parents=[common], help="List configured metrics (GET /api/metric/list).")
    sub.add_parser("conditions", parents=[common], help="List configured conditions (GET /api/condition/list).")
    sub.add_parser("models", parents=[common], help="Verify /v1/models status and list H4 non-Claude HALO families.")
    ppr = sub.add_parser("probe", parents=[common], help="Run full $0.00 read-only auth/credit/policy/model check.")
    ppr.add_argument("--budget-usd", type=float, default=DEFAULT_PROMO_BUDGET_USD)
    return p


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    if args.cmd == "selftest":
        out_obj: Any = run_selftest()
        rc = 0 if out_obj["selftest_pass"] else 1
    elif args.cmd == "check-perms":
        out_obj = inspect_key_file_permissions(args.key_file)
        rc = 0 if out_obj.get("chmod_600_ok") else 1
    else:
        client = HaloClient(
            key_file=args.key_file,
            region=args.region,
            base_url=args.base_url,
            environment_id=args.environment_id,
            timeout=args.timeout,
        )
        if args.cmd == "usage":
            status, summary, elapsed_ms = client.credit_summary(budget_usd=args.budget_usd, period=args.period)
            out_obj = {"http_status": status, "elapsed_ms": round(elapsed_ms, 2), "data": summary}
        elif args.cmd == "policies":
            status, items, elapsed_ms = client.list_policies(mode=args.mode)
            out_obj = {"http_status": status, "elapsed_ms": round(elapsed_ms, 2), "count": len(items), "data": items}
        elif args.cmd == "metrics":
            status, items, elapsed_ms = client.list_metrics()
            out_obj = {"http_status": status, "elapsed_ms": round(elapsed_ms, 2), "count": len(items), "data": items}
        elif args.cmd == "conditions":
            status, items, elapsed_ms = client.list_conditions(environment_id=args.environment_id)
            out_obj = {"http_status": status, "elapsed_ms": round(elapsed_ms, 2), "count": len(items), "data": items}
        elif args.cmd == "models":
            out_obj = client.probe_models_endpoint()
        elif args.cmd == "probe":
            out_obj = client.probe_readonly(budget_usd=args.budget_usd)
        else:
            raise ValueError(f"Unknown command: {args.cmd}")
        rc = 0

    rendered = json.dumps(out_obj, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(json.dumps({"cmd": args.cmd, "out": out_path.name, "bytes_written": out_path.stat().st_size}, indent=2))
    else:
        sys.stdout.write(rendered)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
