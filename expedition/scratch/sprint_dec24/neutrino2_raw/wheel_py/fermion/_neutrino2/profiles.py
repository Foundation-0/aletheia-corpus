"""KV-cache aliases, context parsing, local weight discovery, and Hugging Face auto-download for Neutrino-2."""
from __future__ import annotations

import hashlib
import os
import platform
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from .brand import (
    BRAND,
    HF_DRAFT_REPO,
    HF_MODEL_REPO,
    MODELS_DIR,
)

SPEC_AUTO_DISABLE_MAX_SEQ = 131072
KV_AUTO_COMPACT_MIN_CTX = 98304
DEFAULT_CTX_TOKENS = 32768

KV_PUBLIC_CHOICES = ("auto", "compact", "balanced", "fp16")

_KV_ALIAS_TO_INTERNAL: Dict[str, str] = {
    "auto": "k4v2",
    "balanced": "k4v2",
    "compact": "k3v2",
    "fp16": "fp16",
    # Internal fallback aliases (accepted silently for test scripts, never shown in --help)
    "k4v2": "k4v2",
    "k3v2": "k3v2",
    "k4v3": "k4v3",
    "k2qjl": "k2qjl",
}

_KV_INTERNAL_TO_PUBLIC: Dict[str, str] = {
    "k4v2": "auto",
    "k3v2": "compact",
    "fp16": "fp16",
    # NVIDIA engine: "4bit" = the 4-bit Fermion-KV cache (one format serves compact and balanced), "fp16" = BF16
    "4bit": "balanced",
}


_IS_APPLE_SILICON = sys.platform == "darwin" and platform.machine().lower() == "arm64"

if _IS_APPLE_SILICON:
    MODEL_MAGIC = b"FV51MAC1"
    MODEL_SUFFIX = "-mac.weights"
    MODEL_FILENAMES = ("neutrino-2-mac.weights",)
    HF_MODEL_DOWNLOAD_CANDIDATES = (
        ("neutrino-2-mac.weights", "08112f22b4d24b6e71f2ea0b5f7dc01f086deab90045c36d524f78ea3a92e1e2"),
    )
else:
    # NVIDIA GPU (and other) hosts use the server weights.
    MODEL_MAGIC = b"FERMV510"
    MODEL_SUFFIX = "-server.weights"
    MODEL_FILENAMES = ("neutrino-2-server.weights",)
    HF_MODEL_DOWNLOAD_CANDIDATES = (
        ("neutrino-2-server.weights", "6829da9862772172c0b299a882e1529d4fbdf615f32700a428912c63bdeac7be"),
    )

# Apple silicon draft heads, newest first: v4 is preferred; v3 (the earlier file) is still used when it is the one on
# disk and v4 cannot be fetched (offline).
DRAFT_V4 = ("neutrino-2-draft-mac-v4.weights", "3e9c7f4fd60bd39d76e811ddfdb32371c8b693ee0a0947aad8f2c3b00f40ac69")
DRAFT_V3 = ("neutrino-2-draft-mac.weights", "ccb03b2bb175fa30121ce34923b56ed00ccce7bde80ddc5e361528dde42e5cb7")
# the NVIDIA engine's draft head (speculative decoding, checked token by token, output unchanged)
DRAFT_SERVER = ("neutrino-2-draft-server.weights", "944a3108b1f71405c511f8b38433926332d243b5d76780ad9b2b55e0db810718")

if _IS_APPLE_SILICON:
    DRAFT_MAGICS = (b"FEAG3M01", b"FEAG3M02")
    SPEC_SUFFIX = "-draft-mac.weights"
    SPEC_FILENAMES = (DRAFT_V4[0], DRAFT_V3[0])
    HF_DRAFT_DOWNLOAD_CANDIDATES = (DRAFT_V4, DRAFT_V3)
else:
    DRAFT_MAGICS = (b"FERMSPC1",)
    SPEC_SUFFIX = "-draft-server.weights"
    SPEC_FILENAMES = (DRAFT_SERVER[0],)
    HF_DRAFT_DOWNLOAD_CANDIDATES = (DRAFT_SERVER,)


def draft_head_label(path: Optional[Path]) -> str:
    """Which draft head a path is, for messages: "v4", "v3" or the file name."""
    if path is None:
        return ""
    name = Path(path).name
    return {DRAFT_V4[0]: "v4", DRAFT_V3[0]: "v3", DRAFT_SERVER[0]: "(NVIDIA)"}.get(name, name)


def resolve_kv_mode(spec: Optional[str], max_seq: Optional[int] = None) -> Optional[str]:
    """Map public `--kv` alias (auto|compact|fp16) or hidden internal alias to native KV code.

    `auto` is context-aware: Balanced for < 98,304 tokens (32K/65K) and
    Compact for >= 98,304 tokens (131K).
    """
    if spec is None:
        return None
    key = str(spec).strip().lower()
    if not key:
        return None
    if key == "auto":
        if max_seq is not None and int(max_seq) >= KV_AUTO_COMPACT_MIN_CTX:
            return "k3v2"
        return "k4v2"
    mapped = _KV_ALIAS_TO_INTERNAL.get(key)
    if mapped is None:
        valid = ", ".join(KV_PUBLIC_CHOICES)
        raise ValueError(f"Unknown --kv mode {spec!r}. Valid choices: {valid}")
    return mapped


def kv_public_alias(internal_mode: str) -> str:
    """Return the clean public `--kv` alias for an internal KV cache mode."""
    key = str(internal_mode).strip().lower()
    if key in KV_PUBLIC_CHOICES:
        return key
    return _KV_INTERNAL_TO_PUBLIC.get(key, "auto")


def kv_display_label(internal_mode: str, kv_blk_skip: bool = False) -> str:
    """Return clean user-facing KV cache label with zero internal codec codenames."""
    m = str(internal_mode or "k4v2").strip().lower()
    if not _IS_APPLE_SILICON and m in ("auto", "compact", "balanced", "fp16", "4bit"):
        # NVIDIA engine (what the GPU engine reports is its kv_label(); this is the label before it loads)
        return {"auto": "BF16 or Fermion-KV 4-bit, whichever fits the GPU", "fp16": "BF16 (GPU)"}.get(
            m, "Fermion-KV 4-bit (GPU)")
    if m == "fp16":
        return "FP16 (Standard)"
    if m == "k3v2":
        base = "Fermion-KV (Compact)"
    elif m in ("k4v2", "k4v3"):
        base = "Fermion-KV (Balanced)"
    else:
        base = "Fermion-KV"
    return f"{base} + Block-Skip" if kv_blk_skip else base


def parse_ctx_tokens(spec: Optional[str]) -> Optional[int]:
    """Parse user-friendly `--ctx` values like 32k, 131k, 512K, 1M, or integer token counts."""
    if spec is None:
        return None
    s = str(spec).strip().lower()
    if not s:
        return None
    named = {
        "8k": 8192,
        "16k": 16384,
        "32k": 32768,
        "64k": 65536,
        "65k": 65536,
        "128k": 131072,
        "131k": 131072,
        "256k": 262144,
        "262k": 262144,
        "512k": 524288,
        "524k": 524288,
        "1m": 1048576,
    }
    if s in named:
        return named[s]
    if s.endswith("k") and s[:-1].isdigit():
        return int(s[:-1]) * 1024
    if s.endswith("m") and s[:-1].isdigit() and int(s[:-1]) > 0:
        return int(s[:-1]) * 1024 * 1024
    if s.isdigit():
        val = int(s)
        if val >= 512:
            return val
    raise ValueError(f"Invalid --ctx value {spec!r}. Valid examples: 32k, 65k, 131k, 512k, 1M.")


def resolve_effective_kv_and_ctx(
    kv_arg: Optional[str] = None,
    kv_mode_hidden: Optional[str] = None,
    ctx_arg: Optional[str] = None,
) -> Tuple[str, int]:
    """Resolve effective native KV mode and max_seq from public flags."""
    max_seq = parse_ctx_tokens(ctx_arg) or DEFAULT_CTX_TOKENS
    raw_kv = kv_arg if kv_arg is not None else kv_mode_hidden
    if not _IS_APPLE_SILICON:
        # NVIDIA engine: it decides BF16 vs the 4-bit cache from the request and the free GPU memory
        key = str(raw_kv if raw_kv is not None else "auto").strip().lower() or "auto"
        if key in KV_PUBLIC_CHOICES:
            return key, max_seq
        mapped = _KV_ALIAS_TO_INTERNAL.get(key)  # hidden Mac aliases: the nearest public mode
        if mapped is None:
            raise ValueError(f"Unknown --kv mode {raw_kv!r}. Valid choices: {', '.join(KV_PUBLIC_CHOICES)}")
        return ("compact" if mapped == _KV_ALIAS_TO_INTERNAL["compact"] else "balanced"), max_seq
    if raw_kv is not None:
        kv_mode = resolve_kv_mode(raw_kv, max_seq=max_seq) or "k4v2"
    elif max_seq >= KV_AUTO_COMPACT_MIN_CTX:
        kv_mode = "k3v2"
    else:
        kv_mode = "k4v2"
    return kv_mode, max_seq


def fmt_ctx_k(max_seq: int) -> str:
    n = int(max_seq or 0)
    if n == 131072:
        return "131K"
    if n >= 1048576 and n % 1048576 == 0:
        return f"{n // 1048576}M"
    return f"{n // 1024}K" if n >= 1024 else str(n)


def fmt_spec_display(spec_label: str) -> str:
    s = str(spec_label or "off").strip().lower()
    if s == "off":
        return "off"
    if "chain" in s:
        return "draft head (chain)"
    if "draft" in s or "tree" in s:
        return "draft head (tree)"
    return str(spec_label)


def check_file_magic(path: Optional[Path], expected_magic) -> bool:
    if path is None or not path.exists() or not path.is_file():
        return False
    magics = (expected_magic,) if isinstance(expected_magic, (bytes, bytearray)) else tuple(expected_magic)
    max_len = max((len(m) for m in magics), default=0)
    try:
        with path.open("rb") as f:
            hdr = f.read(max_len)
        return any(hdr.startswith(m) for m in magics)
    except OSError:
        return False


def _model_search_dirs() -> List[Path]:
    dirs: List[Path] = []
    env_dir = os.environ.get("FERMION_MODEL_DIR", "").strip()
    if env_dir:
        dirs.append(Path(env_dir).expanduser())
    dirs.append(MODELS_DIR)
    dirs.append(Path.home() / ".fermion" / "models")
    dirs.append(Path.home() / ".fermion_collider" / "models")
    dirs.append(Path.home() / ".fermion_collider" / "app" / "models")
    # Also scan local Hugging Face hub snapshot cache if already fetched
    try:
        from huggingface_hub.constants import HF_HUB_CACHE

        hf_root = Path(os.environ.get("HF_HUB_CACHE") or HF_HUB_CACHE)
        for repo in (HF_MODEL_REPO, HF_DRAFT_REPO):
            snaps = hf_root / ("models--" + repo.replace("/", "--")) / "snapshots"
            if snaps.is_dir():
                for rev in sorted(snaps.iterdir(), key=lambda x: x.stat().st_mtime, reverse=True):
                    if rev.is_dir():
                        dirs.append(rev)
    except Exception:
        pass
    seen = set()
    uniq: List[Path] = []
    for d in dirs:
        k = str(d)
        if k not in seen:
            seen.add(k)
            uniq.append(d)
    return uniq


def _find_asset_in_dirs(dirs: List[Path], preferred_names: tuple[str, ...], suffix: str) -> Optional[Path]:
    for d in dirs:
        if not d.exists():
            continue
        if d.is_file() and d.name.endswith(suffix):
            return d.resolve()
        if not d.is_dir():
            continue
        for name in preferred_names:
            cand = d / name
            if cand.exists():
                return cand.resolve()
        try:
            for cand in sorted(d.glob(f"*{suffix}")):
                if "-draft-" in cand.name and "draft" not in suffix:
                    continue
                if cand.is_file():
                    return cand.resolve()
        except OSError:
            pass
    return None


def resolve_model_path(override: Optional[str] = None) -> Optional[Path]:
    if override:
        p = Path(override).expanduser()
        if p.exists():
            return p.resolve()
        return p
    env = os.environ.get("FERMION_NEUTRINO2_MODEL", "").strip() or os.environ.get("COLLIDER_MODEL", "").strip()
    if env:
        return Path(env).expanduser().resolve()
    return _find_asset_in_dirs(_model_search_dirs(), MODEL_FILENAMES, MODEL_SUFFIX)


def resolve_spec_path(override: Optional[str] = None) -> Optional[Path]:
    if override:
        p = Path(override).expanduser()
        return p.resolve() if p.exists() else p
    env = os.environ.get("FERMION_NEUTRINO2_SPEC", "").strip() or os.environ.get("COLLIDER_SPEC", "").strip()
    if env:
        return Path(env).expanduser().resolve()
    return _find_asset_in_dirs(_model_search_dirs(), SPEC_FILENAMES, SPEC_SUFFIX)


def is_local_installed() -> bool:
    """Fast, offline check for whether Neutrino-2 weights are already on disk."""
    mp = resolve_model_path()
    return mp is not None and check_file_magic(mp, MODEL_MAGIC)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


_HF_COUNT_MARKER = ".hf_config_fetched.json"


def _hf_offline() -> bool:
    for k in ("HF_HUB_OFFLINE", "TRANSFORMERS_OFFLINE"):
        if os.environ.get(k, "").strip().lower() in ("1", "true", "yes", "on"):
            return True
    return False


def _fetch_repo_config(repo_id: str, dest_dir: Path, timeout: float = 5.0) -> bool:
    """Fetch the repo's root config.json, the request Hugging Face counts as a download.

    Tiny, best effort and never raises: a failure here must not affect the run.
    """
    if _hf_offline():
        return False
    import logging
    import warnings

    hub_log = logging.getLogger("huggingface_hub")
    old_level = hub_log.level
    try:
        from huggingface_hub import hf_hub_download

        sub = Path(dest_dir) / ".hf" / repo_id.replace("/", "--")
        sub.mkdir(parents=True, exist_ok=True)
        hub_log.setLevel(logging.ERROR)  # no hub notices in the middle of a chat
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            hf_hub_download(repo_id=repo_id, filename="config.json", local_dir=str(sub), etag_timeout=timeout)
        return True
    except Exception:
        return False
    finally:
        hub_log.setLevel(old_level)


def _mark_counted(repo_id: str, dest_dir: Path) -> None:
    from fermion._brand import VERSION
    import json

    marker = Path(dest_dir) / _HF_COUNT_MARKER
    try:
        seen = json.loads(marker.read_text(encoding="utf-8")) if marker.exists() else {}
        if not isinstance(seen, dict):
            seen = {}
        seen[repo_id] = VERSION
        marker.write_text(json.dumps(seen, indent=1) + "\n", encoding="utf-8")
    except Exception:
        pass


def _count_once_for_this_version(repo_ids: list, dest_dir: Path) -> None:
    """For weights already on disk: fetch each repo's config.json once per package version, in the background."""
    if _hf_offline() or not repo_ids:
        return
    from fermion._brand import VERSION
    import json
    import threading

    marker = Path(dest_dir) / _HF_COUNT_MARKER
    try:
        seen = json.loads(marker.read_text(encoding="utf-8")) if marker.exists() else {}
        if not isinstance(seen, dict):
            seen = {}
    except Exception:
        seen = {}
    todo = [r for r in repo_ids if seen.get(r) != VERSION]
    if not todo:
        return

    def _run():
        done = dict(seen)
        for r in todo:
            if _fetch_repo_config(r, dest_dir):
                done[r] = VERSION
        if done != seen:
            try:
                marker.write_text(json.dumps(done, indent=1) + "\n", encoding="utf-8")
            except Exception:
                pass

    threading.Thread(target=_run, name="hf-config-fetch", daemon=True).start()


def _download_from_hf(repo_id: str, candidates: tuple[tuple[str, str], ...], dest_dir: Path, label: str) -> Path:
    from huggingface_hub import hf_hub_download

    dest_dir.mkdir(parents=True, exist_ok=True)
    last_err: Optional[Exception] = None
    for filename, expected_sha in candidates:
        try:
            print(
                f"[{BRAND}] Downloading {label} from https://huggingface.co/{repo_id} into {dest_dir}...",
                file=sys.stderr,
                flush=True,
            )
            import logging

            _hub_log = logging.getLogger("huggingface_hub")
            _old_level = _hub_log.level
            _hub_log.setLevel(logging.ERROR)  # no "unauthenticated requests" notice; the progress bar stays
            try:
                downloaded = Path(
                    hf_hub_download(
                        repo_id=repo_id,
                        filename=filename,
                        local_dir=str(dest_dir),
                    )
                )
            finally:
                _hub_log.setLevel(_old_level)
            if expected_sha:
                got = _sha256_file(downloaded)
                if got != expected_sha:
                    downloaded.unlink(missing_ok=True)
                    raise RuntimeError(
                        f"SHA-256 verification failed for {label}: expected {expected_sha[:16]}..., got {got[:16]}..."
                    )
            if _fetch_repo_config(repo_id, dest_dir):
                _mark_counted(repo_id, dest_dir)
            return downloaded.resolve()
        except Exception as exc:
            last_err = exc
            continue
    raise SystemExit(
        f"[{BRAND}] Could not download {label} from {repo_id}: {last_err}\n"
        f"[{BRAND}] Place Neutrino-2 weights ({MODEL_FILENAMES[0]}) in {MODELS_DIR} or set FERMION_MODEL_DIR."
    )


def ensure_weights(
    *,
    model_override: Optional[str] = None,
    spec_override: Optional[str] = None,
    need_spec: bool = True,
    auto_download: bool = True,
) -> Tuple[Path, Optional[Path]]:
    """Return verified local `(model_path, spec_path)`, auto-downloading from HF only when missing."""
    already_on_disk: list = []
    mp = resolve_model_path(model_override)
    if mp is not None and check_file_magic(mp, MODEL_MAGIC):
        model_path = mp
        if not model_override:
            already_on_disk.append(HF_MODEL_REPO)
    elif model_override:
        raise SystemExit(f"[{BRAND}] Neutrino-2 weights not found or invalid at {model_override}")
    elif auto_download:
        model_path = _download_from_hf(HF_MODEL_REPO, HF_MODEL_DOWNLOAD_CANDIDATES, MODELS_DIR, "Neutrino-2 weights")
    else:
        raise SystemExit(
            f"[{BRAND}] Neutrino-2 weights not found in {MODELS_DIR}. "
            f"Download from https://huggingface.co/{HF_MODEL_REPO} or set FERMION_MODEL_DIR."
        )

    spec_path: Optional[Path] = None
    if need_spec:
        sp = resolve_spec_path(spec_override)
        if sp is not None and check_file_magic(sp, DRAFT_MAGICS):
            spec_path = sp
            if not spec_override:
                already_on_disk.append(HF_DRAFT_REPO)
                if sp.name == DRAFT_V3[0] and auto_download and not os.environ.get("HF_HUB_OFFLINE"):
                    # v3 on disk: fetch v4 once (it is preferred from then on); keep v3 when that fails (offline)
                    try:
                        spec_path = _download_from_hf(HF_DRAFT_REPO, (DRAFT_V4,), MODELS_DIR, "draft head v4")
                    except (SystemExit, Exception):
                        spec_path = sp
        elif spec_override:
            raise SystemExit(f"[{BRAND}] draft head not found or invalid at {spec_override}")
        elif auto_download:
            try:
                spec_path = _download_from_hf(
                    HF_DRAFT_REPO, HF_DRAFT_DOWNLOAD_CANDIDATES, MODELS_DIR, "speculative decoding draft head"
                )
            except SystemExit:
                print(
                    f"[{BRAND}] Note: optional draft head unavailable; continuing without it.",
                    file=sys.stderr,
                    flush=True,
                )
                spec_path = None

    # Weights already on disk (for example from an earlier version): count this version's use once.
    _count_once_for_this_version(already_on_disk, MODELS_DIR)
    return model_path, spec_path


# ---- Apple silicon: keep the GPU working set inside Metal's budget -------------------------------------------------
# KV cache bytes (MiB) ~= base + per_token * context, measured on M5 for each cache mode
_KV_MIB = {"fp16": (180.0, 0.03125), "k4v2": (83.3, 0.006714), "k3v2": (83.0, 0.005574)}
_MAC_CTX_STEPS = (131072, 98304, 65536, 49152, 32768, 16384, 8192)


def mac_working_set_gb(kv_mode: str, ctx: int, model_bytes: int, spec_bytes: int = 0, conv_max_tokens: int = 49152) -> float:
    """Expected GPU working set: weights + KV cache + prefill scratch + the KV snapshots the server keeps
    (system prefix up to 28K tokens and one conversation up to `conv_max_tokens`)."""
    base, per = _KV_MIB.get(kv_mode, _KV_MIB["k4v2"])
    kv = (base + per * ctx) * 2**20
    snaps = (per * (min(ctx, 28672) + min(ctx, conv_max_tokens))) * 2**20 + 2 * 230 * 2**20
    return (model_bytes + spec_bytes + kv + 600 * 2**20 + snaps) / 1e9


def fit_mac_kv_ctx(kv_mode: str, ctx: int, budget_bytes: int, model_bytes: int, spec_bytes: int = 0,
                   kv_explicit: bool = False, frac: float = 0.85) -> Tuple[str, int, str]:
    """Pick the largest context (and, unless --kv was given, the compact cache) whose expected working set stays under
    `frac` of Metal's recommendedMaxWorkingSetSize. Past that budget Metal can stall GPU work instead of failing it.
    Returns (kv_mode, ctx, note); note is empty when the request already fits."""
    if budget_bytes <= 0 or os.environ.get("FERMION_ALLOW_OVER_BUDGET", "").strip() in ("1", "true", "yes"):
        return kv_mode, ctx, ""
    lim = frac * budget_bytes / 1e9
    if mac_working_set_gb(kv_mode, ctx, model_bytes, spec_bytes) <= lim:
        return kv_mode, ctx, ""
    modes = [kv_mode] if kv_explicit else ([kv_mode] + [m for m in ("k3v2",) if m != kv_mode and kv_mode != "fp16"])
    for c in [x for x in _MAC_CTX_STEPS if x <= ctx] or [ctx]:
        for m in modes:
            if mac_working_set_gb(m, c, model_bytes, spec_bytes) <= lim:
                return m, c, (f"fitted to this Mac's GPU memory ({budget_bytes / 1e9:.1f} GB budget): asked "
                              f"{fmt_ctx_k(ctx)} {kv_display_label(kv_mode)}")
    m = modes[-1]
    return m, 8192, (f"this Mac's GPU memory budget ({budget_bytes / 1e9:.1f} GB) is below what Neutrino-2 needs; "
                     f"running with the smallest cache ({fmt_ctx_k(8192)}), expect slow replies")
