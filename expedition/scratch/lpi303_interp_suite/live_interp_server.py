#!/usr/bin/env python3
"""LPI-303A Live PyTorch Weight-Cloud Steering & Pacing Server (`PROTOCOL_V2`).

Pure Python stdlib HTTP/SSE/REST (`http.server.ThreadingHTTPServer`) on 127.0.0.1:8766.
Zero external web framework dependencies, zero network calls, zero disk weight mutation,
clean `heavy_model_loader.lock` serialization, interruptible token/layer pacing,
mid-generation hot hook updates, real Baseline vs Steered live diff, and
Capture-to-Insight (`interp_capture_v2`) export.

Zero bare assert statements (R4 3-mode safe).
"""
from __future__ import annotations

import argparse
import copy
import datetime
import errno
import fcntl
import gc
import inspect
import json
import math
import mimetypes
import os
import queue
import re
import signal
import stat
import sys
import tempfile
import threading
import time
import urllib.parse
import uuid
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")

SUITE_ROOT = Path(__file__).resolve().parent
if str(SUITE_ROOT) not in sys.path:
    sys.path.insert(0, str(SUITE_ROOT))

import torch
import torch.nn.functional as F

from geometry_extractor import (
    EPS,
    GeometryBundle,
    canonical_model_id,
    checkpoint_disk_fingerprint,
    extract_weight_geometry,
    list_models_payload,
    load_hf_model,
    probe_cuda_runtime,
    release_cuda_memory,
)
from hook_engine import (
    ActivationSnapshot,
    HookSession,
    PatchStore,
    TelemetrySession,
    count_enabled_ops,
    empty_hook_program,
    get_model_layers,
    normalize_hook_program,
)
from weight_groups import WeightGroupStore

V1_BUNDLE_FALLBACK = (
    SUITE_ROOT.parent / "lpi302_interp_panel_v1" / "app" / "data" / "panel_bundle.json"
)
CAPTURES_DIR = SUITE_ROOT / "captures"
GROUPS_DIR = SUITE_ROOT / "groups"
SAFE_ID_RE = re.compile(r"^[A-Za-z0-9._-]{1,128}$")


def _default_heavy_lock_path() -> Path:
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    return base / "aletheia-locks" / "heavy_model_loader.lock"


class HeavyLoaderLock:
    """Safe non-symlink flock guard matching `host_resource_guard.py` (`heavy_model_loader.lock`)."""

    def __init__(self, lock_path: Path | None = None, wait_seconds: float = 30.0) -> None:
        self.lock_path = lock_path or _default_heavy_lock_path()
        self.wait_seconds = max(0.0, float(wait_seconds))
        self._fd: int = -1

    def __enter__(self) -> HeavyLoaderLock:
        # Skip nested lock if parent host_resource_guard.py already holds it for us
        if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1":
            return self
        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0)
        deadline = time.monotonic() + self.wait_seconds
        while True:
            fd = -1
            try:
                fd = os.open(str(self.lock_path), flags, 0o600)
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode):
                    raise RuntimeError(f"Lock path is not regular file: {self.lock_path}")
                os.fchmod(fd, 0o600)
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                meta = json.dumps({"pid": os.getpid(), "component": "live_interp_server"}) + "\n"
                os.lseek(fd, 0, os.SEEK_SET)
                os.ftruncate(fd, 0)
                os.write(fd, meta.encode("utf-8"))
                self._fd = fd
                return self
            except BlockingIOError:
                if fd >= 0:
                    try:
                        os.close(fd)
                    except OSError:
                        pass
                if time.monotonic() >= deadline:
                    raise TimeoutError(f"Timed out waiting for {self.lock_path}")
                time.sleep(0.15)
            except Exception:
                if fd >= 0:
                    try:
                        os.close(fd)
                    except OSError:
                        pass
                raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._fd >= 0:
            try:
                fcntl.flock(self._fd, fcntl.LOCK_UN)
            except OSError:
                pass
            try:
                os.close(self._fd)
            except OSError:
                pass
            self._fd = -1


def _utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=".tmp_", suffix=".json")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(payload, f, separators=(",", ":"), ensure_ascii=True)
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _kl_from_logits(base_logits: torch.Tensor, steer_logits: torch.Tensor) -> float:
    """Exact KL(P_baseline || P_steered) in nats (>= 0)."""
    p_log = F.log_softmax(base_logits.float(), dim=-1)
    q_log = F.log_softmax(steer_logits.float(), dim=-1)
    p = p_log.exp()
    kl = float((p * (p_log - q_log)).sum().item())
    if not math.isfinite(kl):
        return 0.0
    return max(0.0, kl)


def _top_k_probs(logits: torch.Tensor, tokenizer: Any, k: int = 5) -> list[list[Any]]:
    probs = F.softmax(logits.float(), dim=-1)
    vals, idxs = torch.topk(probs, k=min(k, int(probs.shape[-1])))
    out: list[list[Any]] = []
    for v, idx in zip(vals.tolist(), idxs.tolist()):
        tok_s = tokenizer.decode([int(idx)], skip_special_tokens=False)
        out.append([tok_s, round(float(v), 5)])
    return out


class SSEHub:
    """Thread-safe Server-Sent Events fan-out broker."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._subs: set[queue.Queue[tuple[str, str] | None]] = set()
        self.closed = False

    def subscribe(self) -> queue.Queue[tuple[str, str] | None]:
        q: queue.Queue[tuple[str, str] | None] = queue.Queue(maxsize=512)
        with self._lock:
            if not self.closed:
                self._subs.add(q)
            else:
                q.put_nowait(None)
        return q

    def unsubscribe(self, q: queue.Queue[tuple[str, str] | None]) -> None:
        with self._lock:
            self._subs.discard(q)

    def close(self) -> None:
        with self._lock:
            self.closed = True
            subs = list(self._subs)
            self._subs.clear()
        for q in subs:
            try:
                q.put_nowait(None)
            except queue.Full:
                pass

    def broadcast(self, event: str, data: dict[str, Any]) -> None:
        payload = json.dumps(data, separators=(",", ":"), ensure_ascii=True)
        with self._lock:
            if self.closed:
                return
            subs = list(self._subs)
        for q in subs:
            try:
                q.put_nowait((event, payload))
            except queue.Full:
                try:
                    q.get_nowait()
                except queue.Empty:
                    pass
                try:
                    q.put_nowait((event, payload))
                except queue.Full:
                    pass


class InterpEngine:
    """Stateful PyTorch model, hook program, pacing controller, and capture exporter."""

    def __init__(self, captures_dir: Path = CAPTURES_DIR, groups_dir: Path = GROUPS_DIR) -> None:
        self.captures_dir = captures_dir
        self.captures_dir.mkdir(parents=True, exist_ok=True)
        self.groups_store = WeightGroupStore(groups_dir, cache_dir=SUITE_ROOT / "cache")
        self.sse = SSEHub()

        self._model_lock = threading.RLock()
        self._pace_cond = threading.Condition()

        self.model: torch.nn.Module | None = None
        self.tokenizer: Any = None
        self.model_meta: dict[str, Any] | None = None
        self.bundle: GeometryBundle | None = None
        self.disk_fingerprint: dict[str, Any] | None = None
        self._forward_cache_kw: str = "cache"
        self._supports_logits_to_keep: bool = False

        self.hook_program: dict[str, Any] = empty_hook_program()
        self.hook_version: int = 0
        self.patch_store = PatchStore()

        # Pacing & execution control state (protected by _pace_cond)
        self.pace: dict[str, Any] = {
            "tok_per_sec": 2.0,
            "ms_per_layer": 0,
            "step_mode": "stream",
        }
        self.state: str = "idle"  # idle | loading | running | paused
        self._paused: bool = False
        self._token_credit: int = 0
        self._layer_credit: int = 0
        self._active_run_id: str | None = None
        self._run_seq: int = 0
        self._cancel_run: bool = False
        self._run_thread: threading.Thread | None = None

        # Latest run telemetry for instant snapshots, recompute_current, and capture save
        self._last_run: dict[str, Any] | None = None
        self._last_snapshot: ActivationSnapshot | None = None

    def vram_mib(self) -> float:
        info = probe_cuda_runtime()
        return float(info["vram_used_mib"])

    def status_payload(self) -> dict[str, Any]:
        with self._pace_cond:
            pace_copy = dict(self.pace)
            state = self.state
        loaded = self.model_meta["model_id"] if self.model_meta else None
        device = self.model_meta["device"] if self.model_meta else "cpu"
        return {
            "state": state,
            "loaded_model": loaded,
            "device": device,
            "vram_mib": self.vram_mib(),
            "pace": pace_copy,
            "step_mode": pace_copy["step_mode"],
            "active_hook_count": count_enabled_ops(self.hook_program),
        }

    def health_payload(self) -> dict[str, Any]:
        st = self.status_payload()
        cuda_info = probe_cuda_runtime()
        return {
            "ok": True,
            "mode": "live",
            **st,
            "cuda_available": cuda_info["cuda_available"],
            "active_hooks": copy.deepcopy(self.hook_program),
        }

    def _broadcast_status(self) -> None:
        self.sse.broadcast("status", self.status_payload())

    # ------------------------------------------------------------------
    # Model Lifecycle
    # ------------------------------------------------------------------
    def load_model(self, model_id: str, device: str = "auto", delta_mode: bool | None = None) -> dict[str, Any]:
        cid = canonical_model_id(model_id)
        self.stop_run()
        with self._model_lock:
            with self._pace_cond:
                self.state = "loading"
            self._broadcast_status()
            try:
                self._unload_locked()
                with HeavyLoaderLock():
                    fp = checkpoint_disk_fingerprint(cid, full_sha256=False)
                    model, tok, meta = load_hf_model(cid, device=device)
                    bundle = extract_weight_geometry(
                        cid, model=model, delta_mode=delta_mode, use_cache=True
                    )
                sig_params = inspect.signature(model.forward).parameters
                self._forward_cache_kw = "cache" if "cache" in sig_params else "past_key_values"
                self._supports_logits_to_keep = "logits_to_keep" in sig_params

                self.model = model
                self.tokenizer = tok
                self.model_meta = meta
                self.bundle = bundle
                self.disk_fingerprint = fp
                self.hook_program = empty_hook_program()
                self.hook_version += 1
                self.patch_store.clear()
                self._last_run = None
                self._last_snapshot = None
                with self._pace_cond:
                    self.state = "idle"
                self._broadcast_status()
                g = bundle.geometry
                return {
                    "ok": True,
                    "model_id": cid,
                    "device": meta["device"],
                    "dtype": meta["dtype"],
                    "device_note": meta["device_note"],
                    "vram_mib": self.vram_mib(),
                    "n_layers": g["n_layers"],
                    "d_model": g["d_model"],
                    "n_heads": g["n_heads"],
                    "d_mlp": g["d_mlp"],
                    "node_count": len(g["nodes"]),
                    "var3": g["basis"]["var3"],
                    "load_s": meta["load_s"],
                    "weights_disk_unmodified": True,
                }
            except Exception:
                with self._pace_cond:
                    self.state = "idle"
                self._broadcast_status()
                raise

    def _unload_locked(self) -> None:
        if self.model is not None:
            del self.model
            self.model = None
        if self.tokenizer is not None:
            del self.tokenizer
            self.tokenizer = None
        self.model_meta = None
        self.bundle = None
        self.disk_fingerprint = None
        self._last_run = None
        self._last_snapshot = None
        self.patch_store.clear()
        release_cuda_memory()

    def unload_model(self) -> dict[str, Any]:
        self.stop_run()
        with self._model_lock:
            self._unload_locked()
            with self._pace_cond:
                self.state = "idle"
        self._broadcast_status()
        return {"ok": True, "loaded_model": None, "vram_mib": self.vram_mib()}

    def get_geometry(self, model_id: str | None = None) -> dict[str, Any]:
        with self._model_lock:
            if model_id:
                bundle = extract_weight_geometry(model_id, use_cache=True)
                return {"ok": True, **bundle.geometry}
            if self.bundle is None:
                raise RuntimeError("No model is currently loaded; call POST /api/model/load first")
            return {"ok": True, **self.bundle.geometry}

    # ------------------------------------------------------------------
    # Hooks, Snapshots & Pacing
    # ------------------------------------------------------------------
    def set_hooks(self, raw_program: dict[str, Any], recompute_current: bool = False) -> dict[str, Any]:
        norm = normalize_hook_program(raw_program)
        with self._pace_cond:
            self.hook_program = norm
            self.hook_version += 1
            cur_state = self.state
            self._pace_cond.notify_all()
        self._broadcast_status()
        if recompute_current and cur_state == "idle" and self._last_run is not None and self.model is not None:
            # Immediate single-pass baseline vs steered diff re-evaluation on active prompt
            threading.Thread(
                target=self._recompute_current_prompt,
                name="interp-recompute",
                daemon=True,
            ).start()
        return {
            "ok": True,
            "active_hooks": count_enabled_ops(norm),
            "active_hook_count": count_enabled_ops(norm),
            "hook_version": self.hook_version,
            "hook_program": norm,
        }

    def snapshot_patch(self, node_ids: list[str], label: str = "A") -> dict[str, Any]:
        if not node_ids:
            raise ValueError("node_ids must be a non-empty list")
        snap = self._last_snapshot
        if snap is None:
            raise RuntimeError("No activations captured yet; run a prompt first")
        rec = snap.extract_patch_record(node_ids, label=label, bundle=self.bundle)
        self.patch_store.put(rec)
        return {
            "ok": True,
            "patch_id": rec["patch_id"],
            "label": rec["label"],
            "dim": rec["dim"],
            "norm": rec["norm"],
            "node_count": len(rec["node_ids"]),
            "node_ids": rec["node_ids"],
        }

    def set_pace(self, body: dict[str, Any]) -> dict[str, Any]:
        with self._pace_cond:
            if "tok_per_sec" in body:
                v = body["tok_per_sec"]
                if v is None or v == "" or str(v).upper() == "MAX":
                    self.pace["tok_per_sec"] = None
                else:
                    fv = float(v)
                    if not math.isfinite(fv) or fv <= 0.0:
                        raise ValueError("tok_per_sec must be positive finite float or null")
                    self.pace["tok_per_sec"] = max(0.05, min(200.0, fv))
            if "ms_per_layer" in body and body["ms_per_layer"] is not None:
                ms = int(body["ms_per_layer"])
                self.pace["ms_per_layer"] = max(0, min(1000, ms))
            if "step_mode" in body and body["step_mode"] is not None:
                sm = str(body["step_mode"]).strip().lower()
                if sm not in ("stream", "step_token", "step_layer"):
                    raise ValueError(f"Unsupported step_mode {sm!r}")
                self.pace["step_mode"] = sm
                if sm == "stream" and self.state == "paused" and not self._paused:
                    self.state = "running"
            pace_copy = dict(self.pace)
            self._pace_cond.notify_all()
        self._broadcast_status()
        return {"ok": True, "pace": pace_copy}

    def control(self, action: str) -> dict[str, Any]:
        act = str(action or "").strip().lower()
        if act not in ("pause", "resume", "step_token", "step_layer", "step_next", "stop"):
            raise ValueError(f"Unknown control action {action!r}")
        if act == "stop":
            self.stop_run()
            return {"ok": True, "action": "stop", "state": self.state, "step_mode": self.pace["step_mode"]}

        with self._pace_cond:
            if act == "pause":
                self._paused = True
                if self.state == "running":
                    self.state = "paused"
            elif act == "resume":
                self._paused = False
                self.pace["step_mode"] = "stream"
                if self._active_run_id is not None:
                    self.state = "running"
            elif act in ("step_token", "step_next"):
                if act == "step_next" and self.pace["step_mode"] == "step_layer":
                    self._layer_credit += 1
                else:
                    self.pace["step_mode"] = "step_token"
                    self._token_credit += 1
                self._paused = False
            elif act == "step_layer":
                self.pace["step_mode"] = "step_layer"
                self._layer_credit += 1
                self._paused = False
            state_out = self.state
            sm_out = self.pace["step_mode"]
            self._pace_cond.notify_all()
        self._broadcast_status()
        return {"ok": True, "action": act, "state": state_out, "step_mode": sm_out}

    def stop_run(self) -> None:
        with self._pace_cond:
            self._cancel_run = True
            self._paused = False
            self._pace_cond.notify_all()
            th = self._run_thread
        if th is not None and th.is_alive() and th is not threading.current_thread():
            th.join(timeout=5.0)
        with self._pace_cond:
            self._active_run_id = None
            if self.state in ("running", "paused"):
                self.state = "idle"
            self._cancel_run = False
        self._broadcast_status()

    # ------------------------------------------------------------------
    # Forward Step Helpers (Real PyTorch, Zero Weight Mutation)
    # ------------------------------------------------------------------
    def _model_forward(
        self,
        input_ids: torch.Tensor,
        *,
        cache: Any = None,
        use_cache: bool = True,
    ) -> tuple[torch.Tensor, Any]:
        """Run one no-grad forward pass cleanly across causal/diffusion/encoder models."""
        assert_model = self.model
        meta = self.model_meta
        if assert_model is None or meta is None:
            raise RuntimeError("No model loaded")
        kind = meta["kind"]
        with torch.no_grad():
            if kind == "encoder":
                out = assert_model(input_ids=input_ids)
                # Project last hidden state through word embeddings for logit-lens readout
                h_last = out.last_hidden_state[:, -1, :]
                W_emb = assert_model.embeddings.word_embeddings.weight
                logits = F.linear(h_last, W_emb)[0]
                return logits, None

            kw: dict[str, Any] = {"input_ids": input_ids, "use_cache": use_cache}
            if cache is not None:
                kw[self._forward_cache_kw] = cache
            if self._supports_logits_to_keep:
                kw["logits_to_keep"] = 1
            out = assert_model(**kw)
            logits = out.logits[0, -1, :]
            next_cache = getattr(out, "cache", None)
            if next_cache is None and hasattr(out, "past_key_values"):
                next_cache = out.past_key_values
            return logits, next_cache

    def _batched_logit_lens(self, states: list[torch.Tensor | None]) -> torch.Tensor | None:
        """Compute [L, V] logit-lens logits in ONE single BLAS GEMM."""
        if self.model is None or self.model_meta is None:
            return None
        valid = [s for s in states if s is not None]
        if len(valid) != len(states) or not valid:
            return None
        dev = next(self.model.parameters()).device
        dt = next(self.model.parameters()).dtype
        H = torch.stack(valid, dim=0).to(device=dev, dtype=dt)  # [L, d]
        with torch.no_grad():
            if self.model_meta["kind"] == "encoder":
                W_emb = self.model.embeddings.word_embeddings.weight
                return F.linear(H, W_emb).float().cpu()
            normed = self.model.model.norm(H)
            return self.model.lm_head(normed).float().cpu()

    def _run_paired_step(
        self,
        base_input: torch.Tensor,
        steer_input: torch.Tensor,
        base_cache: Any,
        steer_cache: Any,
        hook_prog: dict[str, Any],
        run_baseline_diff: bool,
        use_cache: bool,
    ) -> dict[str, Any]:
        """Run clean baseline + hooked steered forward step and collect full telemetry."""
        if self.model is None or self.bundle is None or self.model_meta is None or self.tokenizer is None:
            raise RuntimeError("No model loaded")
        kind = self.model_meta["kind"]
        has_hooks = count_enabled_ops(hook_prog) > 0
        same_input = bool(
            base_cache is None
            and steer_cache is None
            and base_input.shape == steer_input.shape
            and torch.equal(base_input, steer_input)
        )

        # 1. Baseline pass (ZERO hooks attached!)
        with TelemetrySession(self.model, kind, self.bundle, capture_snapshot=True) as base_tel:
            base_logits, next_base_cache = self._model_forward(
                base_input, cache=base_cache, use_cache=use_cache
            )

        # 2. Steered pass (with HookSession attached when hooks are active or stream diverged)
        if not has_hooks and same_input:
            # Exact zero-hook parity fast path on identical input
            steer_logits = base_logits
            next_steer_cache = copy.deepcopy(next_base_cache) if (use_cache and next_base_cache is not None) else None
            steer_tel = base_tel
        else:
            with HookSession(
                self.model,
                kind,
                hook_prog,
                bundle=self.bundle,
                patch_store=self.patch_store,
            ), TelemetrySession(self.model, kind, self.bundle, capture_snapshot=True) as s_tel:
                steer_logits, next_steer_cache = self._model_forward(
                    steer_input, cache=steer_cache, use_cache=use_cache
                )
            steer_tel = s_tel

        # Snapshot latest steered activations for A->B cross-patch
        self._last_snapshot = steer_tel.snapshot

        n_layers = int(self.bundle.geometry["n_layers"])
        # Compute per-layer ripple |h_steered - h_baseline|
        ripple_by_layer: list[float] = []
        base_xyz_list: list[list[float]] = []
        steer_xyz_list: list[list[float]] = []
        base_lxyz_list: list[list[float]] = []
        steer_lxyz_list: list[list[float]] = []

        for l_idx in range(n_layers):
            hb = base_tel.resid_last[l_idx]
            hs = steer_tel.resid_last[l_idx]
            if hb is not None and hs is not None:
                rip = float((hs - hb).norm().item())
                b_xyz, b_lxyz = self.bundle.project_residual(hb, l_idx)
                s_xyz, s_lxyz = self.bundle.project_residual(hs, l_idx)
            else:
                rip = 0.0
                z_l = round(-1.0 + 2.0 * (float(l_idx) / max(n_layers - 1, 1)), 5)
                b_xyz, b_lxyz = [0.0, 0.0, 0.0], [0.0, 0.0, z_l]
                s_xyz, s_lxyz = [0.0, 0.0, 0.0], [0.0, 0.0, z_l]
            ripple_by_layer.append(round(rip, 5))
            base_xyz_list.append(b_xyz)
            steer_xyz_list.append(s_xyz)
            base_lxyz_list.append(b_lxyz)
            steer_lxyz_list.append(s_lxyz)

        # Batched logit lens across all L layers
        base_ll = self._batched_logit_lens(base_tel.resid_last) if run_baseline_diff else None
        steer_ll = self._batched_logit_lens(steer_tel.resid_last)

        layer_kls: list[float] = []
        layer_top_steer: list[list[list[Any]]] = []
        layer_top_base: list[list[list[Any]]] = []
        for l_idx in range(n_layers):
            if steer_ll is not None and base_ll is not None:
                kl_l = _kl_from_logits(base_ll[l_idx], steer_ll[l_idx])
                ts = _top_k_probs(steer_ll[l_idx], self.tokenizer, k=5)
                tb = _top_k_probs(base_ll[l_idx], self.tokenizer, k=5)
            else:
                kl_l = _kl_from_logits(base_logits, steer_logits)
                ts = _top_k_probs(steer_logits, self.tokenizer, k=5)
                tb = _top_k_probs(base_logits, self.tokenizer, k=5)
            layer_kls.append(round(kl_l, 6))
            layer_top_steer.append(ts)
            layer_top_base.append(tb)

        total_kl = round(_kl_from_logits(base_logits, steer_logits), 6)
        top_probs = _top_k_probs(steer_logits, self.tokenizer, k=5)
        base_top_probs = _top_k_probs(base_logits, self.tokenizer, k=5)

        return {
            "base_logits": base_logits.float().cpu(),
            "steer_logits": steer_logits.float().cpu(),
            "base_cache": next_base_cache,
            "steer_cache": next_steer_cache,
            "base_tel": base_tel,
            "steer_tel": steer_tel,
            "ripple_by_layer": ripple_by_layer,
            "base_xyz": base_xyz_list,
            "steer_xyz": steer_xyz_list,
            "base_lxyz": base_lxyz_list,
            "steer_lxyz": steer_lxyz_list,
            "layer_kls": layer_kls,
            "layer_top_steer": layer_top_steer,
            "layer_top_base": layer_top_base,
            "total_kl": total_kl,
            "top_probs": top_probs,
            "base_top_probs": base_top_probs,
        }

    def _sample_next_id(self, logits: torch.Tensor, temperature: float) -> int:
        if temperature <= 0.0:
            return int(logits.argmax(dim=-1).item())
        probs = F.softmax(logits.float() / float(temperature), dim=-1)
        return int(torch.multinomial(probs, num_samples=1).item())

    # ------------------------------------------------------------------
    # Interruptible Pacing Primitives (<15 ms response on pause/stop/pace)
    # ------------------------------------------------------------------
    def _wait_for_token_gate(self) -> bool:
        """Return False if cancelled; otherwise wait until allowed to start next token."""
        with self._pace_cond:
            while True:
                if self._cancel_run:
                    return False
                sm = self.pace["step_mode"]
                if self._paused:
                    self.state = "paused"
                    self._pace_cond.wait(timeout=0.5)
                    continue
                if sm == "stream":
                    self.state = "running"
                    return True
                if sm == "step_token":
                    if self._token_credit > 0:
                        self._token_credit -= 1
                        self.state = "running"
                        return True
                    if self.state != "paused":
                        self.state = "paused"
                        self._broadcast_status()
                    self._pace_cond.wait(timeout=0.5)
                    continue
                if sm == "step_layer":
                    if self._layer_credit > 0 or self._token_credit > 0:
                        self.state = "running"
                        return True
                    if self.state != "paused":
                        self.state = "paused"
                        self._broadcast_status()
                    self._pace_cond.wait(timeout=0.5)
                    continue

    def _wait_for_layer_gate(self) -> bool:
        """Return False if cancelled; enforces step_layer credit and ms_per_layer slow-mo."""
        with self._pace_cond:
            while True:
                if self._cancel_run:
                    return False
                if self._paused:
                    if self.state != "paused":
                        self.state = "paused"
                        self._broadcast_status()
                    self._pace_cond.wait(timeout=0.5)
                    continue
                sm = self.pace["step_mode"]
                if sm == "step_layer":
                    if self._layer_credit > 0:
                        self._layer_credit -= 1
                        return True
                    if self._token_credit > 0:
                        return True
                    if self.state != "paused":
                        self.state = "paused"
                        self._broadcast_status()
                    self._pace_cond.wait(timeout=0.5)
                    continue
                return True

    def _interruptible_sleep_until(
        self,
        base_anchor: float,
        *,
        mode: str = "token",
        offset_s: float = 0.0,
        fixed_delay_s: float = 0.0,
    ) -> bool:
        """Sleep interruptibly while reacting in <15ms to pace/pause/stop updates."""
        with self._pace_cond:
            while True:
                if self._cancel_run:
                    return False
                if self._paused:
                    if self.state != "paused":
                        self.state = "paused"
                        self._broadcast_status()
                    self._pace_cond.wait(timeout=0.5)
                    return not self._cancel_run
                sm = self.pace["step_mode"]
                if sm != "stream":
                    return True
                if mode == "token":
                    tps = self.pace["tok_per_sec"]
                    if tps is None:
                        return True
                    target_time = base_anchor + (1.0 / float(tps)) - offset_s
                else:
                    ms = int(self.pace["ms_per_layer"])
                    delay = fixed_delay_s if fixed_delay_s > 0 else (ms / 1000.0)
                    if delay <= 0.0:
                        return True
                    target_time = base_anchor + delay
                rem = target_time - time.perf_counter()
                if rem <= 0.001:
                    return True
                self._pace_cond.wait(timeout=min(rem, 0.25))

    # ------------------------------------------------------------------
    # Async Generation / Run Execution
    # ------------------------------------------------------------------
    def start_run(
        self,
        prompt: str,
        max_new_tokens: int = 24,
        run_baseline_diff: bool = True,
        temperature: float = 0.0,
    ) -> dict[str, Any]:
        if not prompt or not str(prompt).strip():
            raise ValueError("prompt must be a non-empty string")
        if self.model is None or self.tokenizer is None or self.bundle is None:
            raise RuntimeError("No model is currently loaded; call POST /api/model/load first")

        self.stop_run()
        max_toks = max(1, min(256, int(max_new_tokens)))
        if self.model_meta and self.model_meta["kind"] == "encoder":
            max_toks = 1

        with self._pace_cond:
            self._run_seq += 1
            run_id = f"run_{self._run_seq}_{uuid.uuid4().hex[:6]}"
            self._active_run_id = run_id
            self._cancel_run = False
            self._paused = False
            self._token_credit = 0
            self._layer_credit = 0
            self.state = "running" if self.pace["step_mode"] == "stream" else "paused"
            th = threading.Thread(
                target=self._run_worker,
                args=(run_id, str(prompt), max_toks, bool(run_baseline_diff), float(temperature)),
                name=f"interp-{run_id}",
                daemon=True,
            )
            self._run_thread = th
            th.start()

        self._broadcast_status()
        return {
            "ok": True,
            "run_id": run_id,
            "prompt": str(prompt),
            "max_new_tokens": max_toks,
            "state": self.state,
        }

    def _emit_step_frames(
        self,
        run_id: str,
        token_idx: int,
        step_res: dict[str, Any],
        elapsed_ms: float,
    ) -> bool:
        """Emit layer_frame SSE events 0..L-1 honoring step_layer & ms_per_layer pacing."""
        n_layers = len(step_res["ripple_by_layer"])
        steer_tel: TelemetrySession = step_res["steer_tel"]
        for l_idx in range(n_layers):
            if not self._wait_for_layer_gate():
                return False
            layer_anchor = time.perf_counter()
            frame = {
                "run_id": run_id,
                "token_idx": token_idx,
                "layer": l_idx,
                "n_layers": n_layers,
                "resid_xyz": step_res["steer_xyz"][l_idx],
                "baseline_xyz": step_res["base_xyz"][l_idx],
                "resid_layer_xyz": step_res["steer_lxyz"][l_idx],
                "baseline_layer_xyz": step_res["base_lxyz"][l_idx],
                "node_energies": steer_tel.layer_node_energies(l_idx),
                "ripple_by_layer": step_res["ripple_by_layer"],
                "layer_kl": step_res["layer_kls"][l_idx],
                "top_logits": step_res["layer_top_steer"][l_idx],
                "baseline_top_logits": step_res["layer_top_base"][l_idx],
                "elapsed_ms": round(elapsed_ms, 2),
            }
            self.sse.broadcast("layer_frame", frame)
            if l_idx + 1 < n_layers:
                if not self._interruptible_sleep_until(layer_anchor, mode="layer"):
                    return False
        return True

    def _run_worker(
        self,
        run_id: str,
        prompt: str,
        max_new_tokens: int,
        run_baseline_diff: bool,
        temperature: float,
    ) -> None:
        t_run_start = time.perf_counter()
        try:
            with self._model_lock:
                if self.model is None or self.tokenizer is None or self.model_meta is None or self.bundle is None:
                    return
                dev = next(self.model.parameters()).device
                kind = self.model_meta["kind"]
                use_cache = kind != "encoder"
                enc = self.tokenizer(prompt, return_tensors="pt")
                prompt_ids = enc.input_ids.to(dev)

                base_ids = prompt_ids
                steer_ids = prompt_ids
                base_cache = None
                steer_cache = None
                gen_steer_ids: list[int] = []
                gen_base_ids: list[int] = []
                token_records: list[dict[str, Any]] = []
                last_step_res: dict[str, Any] | None = None
                last_emit_t: float | None = None
                emit_stamps: list[float] = []
                ema_step_s: float = 0.08

                for tok_idx in range(max_new_tokens):
                    if not self._wait_for_token_gate():
                        break

                    # Pace BEFORE forward pass so mid-sleep hook edits apply to THIS very token!
                    if tok_idx > 0 and last_emit_t is not None:
                        if not self._interruptible_sleep_until(
                            last_emit_t, mode="token", offset_s=ema_step_s
                        ):
                            break

                    # Snapshot the latest atomic HookProgram right before executing this token
                    with self._pace_cond:
                        if self._cancel_run:
                            break
                        cur_hooks = copy.deepcopy(self.hook_program)
                        target_tps = self.pace["tok_per_sec"]

                    step_t0 = time.perf_counter()
                    step_res = self._run_paired_step(
                        base_input=base_ids,
                        steer_input=steer_ids,
                        base_cache=base_cache,
                        steer_cache=steer_cache,
                        hook_prog=cur_hooks,
                        run_baseline_diff=run_baseline_diff,
                        use_cache=use_cache,
                    )
                    step_dt = time.perf_counter() - step_t0
                    ema_step_s = 0.6 * step_dt + 0.4 * ema_step_s
                    last_step_res = step_res

                    base_cache = step_res["base_cache"]
                    steer_cache = step_res["steer_cache"]

                    if not self._emit_step_frames(run_id, tok_idx, step_res, step_dt * 1000.0):
                        break

                    # Finish any remaining token pacing delay so inter-token intervals are exact
                    if tok_idx > 0 and last_emit_t is not None:
                        if not self._interruptible_sleep_until(last_emit_t, mode="token", offset_s=0.0):
                            break

                    now_t = time.perf_counter()
                    last_emit_t = now_t
                    emit_stamps.append(now_t)
                    if len(emit_stamps) > 6:
                        emit_stamps.pop(0)
                    if len(emit_stamps) >= 2:
                        actual_tps = (len(emit_stamps) - 1) / max(emit_stamps[-1] - emit_stamps[0], 1e-4)
                    else:
                        actual_tps = 1.0 / max(step_dt, 1e-4)

                    steer_next = self._sample_next_id(step_res["steer_logits"], temperature)
                    base_next = self._sample_next_id(step_res["base_logits"], temperature)
                    gen_steer_ids.append(steer_next)
                    gen_base_ids.append(base_next)

                    steer_tok_str = self.tokenizer.decode([steer_next], skip_special_tokens=False)
                    base_tok_str = self.tokenizer.decode([base_next], skip_special_tokens=False)
                    gen_text = self.tokenizer.decode(gen_steer_ids, skip_special_tokens=True)
                    base_text = self.tokenizer.decode(gen_base_ids, skip_special_tokens=True)

                    with self._pace_cond:
                        target_tps = self.pace["tok_per_sec"]

                    tok_ev = {
                        "run_id": run_id,
                        "token_idx": tok_idx,
                        "token_str": steer_tok_str,
                        "baseline_token_str": base_tok_str,
                        "diverged": bool(steer_next != base_next),
                        "top_probs": step_res["top_probs"],
                        "baseline_top_probs": step_res["base_top_probs"],
                        "total_kl": step_res["total_kl"],
                        "actual_tok_per_sec": round(actual_tps, 2),
                        "target_tok_per_sec": target_tps,
                        "generated_text": gen_text,
                        "baseline_text": base_text,
                    }
                    token_records.append(tok_ev)
                    self.sse.broadcast("token_emitted", tok_ev)

                    # Store live run snapshot for instant capture/recompute
                    self._last_run = {
                        "run_id": run_id,
                        "prompt": prompt,
                        "model_id": self.model_meta["model_id"],
                        "device": self.model_meta["device"],
                        "hook_program": copy.deepcopy(cur_hooks),
                        "tokens": list(token_records),
                        "last_step": step_res,
                        "generated_text": gen_text,
                        "baseline_text": base_text,
                        "elapsed_s": time.perf_counter() - t_run_start,
                    }

                    if use_cache:
                        base_ids = torch.tensor([[base_next]], dtype=torch.long, device=dev)
                        steer_ids = torch.tensor([[steer_next]], dtype=torch.long, device=dev)
                    else:
                        break

                if last_step_res is not None and token_records:
                    rip = last_step_res["ripple_by_layer"]
                    max_rip_layer = int(max(range(len(rip)), key=lambda i: rip[i])) if rip else 0
                    mean_kl = sum(t["total_kl"] for t in token_records) / len(token_records)
                    self.sse.broadcast(
                        "run_done",
                        {
                            "run_id": run_id,
                            "tokens_generated": len(token_records),
                            "mean_kl": round(mean_kl, 6),
                            "max_ripple_layer": max_rip_layer,
                            "elapsed_s": round(time.perf_counter() - t_run_start, 3),
                        },
                    )
        except Exception as exc:
            self.sse.broadcast("status", {**self.status_payload(), "error": str(exc)})
        finally:
            with self._pace_cond:
                if self._active_run_id == run_id:
                    self._active_run_id = None
                    self.state = "idle"
                    self._paused = False
            self._broadcast_status()

    def _recompute_current_prompt(self) -> None:
        """Single-pass immediate baseline-vs-steered diff re-eval when hooks change while idle."""
        with self._model_lock:
            if self.model is None or self.tokenizer is None or self.model_meta is None or self._last_run is None:
                return
            prompt = self._last_run["prompt"]
            dev = next(self.model.parameters()).device
            prompt_ids = self.tokenizer(prompt, return_tensors="pt").input_ids.to(dev)
            cur_hooks = copy.deepcopy(self.hook_program)
            t0 = time.perf_counter()
            step_res = self._run_paired_step(
                base_input=prompt_ids,
                steer_input=prompt_ids,
                base_cache=None,
                steer_cache=None,
                hook_prog=cur_hooks,
                run_baseline_diff=True,
                use_cache=False,
            )
            dt_ms = (time.perf_counter() - t0) * 1000.0
            n_layers = len(step_res["ripple_by_layer"])
            steer_tel: TelemetrySession = step_res["steer_tel"]
            run_id = f"recompute_{self.hook_version}"
            for l_idx in range(n_layers):
                self.sse.broadcast(
                    "layer_frame",
                    {
                        "run_id": run_id,
                        "token_idx": 0,
                        "layer": l_idx,
                        "n_layers": n_layers,
                        "resid_xyz": step_res["steer_xyz"][l_idx],
                        "baseline_xyz": step_res["base_xyz"][l_idx],
                        "resid_layer_xyz": step_res["steer_lxyz"][l_idx],
                        "baseline_layer_xyz": step_res["base_lxyz"][l_idx],
                        "node_energies": steer_tel.layer_node_energies(l_idx),
                        "ripple_by_layer": step_res["ripple_by_layer"],
                        "layer_kl": step_res["layer_kls"][l_idx],
                        "top_logits": step_res["layer_top_steer"][l_idx],
                        "baseline_top_logits": step_res["layer_top_base"][l_idx],
                        "elapsed_ms": round(dt_ms, 2),
                    },
                )
            steer_next = self._sample_next_id(step_res["steer_logits"], 0.0)
            base_next = self._sample_next_id(step_res["base_logits"], 0.0)
            s_tok = self.tokenizer.decode([steer_next], skip_special_tokens=False)
            b_tok = self.tokenizer.decode([base_next], skip_special_tokens=False)
            tok_ev = {
                "run_id": run_id,
                "token_idx": 0,
                "token_str": s_tok,
                "baseline_token_str": b_tok,
                "diverged": bool(steer_next != base_next),
                "top_probs": step_res["top_probs"],
                "baseline_top_probs": step_res["base_top_probs"],
                "total_kl": step_res["total_kl"],
                "actual_tok_per_sec": round(1000.0 / max(dt_ms, 1.0), 2),
                "target_tok_per_sec": self.pace["tok_per_sec"],
                "generated_text": s_tok,
                "baseline_text": b_tok,
            }
            self.sse.broadcast("token_emitted", tok_ev)
            self._last_run["last_step"] = step_res
            self._last_run["hook_program"] = cur_hooks

    # ------------------------------------------------------------------
    # Capture-to-Insight Exporter (`interp_capture_v2`) + Deep Probes
    # ------------------------------------------------------------------
    def _compute_fast_deep_probes(self, step_res: dict[str, Any]) -> dict[str, Any]:
        """Fast real perturbation resonance & local Lyapunov gain probe at peak-ripple layers."""
        if self.model is None or self.model_meta is None:
            return {}
        base_tel: TelemetrySession = step_res["base_tel"]
        steer_tel: TelemetrySession = step_res["steer_tel"]
        rip = step_res["ripple_by_layer"]
        n_layers = len(rip)
        if n_layers == 0:
            return {}

        peak_layer = int(max(range(n_layers), key=lambda i: rip[i]))
        probe_layers = sorted({peak_layer, max(0, peak_layer - 1), min(n_layers - 1, peak_layer + 1)})
        layer_metrics: list[dict[str, Any]] = []
        layers = get_model_layers(self.model, self.model_meta["kind"])
        dev = next(self.model.parameters()).device
        dt = next(self.model.parameters()).dtype

        for l_idx in probe_layers:
            hb = base_tel.resid_last[l_idx]
            hs = steer_tel.resid_last[l_idx]
            if hb is None or hs is None:
                continue
            diff = hs - hb
            l2 = float(diff.norm().item())
            bn = float(hb.norm().clamp_min(EPS).item())
            sn = float(hs.norm().clamp_min(EPS).item())
            cos_sim = float(torch.dot(hb, hs).item() / max(bn * sn, EPS))

            # Fast single-layer MLP finite-difference directional JVP gain along steering delta
            mlp_jvp_gain = None
            if l2 > 1e-6 and self.model_meta["kind"] != "encoder":
                l_mod = layers[l_idx]
                v_hat = (diff / l2).to(device=dev, dtype=dt).view(1, 1, -1)
                h0 = hb.to(device=dev, dtype=dt).view(1, 1, -1)
                eps_fd = 1e-2
                with torch.no_grad():
                    y_p = l_mod.mlp(l_mod.post_attention_layernorm(h0 + eps_fd * v_hat))
                    y_m = l_mod.mlp(l_mod.post_attention_layernorm(h0 - eps_fd * v_hat))
                    jvp_v = (y_p - y_m).float() / (2.0 * eps_fd)
                    mlp_jvp_gain = round(float(jvp_v.norm().item()), 5)

            layer_metrics.append({
                "layer": l_idx,
                "ripple_l2": round(l2, 5),
                "rel_ripple": round(l2 / bn, 5),
                "cos_sim": round(cos_sim, 6),
                "norm_ratio": round(sn / bn, 5),
                "mlp_directional_jvp_gain": mlp_jvp_gain,
            })

        return {
            "method": "fast_resonance_fd_jvp_v1",
            "peak_ripple_layer": peak_layer,
            "peak_ripple_l2": rip[peak_layer],
            "layers": layer_metrics,
        }

    def build_capture_payload(self, label: str = "", run_deep_probes: bool = True, group_ids: list[str] | None = None, group_names: list[str] | None = None) -> dict[str, Any]:
        run_rec = self._last_run
        if run_rec is None or self.bundle is None:
            raise RuntimeError("No completed run to capture; execute POST /api/run first")
        step_res = run_rec["last_step"]
        base_tel: TelemetrySession = step_res["base_tel"]
        steer_tel: TelemetrySession = step_res["steer_tel"]
        n_layers = int(self.bundle.geometry["n_layers"])
        tokens = run_rec["tokens"]
        mean_kl = sum(t["total_kl"] for t in tokens) / max(len(tokens), 1)
        rip = step_res["ripple_by_layer"]
        max_rip_layer = int(max(range(len(rip)), key=lambda i: rip[i])) if rip else 0

        # Head summary: top-12 heads with largest |steered - baseline| energy shift
        head_rows: list[dict[str, Any]] = []
        for l_idx in range(n_layers):
            be = base_tel.head_energies[l_idx]
            se = steer_tel.head_energies[l_idx]
            for h_i in range(min(len(be), len(se))):
                head_rows.append({
                    "id": f"L{l_idx}:head:{h_i}",
                    "layer": l_idx,
                    "module": "attn_head",
                    "baseline": round(float(be[h_i]), 4),
                    "steered": round(float(se[h_i]), 4),
                })
        head_rows.sort(key=lambda r: -abs(r["steered"] - r["baseline"]))

        # SwiGLU summary: top-12 tracked MLP neurons with largest shift
        mlp_rows: list[dict[str, Any]] = []
        nodes = self.bundle.geometry["nodes"]
        for l_idx in range(n_layers):
            bm = dict(base_tel.mlp_energies[l_idx])
            sm = dict(steer_tel.mlp_energies[l_idx])
            for g_idx, b_val in bm.items():
                s_val = sm.get(g_idx, b_val)
                mlp_rows.append({
                    "id": nodes[g_idx]["id"],
                    "layer": l_idx,
                    "module": "mlp_neuron",
                    "baseline": round(float(b_val), 4),
                    "steered": round(float(s_val), 4),
                })
        mlp_rows.sort(key=lambda r: -abs(r["steered"] - r["baseline"]))

        # Scratchpad residual channels summary
        resid_rows: list[dict[str, Any]] = []
        for nd in nodes:
            if nd["module"] != "resid_channel":
                continue
            l_idx = int(nd["layer"])
            c_idx = int(nd["index"])
            hb = base_tel.resid_last[l_idx]
            hs = steer_tel.resid_last[l_idx]
            if hb is not None and hs is not None and c_idx < hb.shape[0]:
                resid_rows.append({
                    "id": nd["id"],
                    "layer": l_idx,
                    "module": "resid_channel",
                    "baseline": round(float(hb[c_idx].item()), 4),
                    "steered": round(float(hs[c_idx].item()), 4),
                })
        resid_rows.sort(key=lambda r: -abs(r["steered"] - r["baseline"]))

        logit_lens = [
            {
                "layer": l_idx,
                "baseline": step_res["layer_top_base"][l_idx],
                "steered": step_res["layer_top_steer"][l_idx],
            }
            for l_idx in range(n_layers)
        ]

        cap_id = f"cap_{datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%d_%H%M%S')}_{uuid.uuid4().hex[:6]}"
        hook_prog = run_rec["hook_program"]
        clean_label = (label or "").strip() or f"{run_rec['model_id']} ({count_enabled_ops(hook_prog)} hooks)"
        deep_probes = self._compute_fast_deep_probes(step_res) if run_deep_probes else None

        return {
            "schema": "interp_capture_v2",
            "id": cap_id,
            "capture_id": cap_id,
            "label": clean_label,
            "source": "live",
            "ts_utc": _utc_now_iso(),
            "model_id": run_rec["model_id"],
            "device": run_rec["device"],
            "n_layers": n_layers,
            "prompt": run_rec["prompt"],
            "hook_program": hook_prog,
            "tokens": tokens,
            "tokens_generated": len(tokens),
            "generated_text": run_rec["generated_text"],
            "baseline_text": run_rec["baseline_text"],
            "mean_kl": round(mean_kl, 6),
            "max_ripple_layer": max_rip_layer,
            "trajectories": {
                "steered_xyz": step_res["steer_xyz"],
                "baseline_xyz": step_res["base_xyz"],
                "steered_layer_xyz": step_res["steer_lxyz"],
                "baseline_layer_xyz": step_res["base_lxyz"],
            },
            "ripple_by_layer": rip,
            "kl_by_layer": step_res["layer_kls"],
            "logit_lens": logit_lens,
            "head_summary": head_rows[:12],
            "swiglu_summary": mlp_rows[:12],
            "scratchpad_summary": resid_rows[:12],
            "deep_probes": deep_probes,
            "group_ids": list(group_ids) if group_ids else [],
            "group_names": list(group_names) if group_names else [],
            "weights_disk_unmodified": True,
        }

    def save_capture(self, label: str = "", run_deep_probes: bool = True, group_ids: list[str] | None = None, group_names: list[str] | None = None) -> dict[str, Any]:
        with self._model_lock:
            payload = self.build_capture_payload(label=label, run_deep_probes=run_deep_probes, group_ids=group_ids, group_names=group_names)
        out_path = self.captures_dir / f"{payload['id']}.json"
        _atomic_write_json(out_path, payload)
        return {
            "ok": True,
            "id": payload["id"],
            "capture_id": payload["id"],
            "label": payload["label"],
            "path": str(out_path),
            "mean_kl": payload["mean_kl"],
            "tokens_generated": payload["tokens_generated"],
            "max_ripple_layer": payload["max_ripple_layer"],
        }

    def list_captures(self) -> dict[str, Any]:
        items: list[dict[str, Any]] = []
        if self.captures_dir.exists():
            paths = sorted(self.captures_dir.glob("*.json"), key=lambda p: p.stat().st_mtime, reverse=True)
            for p in paths:
                try:
                    c = json.loads(p.read_text(encoding="utf-8"))
                    ops = (c.get("hook_program") or {}).get("ops") or []
                    items.append({
                        "id": c.get("id", p.stem),
                        "label": c.get("label", p.stem),
                        "ts_utc": c.get("ts_utc", ""),
                        "model_id": c.get("model_id", ""),
                        "prompt": c.get("prompt", ""),
                        "hook_count": sum(1 for o in ops if o.get("enabled", True)),
                        "mean_kl": c.get("mean_kl", 0.0),
                        "tokens_generated": c.get("tokens_generated", 0),
                        "group_ids": c.get("group_ids", []),
                        "group_names": c.get("group_names", []),
                    })
                except Exception:
                    continue
        return {"ok": True, "captures": items}

    def get_capture(self, cap_id: str) -> dict[str, Any]:
        if not SAFE_ID_RE.match(cap_id):
            raise ValueError(f"Invalid capture id {cap_id!r}")
        p = (self.captures_dir / f"{cap_id}.json").resolve()
        if p.parent != self.captures_dir.resolve() or not p.exists():
            raise FileNotFoundError(f"Capture {cap_id!r} not found")
        data = json.loads(p.read_text(encoding="utf-8"))
        return {"ok": True, **data}

    def replay_capture(self, cap_id: str) -> dict[str, Any]:
        data = self.get_capture(cap_id)
        hp = data.get("hook_program") or empty_hook_program()
        self.set_hooks(hp, recompute_current=False)
        return {
            "ok": True,
            "id": cap_id,
            "model_id": data.get("model_id"),
            "prompt": data.get("prompt"),
            "hook_program": self.hook_program,
        }


# ----------------------------------------------------------------------
# Pure Stdlib ThreadingHTTPServer + SSE + Static App Serving
# ----------------------------------------------------------------------
class InterpHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(
        self,
        server_address: tuple[str, int],
        handler_cls: type[BaseHTTPRequestHandler],
        engine: InterpEngine,
        app_dir: Path,
    ) -> None:
        self.engine = engine
        self.app_dir = app_dir.resolve()
        super().__init__(server_address, handler_cls)


class InterpRequestHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        if os.environ.get("INTERP_SERVER_VERBOSE") == "1":
            super().log_message(format, *args)

    def _send_json(self, payload: dict[str, Any], status: int = 200) -> None:
        raw = json.dumps(payload, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, PATCH, DELETE, OPTIONS")
        self.end_headers()
        self.wfile.write(raw)

    def _read_json_body(self) -> dict[str, Any]:
        length = int(self.headers.get("Content-Length", "0") or "0")
        if length <= 0:
            return {}
        if length > 16 * 1024 * 1024:
            raise ValueError("Request body exceeds 16 MiB cap")
        raw = self.rfile.read(length)
        if not raw.strip():
            return {}
        parsed = json.loads(raw.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise ValueError("JSON body must be an object")
        return parsed

    def do_OPTIONS(self) -> None:
        self.send_response(HTTPStatus.NO_CONTENT)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, PATCH, DELETE, OPTIONS")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def _serve_sse(self) -> None:
        engine: InterpEngine = self.server.engine  # type: ignore[attr-defined]
        q = engine.sse.subscribe()
        try:
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache, no-store")
            self.send_header("Connection", "keep-alive")
            self.send_header("X-Accel-Buffering", "no")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()

            init_data = json.dumps(engine.status_payload(), separators=(",", ":"), ensure_ascii=True)
            self.wfile.write(f"event: status\ndata: {init_data}\n\n".encode("utf-8"))
            self.wfile.flush()

            last_ka = time.monotonic()
            while not engine.sse.closed:
                try:
                    item = q.get(timeout=0.5)
                    if item is None:
                        break
                    ev_name, ev_json = item
                    chunk = f"event: {ev_name}\ndata: {ev_json}\n\n".encode("utf-8")
                    self.wfile.write(chunk)
                    self.wfile.flush()
                    last_ka = time.monotonic()
                except queue.Empty:
                    if time.monotonic() - last_ka >= 15.0:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                        last_ka = time.monotonic()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass
        finally:
            engine.sse.unsubscribe(q)

    def _serve_static(self, req_path: str) -> None:
        app_dir: Path = self.server.app_dir  # type: ignore[attr-defined]
        clean = urllib.parse.unquote(req_path).lstrip("/")
        if not clean:
            clean = "index.html"
        # Cleanly map /data/panel_bundle.json to app/data or app/insight/data or v1 read-only bundle
        if clean == "data/panel_bundle.json":
            candidates = [
                app_dir / "data" / "panel_bundle.json",
                app_dir / "insight" / "data" / "panel_bundle.json",
                V1_BUNDLE_FALLBACK,
            ]
            for cand in candidates:
                if cand.is_file():
                    self._send_file(cand)
                    return
            self._send_json({"ok": False, "error": "panel_bundle.json not found"}, status=404)
            return

        if clean.startswith("assets/"):
            target = (app_dir / clean).resolve()
            if not target.is_file():
                target = (app_dir / clean[len("assets/"):]).resolve()
        else:
            target = (app_dir / clean).resolve()

        try:
            target.relative_to(app_dir)
        except ValueError:
            self._send_json({"ok": False, "error": "Forbidden path"}, status=403)
            return

        if target.is_dir():
            target = (target / "index.html").resolve()
        if not target.is_file():
            self._send_json({"ok": False, "error": f"Not found: /{clean}"}, status=404)
            return
        self._send_file(target)

    def _send_file(self, path: Path) -> None:
        ctype, _ = mimetypes.guess_type(str(path))
        if path.suffix == ".js" or path.suffix == ".mjs":
            ctype = "application/javascript; charset=utf-8"
        elif path.suffix == ".css":
            ctype = "text/css; charset=utf-8"
        elif path.suffix == ".html":
            ctype = "text/html; charset=utf-8"
        elif path.suffix == ".json":
            ctype = "application/json; charset=utf-8"
        elif ctype is None:
            ctype = "application/octet-stream"
        data = path.read_bytes()
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-cache")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)
        engine: InterpEngine = self.server.engine  # type: ignore[attr-defined]

        try:
            if path == "/api/events":
                self._serve_sse()
                return
            if path == "/api/health":
                self._send_json(engine.health_payload())
                return
            if path == "/api/models":
                self._send_json({
                    "ok": True,
                    "models": list_models_payload(),
                    "loaded_model": engine.model_meta["model_id"] if engine.model_meta else None,
                })
                return
            if path == "/api/geometry":
                req_mid = (qs.get("model_id") or [None])[0]
                self._send_json(engine.get_geometry(req_mid))
                return
            if path == "/api/captures":
                self._send_json(engine.list_captures())
                return
            if path == "/api/groups":
                req_mid = (qs.get("model_id") or [None])[0]
                groups = engine.groups_store.list_groups(model_id=req_mid)
                self._send_json({"ok": True, "groups": groups})
                return
            if path == "/api/groups/export":
                req_mid = (qs.get("model_id") or [None])[0]
                req_fmt = (qs.get("format") or ["json"])[0]
                if req_fmt == "md":
                    md_text = engine.groups_store.export_atlas(model_id=req_mid, fmt="md")
                    raw = md_text.encode("utf-8") if isinstance(md_text, str) else json.dumps(md_text).encode("utf-8")
                    self.send_response(HTTPStatus.OK)
                    self.send_header("Content-Type", "text/markdown; charset=utf-8")
                    self.send_header("Content-Length", str(len(raw)))
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("Access-Control-Allow-Origin", "*")
                    self.send_header("Content-Disposition", 'attachment; filename="weight_cloud_atlas.md"')
                    self.end_headers()
                    self.wfile.write(raw)
                    return
                bundle = engine.groups_store.export_atlas(model_id=req_mid, fmt="json")
                self._send_json({"ok": True, **bundle} if isinstance(bundle, dict) else {"ok": True, "data": bundle})
                return
            if path.startswith("/api/groups/"):
                gid = urllib.parse.unquote(path[len("/api/groups/"):]).strip("/")
                if not gid:
                    self._send_json({"ok": False, "error": "Missing group id"}, status=400)
                    return
                group = engine.groups_store.get_group(gid)
                self._send_json({"ok": True, "group": group})
                return
            if path.startswith("/api/captures/"):
                cap_id = urllib.parse.unquote(path[len("/api/captures/"):]).strip("/")
                self._send_json(engine.get_capture(cap_id))
                return
            if path.startswith("/api/"):
                self._send_json({"ok": False, "error": f"Unknown GET endpoint: {path}"}, status=404)
                return
            self._serve_static(path)
        except FileNotFoundError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=404)
        except ValueError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=400)
        except RuntimeError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=409)
        except Exception as exc:
            self._send_json({"ok": False, "error": f"{type(exc).__name__}: {exc}"}, status=500)

    def do_POST(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        engine: InterpEngine = self.server.engine  # type: ignore[attr-defined]

        try:
            body = self._read_json_body()
            if path == "/api/model/load":
                mid = str(body.get("model_id", "")).strip()
                if not mid:
                    raise ValueError("model_id is required")
                dev = str(body.get("device") or "auto")
                delta_mode = body.get("delta_mode")
                self._send_json(engine.load_model(mid, device=dev, delta_mode=delta_mode))
                return
            if path == "/api/model/unload":
                self._send_json(engine.unload_model())
                return
            if path == "/api/hooks":
                raw_hp = body.get("hook_program", body)
                recompute = bool(body.get("recompute_current", False))
                self._send_json(engine.set_hooks(raw_hp, recompute_current=recompute))
                return
            if path == "/api/patch/snapshot":
                node_ids = body.get("node_ids") or []
                label = str(body.get("label") or "A")
                self._send_json(engine.snapshot_patch(list(node_ids), label=label))
                return
            if path == "/api/pace":
                self._send_json(engine.set_pace(body))
                return
            if path == "/api/run":
                prompt = str(body.get("prompt", ""))
                max_new = int(body.get("max_new_tokens", 24))
                run_diff = bool(body.get("run_baseline_diff", True))
                temp = float(body.get("temperature", 0.0))
                self._send_json(engine.start_run(prompt, max_new, run_diff, temp))
                return
            if path == "/api/control":
                action = str(body.get("action", ""))
                self._send_json(engine.control(action))
                return
            if path == "/api/capture/save":
                label = str(body.get("label") or "")
                deep = bool(body.get("run_deep_probes", True))
                group_ids = body.get("group_ids")
                group_names = body.get("group_names")
                gids = [str(g) for g in group_ids] if isinstance(group_ids, list) else None
                gnames = [str(g) for g in group_names] if isinstance(group_names, list) else None
                self._send_json(engine.save_capture(label=label, run_deep_probes=deep, group_ids=gids, group_names=gnames))
                return
            if path == "/api/groups":
                mid = str(body.get("model_id", "")).strip()
                if not mid:
                    raise ValueError("model_id is required")
                name = str(body.get("name", "")).strip()
                if not name:
                    raise ValueError("name is required")
                node_ids = body.get("node_ids") or []
                if not isinstance(node_ids, list) or not node_ids:
                    raise ValueError("node_ids must be a non-empty list")
                desc = str(body.get("description") or "")
                color = str(body.get("color") or "#f59e0b")
                pinned = bool(body.get("pinned_overlay", True))
                geom = body.get("geometry") if isinstance(body.get("geometry"), dict) else None
                group = engine.groups_store.create_group(
                    model_id=mid,
                    name=name,
                    node_ids=[str(n) for n in node_ids],
                    description=desc,
                    color=color,
                    pinned_overlay=pinned,
                    geometry=geom,
                )
                self._send_json({"ok": True, "group": group})
                return
            if path.startswith("/api/groups/") and path.endswith("/notes"):
                gid = urllib.parse.unquote(path[len("/api/groups/"):-len("/notes")]).strip("/")
                text = str(body.get("text", ""))
                if not text:
                    raise ValueError("text is required")
                tags = body.get("tags")
                context = body.get("context")
                note, group = engine.groups_store.add_note(
                    gid,
                    text,
                    tags=[str(t) for t in tags] if isinstance(tags, list) else None,
                    context=context if isinstance(context, dict) else None,
                )
                self._send_json({"ok": True, "note": note, "group": group})
                return
            if path.startswith("/api/captures/") and path.endswith("/replay"):
                mid_part = path[len("/api/captures/"):-len("/replay")].strip("/")
                cap_id = urllib.parse.unquote(mid_part)
                self._send_json(engine.replay_capture(cap_id))
                return
            self._send_json({"ok": False, "error": f"Unknown POST endpoint: {path}"}, status=404)
        except FileNotFoundError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=404)
        except ValueError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=400)
        except RuntimeError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=409)
        except Exception as exc:
            self._send_json({"ok": False, "error": f"{type(exc).__name__}: {exc}"}, status=500)

    def do_PATCH(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        engine: InterpEngine = self.server.engine  # type: ignore[attr-defined]

        try:
            body = self._read_json_body()
            if path.startswith("/api/groups/") and "/notes/" in path:
                # PATCH /api/groups/<id>/notes/<note_id>
                rest = path[len("/api/groups/"):]
                parts = rest.split("/notes/", 1)
                gid = urllib.parse.unquote(parts[0]).strip("/")
                nid = urllib.parse.unquote(parts[1]).strip("/") if len(parts) > 1 else ""
                if not gid or not nid:
                    raise ValueError("Missing group id or note id")
                text = body.get("text")
                tags = body.get("tags")
                note = engine.groups_store.update_note(
                    gid,
                    nid,
                    text=str(text) if text is not None else None,
                    tags=[str(t) for t in tags] if isinstance(tags, list) else None,
                )
                self._send_json({"ok": True, "note": note})
                return
            if path.startswith("/api/groups/"):
                # PATCH /api/groups/<id>
                gid = urllib.parse.unquote(path[len("/api/groups/"):]).strip("/")
                if not gid:
                    raise ValueError("Missing group id")
                geom = body.get("geometry") if isinstance(body.get("geometry"), dict) else None
                group = engine.groups_store.update_group(gid, body, geometry=geom)
                self._send_json({"ok": True, "group": group})
                return
            self._send_json({"ok": False, "error": f"Unknown PATCH endpoint: {path}"}, status=404)
        except FileNotFoundError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=404)
        except ValueError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=400)
        except RuntimeError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=409)
        except Exception as exc:
            self._send_json({"ok": False, "error": f"{type(exc).__name__}: {exc}"}, status=500)

    def do_DELETE(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        engine: InterpEngine = self.server.engine  # type: ignore[attr-defined]

        try:
            if path.startswith("/api/groups/") and "/notes/" in path:
                # DELETE /api/groups/<id>/notes/<note_id>
                rest = path[len("/api/groups/"):]
                parts = rest.split("/notes/", 1)
                gid = urllib.parse.unquote(parts[0]).strip("/")
                nid = urllib.parse.unquote(parts[1]).strip("/") if len(parts) > 1 else ""
                if not gid or not nid:
                    raise ValueError("Missing group id or note id")
                deleted = engine.groups_store.delete_note(gid, nid)
                self._send_json({"ok": True, "deleted_note": deleted})
                return
            if path.startswith("/api/groups/"):
                # DELETE /api/groups/<id>
                gid = urllib.parse.unquote(path[len("/api/groups/"):]).strip("/")
                if not gid:
                    raise ValueError("Missing group id")
                deleted = engine.groups_store.delete_group(gid)
                self._send_json({"ok": True, "deleted": deleted})
                return
            self._send_json({"ok": False, "error": f"Unknown DELETE endpoint: {path}"}, status=404)
        except FileNotFoundError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=404)
        except ValueError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=400)
        except RuntimeError as exc:
            self._send_json({"ok": False, "error": str(exc)}, status=409)
        except Exception as exc:
            self._send_json({"ok": False, "error": f"{type(exc).__name__}: {exc}"}, status=500)


def create_server(
    host: str = "127.0.0.1",
    port: int = 8766,
    app_dir: Path | None = None,
    captures_dir: Path | None = None,
    groups_dir: Path | None = None,
) -> InterpHTTPServer:
    engine = InterpEngine(
        captures_dir=captures_dir or CAPTURES_DIR,
        groups_dir=groups_dir or GROUPS_DIR,
    )
    return InterpHTTPServer((host, port), InterpRequestHandler, engine, app_dir or (SUITE_ROOT / "app"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="LPI-303 Interp-Suite v2 Live PyTorch Server")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8766)
    parser.add_argument("--preload", default="", help="Optional model_id to preload on startup")
    parser.add_argument("--device", default="auto", choices=["auto", "cuda", "cpu"])
    parser.add_argument("--app-dir", default=str(SUITE_ROOT / "app"))
    parser.add_argument("--captures-dir", default=str(CAPTURES_DIR))
    parser.add_argument("--groups-dir", default=str(GROUPS_DIR))
    args = parser.parse_args(argv)

    server = create_server(
        host=args.host,
        port=args.port,
        app_dir=Path(args.app_dir),
        captures_dir=Path(args.captures_dir),
        groups_dir=Path(args.groups_dir),
    )

    if args.preload:
        print(f"[interp-server] preloading {args.preload} (device={args.device})...", flush=True)
        res = server.engine.load_model(args.preload, device=args.device)
        print(
            f"[interp-server] loaded {res['model_id']} on {res['device']} ({res['dtype']}) "
            f"nodes={res['node_count']} var3={res['var3']} in {res['load_s']}s",
            flush=True,
        )

    def _handle_sig(_signum: int, _frame: Any) -> None:
        threading.Thread(target=server.shutdown, daemon=True).start()

    signal.signal(signal.SIGINT, _handle_sig)
    signal.signal(signal.SIGTERM, _handle_sig)

    host_bound, port_bound = server.server_address[:2]
    print(f"[interp-server] listening on http://{host_bound}:{port_bound}", flush=True)
    try:
        server.serve_forever(poll_interval=0.25)
    finally:
        server.engine.sse.close()
        server.engine.unload_model()
        server.server_close()
        print("[interp-server] cleanly stopped and released resources", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
