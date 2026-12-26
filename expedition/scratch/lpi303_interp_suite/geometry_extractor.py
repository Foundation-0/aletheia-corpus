#!/usr/bin/env python3
"""LPI-303A Deterministic Weight-Space Geometry Extractor (read-only, offline).

Extracts `weight_geometry_v1` for all 6 local models:
  - smollm2-360m
  - qwen2.5-0.5b
  - qwen3-0.6b-diffusion (alias: qwen3-0.6b-bd3lm)
  - me5-small
  - qwen2.5-1.5b-base (alias: qwen2.5-1.5b)
  - qwen2.5-1.5b-instruct (with optional top-32 Base->Instruct delta_mode SVD)

Zero disk weight mutation (`WEIGHTS_DISK_UNMODIFIED=TRUE`), zero external network calls,
zero bare assert statements (R4 3-mode safe).
"""
from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")

import torch
from safetensors import safe_open
from transformers import (
    AutoModel,
    AutoModelForCausalLM,
    AutoTokenizer,
    Qwen3Config,
    Qwen3ForCausalLM,
)

EPS = 1e-12
SUITE_ROOT = Path(__file__).resolve().parent
CACHE_DIR = SUITE_ROOT / "cache"
HUB_DIR = Path.home() / ".cache" / "huggingface" / "hub"

# Exact pinned 40-char local snapshots (reused from LPI-301, never mutated)
MODEL_SPECS: dict[str, dict[str, Any]] = {
    "smollm2-360m": {
        "repo": "HuggingFaceTB--SmolLM2-360M",
        "revision": "f8027fd0eaeea54caa13c31d31b9fdc459c38b49",
        "kind": "causal",
        "label": "SmolLM2-360M",
        "est_vram_mib": 900,
        "supports_delta_mode": False,
    },
    "qwen2.5-0.5b": {
        "repo": "Qwen--Qwen2.5-0.5B",
        "revision": "060db6499f32faf8b98477b0a26969ef7d8b9987",
        "kind": "causal",
        "label": "Qwen2.5-0.5B",
        "est_vram_mib": 1200,
        "supports_delta_mode": False,
    },
    "qwen3-0.6b-diffusion": {
        "repo": "dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1",
        "revision": "60f77bba67ba94231c16f5fb29bc66c500b038f1",
        "kind": "diffusion",
        "label": "Qwen3-0.6B-diffusion",
        "est_vram_mib": 1750,
        "supports_delta_mode": False,
    },
    "me5-small": {
        "repo": "intfloat--multilingual-e5-small",
        "revision": "614241f622f53c4eeff9890bdc4f31cfecc418b3",
        "kind": "encoder",
        "label": "me5-small",
        "est_vram_mib": 600,
        "supports_delta_mode": False,
    },
    "qwen2.5-1.5b-base": {
        "repo": "Qwen--Qwen2.5-1.5B",
        "revision": "8faed761d45a263340a0528343f099c05c9a4323",
        "kind": "causal",
        "label": "Qwen2.5-1.5B Base",
        "est_vram_mib": 3400,
        "supports_delta_mode": False,
    },
    "qwen2.5-1.5b-instruct": {
        "repo": "Qwen--Qwen2.5-1.5B-Instruct",
        "revision": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
        "kind": "causal",
        "label": "Qwen2.5-1.5B Instruct",
        "est_vram_mib": 3400,
        "supports_delta_mode": True,
    },
}

MODEL_ALIASES: dict[str, str] = {
    "qwen3-0.6b-bd3lm": "qwen3-0.6b-diffusion",
    "qwen2.5-1.5b": "qwen2.5-1.5b-base",
}

DEFAULT_MLP_PER_LAYER = 64
DEFAULT_RESID_CHANNELS = 48
DEFAULT_DELTA_MODES = 32


def canonical_model_id(model_id: str) -> str:
    key = MODEL_ALIASES.get(model_id.strip(), model_id.strip())
    if key not in MODEL_SPECS:
        valid = ", ".join(MODEL_SPECS.keys())
        raise ValueError(f"Unknown model_id {model_id!r}; expected one of: {valid}")
    return key


def snapshot_path(model_id: str) -> Path:
    cid = canonical_model_id(model_id)
    spec = MODEL_SPECS[cid]
    p = HUB_DIR / f"models--{spec['repo']}" / "snapshots" / spec["revision"]
    if not p.exists():
        raise FileNotFoundError(f"Pinned local snapshot missing for {cid}: {p}")
    return p


def checkpoint_disk_fingerprint(model_id: str, *, full_sha256: bool = False) -> dict[str, Any]:
    """Read-only integrity fingerprint of checkpoint safetensors on disk."""
    p = snapshot_path(model_id) / "model.safetensors"
    st = p.stat()
    h_hdr = hashlib.sha256()
    with p.open("rb") as f:
        hdr_len_bytes = f.read(8)
        h_hdr.update(hdr_len_bytes)
        hdr_len = int.from_bytes(hdr_len_bytes, "little")
        hdr_bytes = f.read(min(hdr_len, 4 * 1024 * 1024))
        h_hdr.update(hdr_bytes)
        # Also hash first 64 KiB + last 64 KiB of payload
        h_hdr.update(f.read(65536))
        if st.st_size > 65536:
            f.seek(max(0, st.st_size - 65536))
            h_hdr.update(f.read(65536))
    info: dict[str, Any] = {
        "model_id": canonical_model_id(model_id),
        "path": str(p),
        "size_bytes": int(st.st_size),
        "mtime_ns": int(st.st_mtime_ns),
        "header_sha256": h_hdr.hexdigest(),
    }
    if full_sha256:
        h_full = hashlib.sha256()
        with p.open("rb") as f:
            while True:
                chunk = f.read(4 * 1024 * 1024)
                if not chunk:
                    break
                h_full.update(chunk)
        info["full_sha256"] = h_full.hexdigest()
    return info


def probe_cuda_runtime() -> dict[str, Any]:
    """Safely probe CUDA availability without crashing if GPU requires reset."""
    info: dict[str, Any] = {
        "cuda_available": False,
        "device_name": None,
        "vram_used_mib": 0.0,
        "vram_allocated_mib": 0.0,
        "vram_reserved_mib": 0.0,
        "reason": "ok",
    }
    try:
        if torch.cuda.is_available():
            torch.cuda.init()
            info["cuda_available"] = True
            info["device_name"] = torch.cuda.get_device_name(0)
            info["vram_allocated_mib"] = round(torch.cuda.memory_allocated(0) / (1024.0 * 1024.0), 2)
            info["vram_reserved_mib"] = round(torch.cuda.memory_reserved(0) / (1024.0 * 1024.0), 2)
            info["vram_used_mib"] = info["vram_reserved_mib"]
        else:
            info["reason"] = "torch.cuda.is_available() == False"
    except Exception as exc:
        info["cuda_available"] = False
        info["reason"] = f"{type(exc).__name__}: {exc}"
    return info


def select_device_and_dtype(requested: str = "auto") -> tuple[str, torch.dtype, str]:
    """Choose execution device and dtype with clean CPU fallback."""
    req = (requested or "auto").strip().lower()
    if req not in ("auto", "cuda", "cuda:0", "cpu"):
        raise ValueError(f"Unsupported device {requested!r}; expected auto|cuda|cpu")
    cuda_info = probe_cuda_runtime()
    if req in ("auto", "cuda", "cuda:0") and cuda_info["cuda_available"]:
        dt = torch.bfloat16 if torch.cuda.is_bf16_supported() else torch.float16
        return "cuda:0", dt, "cuda_ready"
    if req in ("cuda", "cuda:0") and not cuda_info["cuda_available"]:
        return "cpu", torch.float32, f"cuda_fallback_to_cpu ({cuda_info['reason']})"
    return "cpu", torch.float32, "cpu_selected" if req == "cpu" else f"auto_cpu_fallback ({cuda_info['reason']})"


def list_models_payload() -> list[dict[str, Any]]:
    """Return metadata for all 6 local checkpoints for GET /api/models."""
    items: list[dict[str, Any]] = []
    for cid, spec in MODEL_SPECS.items():
        snap = HUB_DIR / f"models--{spec['repo']}" / "snapshots" / spec["revision"]
        cfg_path = snap / "config.json"
        available = snap.exists() and cfg_path.exists() and (snap / "model.safetensors").exists()
        dims: dict[str, Any] = {}
        if available:
            cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
            d_model = int(cfg["hidden_size"])
            n_heads = int(cfg["num_attention_heads"])
            n_layers = int(cfg["num_hidden_layers"])
            d_mlp = int(cfg["intermediate_size"])
            dims = {
                "n_layers": n_layers,
                "d_model": d_model,
                "n_heads": n_heads,
                "head_dim": int(cfg.get("head_dim") or (d_model // n_heads)),
                "d_mlp": d_mlp,
                "L": n_layers,
                "H": n_heads,
                "d": d_model,
                "mlp": d_mlp,
            }
        items.append({
            "id": cid,
            "model_id": cid,
            "name": spec["label"],
            "label": spec["label"],
            "kind": spec["kind"],
            "revision": spec["revision"],
            "vram_mib": spec["est_vram_mib"],
            "est_vram_mib": spec["est_vram_mib"],
            "available": available,
            "supports_delta_mode": bool(spec["supports_delta_mode"]),
            **dims,
        })
    return items


def load_hf_model(
    model_id: str,
    device: str = "auto",
) -> tuple[torch.nn.Module, Any, dict[str, Any]]:
    """Load pinned local checkpoint in eval no-grad mode with zero disk writes."""
    cid = canonical_model_id(model_id)
    spec = MODEL_SPECS[cid]
    kind = spec["kind"]
    p = snapshot_path(cid)
    dev, dtype, dev_note = select_device_and_dtype(device)

    t0 = time.perf_counter()
    tok = AutoTokenizer.from_pretrained(p, local_files_only=True, trust_remote_code=False)
    kw: dict[str, Any] = {
        "local_files_only": True,
        "trust_remote_code": False,
        "dtype": dtype,
        "attn_implementation": "eager",
    }
    if kind == "encoder":
        model = AutoModel.from_pretrained(p, **kw)
    elif kind == "diffusion":
        raw = json.loads((p / "config.json").read_text(encoding="utf-8"))
        for drop in ("auto_map", "architectures", "model_type"):
            raw.pop(drop, None)
        model = Qwen3ForCausalLM.from_pretrained(p, config=Qwen3Config(**raw), **kw)
    else:
        model = AutoModelForCausalLM.from_pretrained(p, **kw)

    model.eval()
    for param in model.parameters():
        param.requires_grad_(False)
    if dev != "cpu":
        model = model.to(dev)

    meta = {
        "model_id": cid,
        "kind": kind,
        "revision": spec["revision"],
        "device": dev,
        "dtype": str(dtype).replace("torch.", ""),
        "device_note": dev_note,
        "load_s": round(time.perf_counter() - t0, 3),
    }
    return model, tok, meta


def _canonicalize_sign(v: torch.Tensor) -> torch.Tensor:
    """Deterministically orient a vector so its largest-magnitude entry is positive."""
    idx = int(v.abs().argmax().item())
    if float(v[idx].item()) < 0.0:
        return -v
    return v


def _compute_unemb_bottom_subspace(
    W_U: torch.Tensor,
    g_final: torch.Tensor | None,
) -> torch.Tensor:
    """Compute exact bottom-10% right singular subspace V_bot [d, k10] of effective W_U."""
    Wu = W_U.detach().cpu().float()
    d = int(Wu.shape[1])
    k10 = max(1, d // 10)
    G = (Wu.T @ Wu).double()
    if g_final is not None:
        gf = g_final.detach().cpu().double()
        G = G * (gf[:, None] * gf[None, :])
    _, V = torch.linalg.eigh(G)
    # eigh returns eigenvalues ascending: first k10 columns are exact bottom-10% subspace!
    return V[:, :k10].float().contiguous()


def _extract_delta_modes_streaming(
    V_bot: torch.Tensor,
    n_layers: int,
    d_model: int,
    top_k: int = DEFAULT_DELTA_MODES,
) -> list[dict[str, Any]]:
    """Stream W_instruct - W_base from safetensors (zero double model load) -> top-k SVD modes."""
    p_base = snapshot_path("qwen2.5-1.5b-base") / "model.safetensors"
    p_inst = snapshot_path("qwen2.5-1.5b-instruct") / "model.safetensors"
    candidates: list[dict[str, Any]] = []

    with safe_open(p_base, framework="pt", device="cpu") as fb, safe_open(p_inst, framework="pt", device="cpu") as fi:
        for layer in range(n_layers):
            for tag, suffix in (("o_proj", "self_attn.o_proj.weight"), ("down_proj", "mlp.down_proj.weight")):
                tname = f"model.layers.{layer}.{suffix}"
                dW = (fi.get_tensor(tname).float() - fb.get_tensor(tname).float())
                # dW is [d_model, in_dim]; Gram dW @ dW.T is [d_model, d_model]
                G = (dW @ dW.T).double()
                ev, U = torch.linalg.eigh(G)
                # Top 2 singular directions per matrix
                for rank_i in range(2):
                    col_idx = d_model - 1 - rank_i
                    sv = math.sqrt(max(float(ev[col_idx].item()), 0.0))
                    u = _canonicalize_sign(U[:, col_idx].float())
                    u = u / u.norm().clamp_min(EPS)
                    sp_frac = float((V_bot.T @ u).pow(2).sum().clamp(0.0, 1.0).item())
                    candidates.append({
                        "layer": layer,
                        "source": tag,
                        "sigma": sv,
                        "unit_dir": u,
                        "scratchpad_frac": sp_frac,
                    })

    candidates.sort(key=lambda c: (-c["sigma"], c["layer"], c["source"]))
    selected = candidates[:top_k]
    # Assign deterministic per-layer index k
    per_layer_count: dict[int, int] = {}
    out: list[dict[str, Any]] = []
    for item in selected:
        layer = int(item["layer"])
        k_idx = per_layer_count.get(layer, 0)
        per_layer_count[layer] = k_idx + 1
        out.append({
            "id": f"L{layer}:delta:{k_idx}",
            "layer": layer,
            "module": "delta_mode",
            "index": k_idx,
            "norm": float(item["sigma"]),
            "scratchpad_frac": float(item["scratchpad_frac"]),
            "label": f"L{layer} dW{k_idx}",
            "unit_dir": item["unit_dir"],
            "source": item["source"],
        })
    return out


@dataclass
class GeometryBundle:
    """In-memory weight geometry JSON + exact projection & write-direction tensors."""
    geometry: dict[str, Any]
    V3: torch.Tensor            # [d, 3] float32
    mu: torch.Tensor            # [d] float32
    scale_xyz: torch.Tensor     # [3] float32
    mean_weight: float
    node_ids: list[str]
    node_index_map: dict[str, int]
    write_dirs: torch.Tensor    # [N, d] float16 unit vectors
    mlp_indices_by_layer: list[list[int]]
    resid_indices: list[int]

    def project_residual(self, h_vec: torch.Tensor, layer: int) -> tuple[list[float], list[float]]:
        """Project a d-dim live residual state into the exact shared [-1, 1]^3 geometry frame."""
        v = h_vec.detach().cpu().float().reshape(-1)
        u = v / v.norm().clamp_min(EPS)
        x = u * self.mean_weight
        c = (x - self.mu) @ self.V3
        scaled = (c / self.scale_xyz.clamp_min(1e-6)).clamp(-1.0, 1.0)
        xyz = [round(float(scaled[0].item()), 5), round(float(scaled[1].item()), 5), round(float(scaled[2].item()), 5)]
        n_layers = int(self.geometry["n_layers"])
        z_layer = -1.0 + 2.0 * (float(layer) / max(n_layers - 1, 1))
        layer_xyz = [xyz[0], xyz[1], round(z_layer, 5)]
        return xyz, layer_xyz

    def get_write_dir(self, node_id: str) -> torch.Tensor | None:
        idx = self.node_index_map.get(node_id)
        if idx is None:
            return None
        return self.write_dirs[idx].float()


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


def _atomic_save_torch(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=".tmp_", suffix=".pt")
    os.close(fd)
    try:
        torch.save(payload, tmp_name)
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _cache_paths(model_id: str, delta_mode: bool) -> tuple[Path, Path]:
    cid = canonical_model_id(model_id)
    suffix = "_delta" if (delta_mode and MODEL_SPECS[cid]["supports_delta_mode"]) else ""
    return CACHE_DIR / f"geom_{cid}{suffix}.json", CACHE_DIR / f"basis_{cid}{suffix}.pt"


def _get_tensor_source(model_id: str, model: torch.nn.Module | None) -> tuple[dict[str, Any], Any, bool]:
    """Return (config_dict, getter_fn(key)->Tensor, close_fn_or_None)."""
    p = snapshot_path(model_id)
    cfg = json.loads((p / "config.json").read_text(encoding="utf-8"))
    if model is not None:
        sd = model.state_dict()

        def _get_from_model(key: str) -> torch.Tensor:
            if key in sd:
                return sd[key].detach().cpu().float()
            # Handle tied lm_head fallback
            if key == "lm_head.weight" and "model.embed_tokens.weight" in sd:
                return sd["model.embed_tokens.weight"].detach().cpu().float()
            raise KeyError(f"Missing weight tensor {key!r} in loaded model")

        return cfg, _get_from_model, False

    st_file = safe_open(p / "model.safetensors", framework="pt", device="cpu")
    st_keys = set(st_file.keys())

    def _get_from_st(key: str) -> torch.Tensor:
        if key in st_keys:
            return st_file.get_tensor(key).float()
        if key == "lm_head.weight" and "model.embed_tokens.weight" in st_keys:
            return st_file.get_tensor("model.embed_tokens.weight").float()
        raise KeyError(f"Missing weight tensor {key!r} in safetensors")

    return cfg, _get_from_st, True


def extract_weight_geometry(
    model_id: str,
    *,
    model: torch.nn.Module | None = None,
    delta_mode: bool | None = None,
    mlp_per_layer: int = DEFAULT_MLP_PER_LAYER,
    n_resid_channels: int = DEFAULT_RESID_CHANNELS,
    n_delta_modes: int = DEFAULT_DELTA_MODES,
    use_cache: bool = True,
    force_recompute: bool = False,
) -> GeometryBundle:
    """Extract (or load cached) deterministic `weight_geometry_v1` + basis tensors."""
    cid = canonical_model_id(model_id)
    spec = MODEL_SPECS[cid]
    kind = spec["kind"]
    want_delta = bool(spec["supports_delta_mode"]) if delta_mode is None else (
        bool(delta_mode) and bool(spec["supports_delta_mode"])
    )
    geom_path, basis_path = _cache_paths(cid, want_delta)

    if use_cache and not force_recompute and geom_path.exists() and basis_path.exists():
        geom = json.loads(geom_path.read_text(encoding="utf-8"))
        if (
            geom.get("schema") == "weight_geometry_v1"
            and geom.get("model_id") == cid
            and geom.get("revision") == spec["revision"]
        ):
            bt = torch.load(basis_path, map_location="cpu", weights_only=False)
            return GeometryBundle(
                geometry=geom,
                V3=bt["V3"].float(),
                mu=bt["mu"].float(),
                scale_xyz=bt["scale_xyz"].float(),
                mean_weight=float(bt["mean_weight"]),
                node_ids=list(bt["node_ids"]),
                node_index_map={nid: i for i, nid in enumerate(bt["node_ids"])},
                write_dirs=bt["write_dirs"],
                mlp_indices_by_layer=bt["mlp_indices_by_layer"],
                resid_indices=bt["resid_indices"],
            )

    t0 = time.perf_counter()
    cfg, get_t, _ = _get_tensor_source(cid, model)
    n_layers = int(cfg["num_hidden_layers"])
    d_model = int(cfg["hidden_size"])
    n_heads = int(cfg["num_attention_heads"])
    head_dim = int(cfg.get("head_dim") or (d_model // n_heads))
    d_mlp = int(cfg["intermediate_size"])

    # 1. Exact bottom-10% unembedding subspace V_bot
    if kind == "encoder":
        W_U = get_t("embeddings.word_embeddings.weight")
        g_final = None
    else:
        W_U = get_t("lm_head.weight")
        g_final = get_t("model.norm.weight")
    V_bot = _compute_unemb_bottom_subspace(W_U, g_final)
    del W_U

    raw_nodes: list[dict[str, Any]] = []
    mlp_indices_by_layer: list[list[int]] = []
    # Track per-layer channel write energy [n_layers, d_model] for massive residual channels
    chan_layer_energy = torch.zeros((n_layers, d_model), dtype=torch.float64)

    for layer in range(n_layers):
        if kind == "encoder":
            W_O = get_t(f"encoder.layer.{layer}.attention.output.dense.weight")
            W_up = get_t(f"encoder.layer.{layer}.intermediate.dense.weight")
            W_down = get_t(f"encoder.layer.{layer}.output.dense.weight")
        else:
            W_O = get_t(f"model.layers.{layer}.self_attn.o_proj.weight")
            W_up = get_t(f"model.layers.{layer}.mlp.up_proj.weight")
            W_down = get_t(f"model.layers.{layer}.mlp.down_proj.weight")

        actual_head_dim = int(W_O.shape[1] // n_heads)
        if actual_head_dim != head_dim:
            head_dim = actual_head_dim

        # Accumulate row write energy into residual stream per channel
        chan_layer_energy[layer] = (
            W_O.double().pow(2).sum(dim=1) + W_down.double().pow(2).sum(dim=1)
        )

        # 2. ALL attention heads: W_O slice write direction in R^{d_model}
        W_O_heads = W_O.view(d_model, n_heads, head_dim)
        for h_idx in range(n_heads):
            W_h = W_O_heads[:, h_idx, :]  # [d_model, head_dim]
            frob = float(W_h.norm().item())
            # Exact top left singular vector via compact [head_dim, head_dim] Gram
            G_h = (W_h.T @ W_h).double()
            ev_h, V_h = torch.linalg.eigh(G_h)
            top_v = V_h[:, -1].float()
            u_dir = W_h @ top_v
            u_norm = float(u_dir.norm().item())
            if u_norm < EPS:
                u_dir = torch.zeros(d_model, dtype=torch.float32)
                u_dir[h_idx % d_model] = 1.0
            else:
                u_dir = _canonicalize_sign(u_dir / u_norm)
            proj_bot = float((V_bot.T @ W_h).pow(2).sum().item())
            sp_frac = proj_bot / max(frob * frob, EPS)
            raw_nodes.append({
                "id": f"L{layer}:head:{h_idx}",
                "layer": layer,
                "module": "attn_head",
                "index": h_idx,
                "norm": frob,
                "scratchpad_frac": max(0.0, min(1.0, sp_frac)),
                "label": f"L{layer} H{h_idx}",
                "unit_dir": u_dir,
            })

        # 3. Top-energy MLP neurons ranked deterministically by ||w_down[:,i]||_2 * ||w_up[i,:]||_2
        down_norms = W_down.pow(2).sum(dim=0).sqrt()  # [d_mlp]
        up_norms = W_up.pow(2).sum(dim=1).sqrt()      # [d_mlp]
        scores = down_norms * up_norms                # [d_mlp]
        k_mlp = min(mlp_per_layer, int(scores.shape[0]))
        # Deterministic sort with ascending index tie-breaker
        score_list = [(-float(scores[i].item()), i) for i in range(int(scores.shape[0]))]
        score_list.sort()
        top_mlp_indices = [idx for _, idx in score_list[:k_mlp]]
        mlp_indices_by_layer.append(top_mlp_indices)

        W_down_sel = W_down[:, top_mlp_indices]  # [d_model, k_mlp]
        sel_down_norms = down_norms[top_mlp_indices].clamp_min(EPS)
        U_mlp = W_down_sel / sel_down_norms.unsqueeze(0)  # [d_model, k_mlp]
        # Batch scratchpad_frac for all selected MLP neurons in this layer
        sp_mlp = (V_bot.T @ U_mlp).pow(2).sum(dim=0).clamp(0.0, 1.0)
        for pos_j, n_idx in enumerate(top_mlp_indices):
            u_vec = U_mlp[:, pos_j].contiguous()
            raw_nodes.append({
                "id": f"L{layer}:mlp:{n_idx}",
                "layer": layer,
                "module": "mlp_neuron",
                "index": int(n_idx),
                "norm": float(scores[n_idx].item()),
                "scratchpad_frac": float(sp_mlp[pos_j].item()),
                "label": f"L{layer} M{n_idx}",
                "unit_dir": u_vec,
            })

    # 4. Top-48 massive residual / scratchpad channels
    total_chan_energy = chan_layer_energy.sum(dim=0)  # [d_model]
    peak_layer_per_chan = chan_layer_energy.argmax(dim=0)  # [d_model]
    chan_sp_frac = V_bot.pow(2).sum(dim=1).clamp(0.0, 1.0)  # [d_model]

    k_res = min(n_resid_channels, d_model)
    half_k = k_res // 2
    by_energy = [(-float(total_chan_energy[j].item()), j) for j in range(d_model)]
    by_energy.sort()
    by_sp = [(-float(chan_sp_frac[j].item()), -float(total_chan_energy[j].item()), j) for j in range(d_model)]
    by_sp.sort()

    chosen_chans: list[int] = []
    seen_chans: set[int] = set()
    for _, j in by_energy[:half_k]:
        if j not in seen_chans:
            chosen_chans.append(j)
            seen_chans.add(j)
    for _, _, j in by_sp:
        if len(chosen_chans) >= k_res:
            break
        if j not in seen_chans:
            chosen_chans.append(j)
            seen_chans.add(j)
    for _, j in by_energy:
        if len(chosen_chans) >= k_res:
            break
        if j not in seen_chans:
            chosen_chans.append(j)
            seen_chans.add(j)

    chosen_chans.sort(key=lambda j: (int(peak_layer_per_chan[j].item()), j))
    for j in chosen_chans:
        pk_layer = int(peak_layer_per_chan[j].item())
        e_vec = torch.zeros(d_model, dtype=torch.float32)
        e_vec[j] = 1.0
        raw_nodes.append({
            "id": f"L{pk_layer}:resid:{j}",
            "layer": pk_layer,
            "module": "resid_channel",
            "index": int(j),
            "norm": float(math.sqrt(max(float(total_chan_energy[j].item()), EPS))),
            "scratchpad_frac": float(chan_sp_frac[j].item()),
            "label": f"R{j} (L{pk_layer})",
            "unit_dir": e_vec,
        })

    # 5. Optional top-32 Base->Instruct delta_mode SVD directions
    if want_delta:
        delta_nodes = _extract_delta_modes_streaming(
            V_bot, n_layers=n_layers, d_model=d_model, top_k=n_delta_modes
        )
        raw_nodes.extend(delta_nodes)

    # 6. Shared deterministic 3D SVD coordinates across all write vectors
    # Balance module norm scales via module-median normalized log1p weight so all families coexist cleanly
    norms_by_mod: dict[str, list[float]] = {}
    for nd in raw_nodes:
        norms_by_mod.setdefault(nd["module"], []).append(float(nd["norm"]))
    med_by_mod: dict[str, float] = {}
    for mod_k, vals in norms_by_mod.items():
        svals = sorted(vals)
        mid = len(svals) // 2
        med = svals[mid] if len(svals) % 2 == 1 else 0.5 * (svals[mid - 1] + svals[mid])
        med_by_mod[mod_k] = max(med, EPS)

    N = len(raw_nodes)
    U_stack = torch.stack([nd["unit_dir"] for nd in raw_nodes], dim=0)  # [N, d_model]
    weights = torch.tensor(
        [1.0 + math.log1p(max(float(nd["norm"]), 0.0) / med_by_mod[nd["module"]]) for nd in raw_nodes],
        dtype=torch.float32,
    )
    mean_weight = float(weights.mean().item())
    X = (U_stack * weights.unsqueeze(1)).double()  # [N, d_model]
    mu_d = X.mean(dim=0)
    X_c = X - mu_d.unsqueeze(0)

    # Exact deterministic SVD via smaller Gram matrix (or direct SVD)
    _, S, Vh = torch.linalg.svd(X_c, full_matrices=False)
    V3_d = Vh[:3].T.clone()  # [d_model, 3]
    for col in range(3):
        V3_d[:, col] = _canonicalize_sign(V3_d[:, col])
    total_var = float(S.pow(2).sum().clamp_min(EPS).item())
    var3 = float(S[:3].pow(2).sum().item()) / total_var

    coords = (X_c @ V3_d).float()  # [N, 3]
    scale_xyz = coords.abs().max(dim=0).values.clamp_min(1e-6)  # [3]
    xyz_norm = (coords / scale_xyz.unsqueeze(0)).clamp(-1.0, 1.0)

    counts = {"attn_head": 0, "mlp_neuron": 0, "resid_channel": 0, "delta_mode": 0}
    nodes_json: list[dict[str, Any]] = []
    node_ids: list[str] = []
    for idx_i, nd in enumerate(raw_nodes):
        counts[nd["module"]] = counts.get(nd["module"], 0) + 1
        layer = int(nd["layer"])
        x0 = round(float(xyz_norm[idx_i, 0].item()), 5)
        y0 = round(float(xyz_norm[idx_i, 1].item()), 5)
        z0 = round(float(xyz_norm[idx_i, 2].item()), 5)
        z_layer = round(-1.0 + 2.0 * (float(layer) / max(n_layers - 1, 1)), 5)
        node_ids.append(nd["id"])
        nodes_json.append({
            "id": nd["id"],
            "layer": layer,
            "module": nd["module"],
            "index": int(nd["index"]),
            "xyz": [x0, y0, z0],
            "layer_xyz": [x0, y0, z_layer],
            "norm": round(float(nd["norm"]), 5),
            "scratchpad_frac": round(float(nd["scratchpad_frac"]), 5),
            "label": nd["label"],
        })

    geometry: dict[str, Any] = {
        "schema": "weight_geometry_v1",
        "model_id": cid,
        "revision": spec["revision"],
        "kind": kind,
        "n_layers": n_layers,
        "d_model": d_model,
        "n_heads": n_heads,
        "head_dim": head_dim,
        "d_mlp": d_mlp,
        "delta_mode": want_delta,
        "basis": {
            "method": "global_svd_plus_depth",
            "var3": round(var3, 6),
            "scale_xyz": [round(float(scale_xyz[c].item()), 6) for c in range(3)],
            "node_count": N,
            "extract_s": round(time.perf_counter() - t0, 3),
        },
        "counts": counts,
        "nodes": nodes_json,
    }

    V3_f = V3_d.float().contiguous()
    mu_f = mu_d.float().contiguous()
    write_dirs_fp16 = U_stack.to(torch.float16).contiguous()

    if use_cache:
        _atomic_write_json(geom_path, geometry)
        _atomic_save_torch(
            basis_path,
            {
                "V3": V3_f,
                "mu": mu_f,
                "scale_xyz": scale_xyz.float().contiguous(),
                "mean_weight": mean_weight,
                "node_ids": node_ids,
                "write_dirs": write_dirs_fp16,
                "mlp_indices_by_layer": mlp_indices_by_layer,
                "resid_indices": chosen_chans,
            },
        )

    return GeometryBundle(
        geometry=geometry,
        V3=V3_f,
        mu=mu_f,
        scale_xyz=scale_xyz.float().contiguous(),
        mean_weight=mean_weight,
        node_ids=node_ids,
        node_index_map={nid: i for i, nid in enumerate(node_ids)},
        write_dirs=write_dirs_fp16,
        mlp_indices_by_layer=mlp_indices_by_layer,
        resid_indices=chosen_chans,
    )


def export_demo_geometry(model_id: str = "smollm2-360m", out_path: Path | None = None) -> Path:
    """Export deterministic demo geometry JSON into app/data/demo_geometry_smollm2.json."""
    target = out_path or (SUITE_ROOT / "app" / "data" / "demo_geometry_smollm2.json")
    bundle = extract_weight_geometry(model_id, use_cache=True)
    _atomic_write_json(target, bundle.geometry)
    return target


def release_cuda_memory() -> float:
    """Force Python GC + CUDA cache flush and return current allocated/reserved MiB."""
    gc.collect()
    if probe_cuda_runtime()["cuda_available"]:
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        if hasattr(torch.cuda, "ipc_collect"):
            torch.cuda.ipc_collect()
        return round(torch.cuda.memory_reserved(0) / (1024.0 * 1024.0), 2)
    return 0.0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Extract weight_geometry_v1 for local models.")
    parser.add_argument("--model", default="smollm2-360m", help="Model id or 'all'")
    parser.add_argument("--force", action="store_true", help="Recompute ignoring cache")
    parser.add_argument("--export-demo", action="store_true", help="Export app/data/demo_geometry_smollm2.json")
    args = parser.parse_args(argv)

    targets = list(MODEL_SPECS.keys()) if args.model == "all" else [canonical_model_id(args.model)]
    for mid in targets:
        bundle = extract_weight_geometry(mid, force_recompute=args.force)
        g = bundle.geometry
        print(
            f"[geom] {mid}: nodes={len(g['nodes'])} counts={g['counts']} "
            f"var3={g['basis']['var3']:.5f} extract_s={g['basis']['extract_s']}s",
            flush=True,
        )
    if args.export_demo:
        out = export_demo_geometry("smollm2-360m")
        print(f"[geom] exported demo geometry -> {out} ({out.stat().st_size} B)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
