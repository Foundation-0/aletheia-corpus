"""LivingCache: Session-persistent, fail-closed SHA-256 verified FoldKVCache save/load.

Persists the COMPLETE ``FoldKVCache`` state (hot sinks, sliding window, ALL 3-bit KIVI
cold archive blocks, 4-bit clean IR centroids, block positions, config, and RoPE inv_freq)
to disk and reloads it across sessions with zero re-prefill and fail-closed SHA-256
integrity verification.
"""

from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path
from typing import Any

import torch

from coherence_llm.memory.fold_cache import FoldKVCache, FoldKVConfig, FoldKVLayer
from coherence_llm.memory.quant import PackedKIVIBlock

LIVING_CACHE_SCHEMA = "coherence-living-cache-v1"


def _pack_kivi_to_dict(blk: PackedKIVIBlock) -> dict[str, Any]:
    return {
        "n_bits": blk.n_bits,
        "group_size": blk.group_size,
        "n_tokens": blk.n_tokens,
        "k_pad": blk.k_pad,
        "k_exact": blk.k_exact.cpu() if blk.k_exact is not None else None,
        "v_exact": blk.v_exact.cpu() if blk.v_exact is not None else None,
        "k_codes": blk.k_codes.cpu() if blk.k_codes is not None else None,
        "k_min": blk.k_min.cpu() if blk.k_min is not None else None,
        "k_scale": blk.k_scale.cpu() if blk.k_scale is not None else None,
        "v_codes": blk.v_codes.cpu() if blk.v_codes is not None else None,
        "v_min": blk.v_min.cpu() if blk.v_min is not None else None,
        "v_scale": blk.v_scale.cpu() if blk.v_scale is not None else None,
    }


def _dict_to_pack_kivi(d: dict[str, Any]) -> PackedKIVIBlock:
    return PackedKIVIBlock(
        n_bits=d["n_bits"],
        group_size=int(d["group_size"]),
        n_tokens=int(d["n_tokens"]),
        k_pad=int(d["k_pad"]),
        k_exact=d["k_exact"],
        v_exact=d["v_exact"],
        k_codes=d["k_codes"],
        k_min=d["k_min"],
        k_scale=d["k_scale"],
        v_codes=d["v_codes"],
        v_min=d["v_min"],
        v_scale=d["v_scale"],
    )


def _tensor_cpu(t: torch.Tensor | None) -> torch.Tensor | None:
    return t.detach().cpu() if t is not None else None


def _to_device(t: torch.Tensor | None, dev: torch.device) -> torch.Tensor | None:
    return t.to(device=dev) if t is not None else None


class LivingCache:
    """Session-spanning persistent virtual-memory serializer for ``FoldKVCache``."""

    @staticmethod
    def save(
        cache: FoldKVCache,
        path: str | Path,
        *,
        metadata: dict[str, Any] | None = None,
    ) -> tuple[Path, str]:
        """Serialize ``FoldKVCache`` to disk with a fail-closed SHA-256 content digest.

        Returns ``(saved_path, sha256_hex)``.
        """
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)

        layers_state: list[dict[str, Any]] = []
        for layer in cache.layers:
            assert isinstance(layer, FoldKVLayer)
            layers_state.append(
                {
                    "layer_idx": layer.layer_idx,
                    "is_global": layer.is_global,
                    "radar_mode": layer.radar_mode,
                    "total_tokens": layer.total_tokens,
                    "archived_tokens": layer.archived_tokens,
                    "k_sink": _tensor_cpu(layer.k_sink),
                    "v_sink": _tensor_cpu(layer.v_sink),
                    "k_sink_pre": _tensor_cpu(layer.k_sink_pre),
                    "k_window": _tensor_cpu(layer.k_window),
                    "v_window": _tensor_cpu(layer.v_window),
                    "k_window_pre": _tensor_cpu(layer.k_window_pre),
                    "window_positions": _tensor_cpu(layer.window_positions),
                    "cold_blocks": [_pack_kivi_to_dict(b) for b in layer.cold_blocks],
                    "cold_blocks_pre": [_pack_kivi_to_dict(b) for b in layer.cold_blocks_pre],
                    "radar_centroids_pre": [t.detach().cpu() for t in layer.radar_centroids_pre],
                    "radar_centroids_lab": [t.detach().cpu() for t in layer.radar_centroids_lab],
                    "radar_box_min": [t.detach().cpu() for t in layer.radar_box_min],
                    "radar_box_max": [t.detach().cpu() for t in layer.radar_box_max],
                    "block_mean_pos": list(layer.block_mean_pos),
                }
            )

        payload = {
            "schema": LIVING_CACHE_SCHEMA,
            "num_layers": len(cache.layers),
            "head_dim": cache.head_dim,
            "resolved_radar_mode": cache.resolved_radar_mode,
            "fold_config": cache.fold_config.to_dict(),
            "inv_freq": _tensor_cpu(cache.inv_freq),
            "ir_mask": cache.ir_mask.detach().cpu(),
            "metadata": dict(metadata or {}),
            "layers": layers_state,
        }

        buf = io.BytesIO()
        torch.save(payload, buf)
        raw_bytes = buf.getvalue()
        digest = hashlib.sha256(raw_bytes).hexdigest()

        p.write_bytes(raw_bytes)
        manifest_path = p.with_suffix(p.suffix + ".sha256.json")
        manifest_path.write_text(
            json.dumps(
                {
                    "schema": LIVING_CACHE_SCHEMA,
                    "file": p.name,
                    "sha256": digest,
                    "seq_len": cache.get_seq_length(),
                    "num_layers": len(cache.layers),
                    "metadata": dict(metadata or {}),
                },
                indent=2,
                sort_keys=True,
            )
        )
        return p, digest

    @staticmethod
    def load(
        path: str | Path,
        *,
        device: torch.device | str = "cpu",
        verify: bool = True,
    ) -> FoldKVCache:
        """Reload a persisted ``FoldKVCache`` with fail-closed SHA-256 verification."""
        p = Path(path)
        raw_bytes = p.read_bytes()
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()

        manifest_path = p.with_suffix(p.suffix + ".sha256.json")
        if verify:
            if not manifest_path.exists():
                raise ValueError(f"Missing SHA-256 manifest {manifest_path} for fail-closed LivingCache.load().")
            man = json.loads(manifest_path.read_text())
            expected_sha = str(man["sha256"])
            if actual_sha != expected_sha:
                raise ValueError(
                    f"LivingCache SHA-256 integrity check FAILED: expected {expected_sha[:16]}..., "
                    f"got {actual_sha[:16]}..."
                )

        payload = torch.load(io.BytesIO(raw_bytes), map_location="cpu", weights_only=True)
        if payload.get("schema") != LIVING_CACHE_SCHEMA:
            raise ValueError(f"Unsupported LivingCache schema: {payload.get('schema')!r}")

        dev = torch.device(device)
        cfg = FoldKVConfig(**payload["fold_config"])
        glob_idx = tuple(int(ls["layer_idx"]) for ls in payload["layers"] if ls["is_global"])
        cache = FoldKVCache(
            num_layers=int(payload["num_layers"]),
            head_dim=int(payload["head_dim"]),
            config=cfg,
            inv_freq=payload["inv_freq"],
            global_layer_indices=glob_idx,
        )
        cache.resolved_radar_mode = str(payload["resolved_radar_mode"])
        cache.ir_mask = payload["ir_mask"].bool()

        for ls in payload["layers"]:
            layer = cache.get_layer(int(ls["layer_idx"]))
            layer.radar_mode = str(ls["radar_mode"])
            layer.total_tokens = int(ls["total_tokens"])
            layer.archived_tokens = int(ls["archived_tokens"])
            layer.k_sink = _to_device(ls["k_sink"], dev)
            layer.v_sink = _to_device(ls["v_sink"], dev)
            layer.k_sink_pre = _to_device(ls["k_sink_pre"], dev)
            layer.k_window = _to_device(ls["k_window"], dev)
            layer.v_window = _to_device(ls["v_window"], dev)
            layer.k_window_pre = _to_device(ls["k_window_pre"], dev)
            layer.window_positions = _to_device(ls["window_positions"], dev)
            layer.cold_blocks = [_dict_to_pack_kivi(b) for b in ls["cold_blocks"]]
            layer.cold_blocks_pre = [_dict_to_pack_kivi(b) for b in ls["cold_blocks_pre"]]
            layer.radar_centroids_pre = [t.to(device=dev) for t in ls["radar_centroids_pre"]]
            layer.radar_centroids_lab = [t.to(device=dev) for t in ls["radar_centroids_lab"]]
            layer.radar_box_min = [t.to(device=dev) for t in ls["radar_box_min"]]
            layer.radar_box_max = [t.to(device=dev) for t in ls["radar_box_max"]]
            layer.block_mean_pos = list(ls["block_mean_pos"])

        return cache
