"""PortableVault: Fail-closed SHA-256 verified cross-model memory container (Gate 18).

Supports two certified Gate 18 workflows:
  1. **Cross-model / cross-tokenizer portable IR-centroid memory (Gate 18A):**
     Export content-frame M8 pre-RoPE IR block centroids from a source ``FoldKVCache``
     and transport them into a target model's chart via ``CrossModelAligner`` for
     zero-prefill cross-model chunk retrieval (99.0% Top-1 / 100% Top-4 on Qwen3 <-> Llama-3).
  2. **Same-family / Base -> Chat zero-prefill latent transfer (Gate 18B):**
     Export per-layer compressed latents (e.g., DeepSeek MLA 3-bit KIVI) and transfer
     via identity, SO(D) Procrustes, or Ridge affine transport.

Security note (explicitly documented):
  * Uses an unkeyed SHA-256 content integrity digest to detect accidental corruption
    or mismatched manifests fail-closed; this is integrity checking, NOT cryptographic
    authentication against an active adversary.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
from typing import Any

import numpy as np
import torch

from coherence_llm.memory.fold_cache import FoldKVCache
from coherence_llm.portable.chart import CrossModelAligner, l2_normalize

VAULT_SCHEMA = "coherence-vault-v1"


def _compute_digest(meta_core: dict[str, Any], arrays: dict[str, np.ndarray]) -> str:
    h = hashlib.sha256()
    h.update(json.dumps(meta_core, sort_keys=True, separators=(",", ":")).encode("utf-8"))
    for k in sorted(arrays.keys()):
        arr = np.ascontiguousarray(arrays[k])
        h.update(k.encode("utf-8"))
        h.update(str(arr.dtype).encode("utf-8"))
        h.update(str(arr.shape).encode("utf-8"))
        h.update(arr.tobytes())
    return h.hexdigest()


@dataclass
class PortableVault:
    """Versioned, SHA-256 integrity-verified portable LLM memory vault."""

    source_model: str
    vault_kind: str                           # "ir_centroids" | "mla_latents" | "chart_projected"
    block_size: int
    layer_arrays: dict[int, np.ndarray]       # layer_idx -> float32 array [N_b, d_feat] or [n_kv, N_b, d_h]
    metadata: dict[str, Any] = field(default_factory=dict)
    sha256: str = ""

    def __post_init__(self) -> None:
        if not self.sha256:
            self.sha256 = self.compute_sha256()

    def _meta_core(self) -> dict[str, Any]:
        return {
            "schema": VAULT_SCHEMA,
            "source_model": self.source_model,
            "vault_kind": self.vault_kind,
            "block_size": int(self.block_size),
            "layers": sorted(int(k) for k in self.layer_arrays.keys()),
            "metadata": self.metadata,
        }

    def _packed_arrays(self) -> dict[str, np.ndarray]:
        return {f"layer_{int(li)}": np.asarray(arr, dtype=np.float32) for li, arr in sorted(self.layer_arrays.items())}

    def compute_sha256(self) -> str:
        return _compute_digest(self._meta_core(), self._packed_arrays())

    def verify_integrity(self) -> bool:
        return self.sha256 == self.compute_sha256()

    @classmethod
    def from_cache(
        cls,
        cache: FoldKVCache,
        *,
        source_model: str = "unknown",
        layers: list[int] | None = None,
        flatten_heads: bool = True,
        metadata: dict[str, Any] | None = None,
    ) -> "PortableVault":
        """Export archived content-frame M8 IR block centroids from a ``FoldKVCache``."""
        selected = layers if layers is not None else list(range(len(cache.layers)))
        out: dict[int, np.ndarray] = {}
        for li in selected:
            layer = cache.get_layer(li)
            cent = layer.extract_ir_centroids(content_frame=True)  # [B, n_kv, N_b, d_h]
            if cent is None:
                continue
            arr = cent[0].float().numpy()  # [n_kv, N_b, d_h]
            if flatten_heads:
                # [N_b, n_kv * d_h] ready for OutOfSampleCRTChart / CrossModelAligner
                n_kv, n_b, d_h = arr.shape
                arr = np.transpose(arr, (1, 0, 2)).reshape(n_b, n_kv * d_h)
            out[int(li)] = arr.astype(np.float32)

        if not out:
            raise ValueError(
                "FoldKVCache has 0 archived blocks to export. "
                "Prefill past sink_tokens + window_size + block_size before exporting a vault."
            )
        meta = dict(metadata or {})
        meta["seq_len"] = cache.get_seq_length()
        meta["flatten_heads"] = bool(flatten_heads)
        meta["radar_mode"] = cache.resolved_radar_mode
        return cls(
            source_model=source_model,
            vault_kind="ir_centroids",
            block_size=cache.fold_config.block_size,
            layer_arrays=out,
            metadata=meta,
        )

    @classmethod
    def from_latents(
        cls,
        latents_by_layer: dict[int, np.ndarray | torch.Tensor],
        *,
        source_model: str = "unknown",
        block_size: int = 1,
        metadata: dict[str, Any] | None = None,
    ) -> "PortableVault":
        """Create a Gate 18B portable latent vault (e.g., DeepSeek MLA compressed KV latents)."""
        out: dict[int, np.ndarray] = {}
        for li, tensor in latents_by_layer.items():
            if isinstance(tensor, torch.Tensor):
                arr = tensor.detach().float().cpu().numpy()
            else:
                arr = np.asarray(tensor, dtype=np.float32)
            out[int(li)] = arr.astype(np.float32)
        return cls(
            source_model=source_model,
            vault_kind="mla_latents",
            block_size=block_size,
            layer_arrays=out,
            metadata=dict(metadata or {}),
        )

    def transport_with_aligner(
        self,
        aligner: CrossModelAligner,
        *,
        layer_idx: int,
    ) -> "PortableVault":
        """Project a layer's exported centroids into a target model's chart via ``CrossModelAligner``."""
        if layer_idx not in self.layer_arrays:
            raise KeyError(f"Layer {layer_idx} not present in vault (available: {sorted(self.layer_arrays)})")
        X_src = self.layer_arrays[layer_idx]
        if X_src.ndim != 2:
            raise ValueError(f"Expected 2D [N_b, d_feat] centroid matrix, got shape {X_src.shape}")
        Y_dst = aligner.project_src_to_dst(X_src).astype(np.float32)
        meta = dict(self.metadata)
        meta["transported_from"] = self.source_model
        meta["transported_to"] = aligner.dst_name
        meta["source_layer"] = int(layer_idx)
        return PortableVault(
            source_model=aligner.dst_name,
            vault_kind="chart_projected",
            block_size=self.block_size,
            layer_arrays={int(layer_idx): Y_dst},
            metadata=meta,
        )

    def transport_with_matrix(
        self,
        matrices_by_layer: dict[int, np.ndarray],
        *,
        biases_by_layer: dict[int, np.ndarray] | None = None,
        target_model: str = "target",
    ) -> "PortableVault":
        """Transport per-layer latents using SO(D) Procrustes or Ridge affine maps (Gate 18B)."""
        out: dict[int, np.ndarray] = {}
        for li, arr in self.layer_arrays.items():
            if li not in matrices_by_layer:
                continue
            M = np.asarray(matrices_by_layer[li], dtype=np.float64)
            Y = np.asarray(arr, dtype=np.float64) @ M
            if biases_by_layer is not None and li in biases_by_layer:
                Y = Y + np.asarray(biases_by_layer[li], dtype=np.float64)
            out[li] = Y.astype(np.float32)
        meta = dict(self.metadata)
        meta["transported_from"] = self.source_model
        meta["transported_to"] = target_model
        return PortableVault(
            source_model=target_model,
            vault_kind=self.vault_kind,
            block_size=self.block_size,
            layer_arrays=out,
            metadata=meta,
        )

    def retrieve(
        self,
        target_queries: np.ndarray,
        *,
        layer_idx: int,
        top_k: int = 4,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Query stored chunk representations in target chart space, returning ``(indices, scores)``."""
        if layer_idx not in self.layer_arrays:
            raise KeyError(f"Layer {layer_idx} not present in vault.")
        bank = l2_normalize(self.layer_arrays[layer_idx])
        q = l2_normalize(target_queries)
        if q.ndim == 1:
            q = q[None, :]
        sims = q @ bank.T  # [M, N_b]
        k_eff = min(int(top_k), bank.shape[0])
        idx = np.argsort(-sims, axis=-1)[:, :k_eff]
        scores = np.take_along_axis(sims, idx, axis=-1)
        return idx, scores

    def save(self, path: str | Path) -> Path:
        p = Path(path)
        if p.suffix != ".npz":
            p = p.with_suffix(".npz")
        p.parent.mkdir(parents=True, exist_ok=True)
        arrays = self._packed_arrays()
        digest = _compute_digest(self._meta_core(), arrays)
        self.sha256 = digest
        envelope = {
            "meta": self._meta_core(),
            "sha256": digest,
        }
        np.savez(p, manifest_json=np.array(json.dumps(envelope, sort_keys=True)), **arrays)
        return p

    @classmethod
    def load(cls, path: str | Path, *, verify: bool = True) -> "PortableVault":
        z = np.load(Path(path), allow_pickle=False)
        env = json.loads(str(z["manifest_json"].item()))
        meta = env["meta"]
        if meta.get("schema") != VAULT_SCHEMA:
            raise ValueError(f"Unsupported vault schema: {meta.get('schema')!r}")
        expected_sha = str(env["sha256"])
        arrays = {k: np.asarray(z[k], dtype=np.float32) for k in z.files if k != "manifest_json"}
        actual_sha = _compute_digest(meta, arrays)
        if verify and actual_sha != expected_sha:
            raise ValueError(
                f"PortableVault SHA-256 integrity check FAILED: expected {expected_sha[:16]}..., "
                f"got {actual_sha[:16]}..."
            )
        layer_arrays = {int(k.split("_", 1)[1]): arr for k, arr in arrays.items() if k.startswith("layer_")}
        return cls(
            source_model=str(meta["source_model"]),
            vault_kind=str(meta["vault_kind"]),
            block_size=int(meta["block_size"]),
            layer_arrays=layer_arrays,
            metadata=dict(meta.get("metadata", {})),
            sha256=expected_sha,
        )
