"""Lohe-Anatomy Importance Matrix Generator for llama.cpp / llama-quantize (M6).

Replaces the legacy ``tau`` eligibility imatrix with audited Lohe relative residual
kick ``||w_h|| / ||x||`` (Gates 2 & 7): high-kick attention heads receive boosted
quantization importance (more bits), while low-kick heads receive reduced weight.
Outputs standard binary ``llama-quantize --imatrix`` files compatible with
``project-89/llama.cpp-fold`` and upstream ``llama.cpp``.
"""

from __future__ import annotations

from pathlib import Path
import struct

import numpy as np

from coherence_llm.anatomy.scanner import LoheAnatomyReport


def generate_lohe_imatrix(
    report: LoheAnatomyReport,
    *,
    boost_high_kick: float = 2.0,
    suppress_low_kick: float = 0.25,
    low_kick_quantile: float = 0.15,
    high_kick_quantile: float = 0.75,
    intermediate_size: int | None = None,
) -> dict[str, np.ndarray]:
    """Build per-tensor GGUF importance arrays driven by audited Lohe relative kicks.

    Returns a mapping ``gguf_tensor_name -> float32[n_rows]``.
    """
    spec = report.spec
    kicks = report.head_matrix("rel_write_norm").numpy()  # [L, n_q]
    flat = kicks.reshape(-1)
    q_lo = float(np.quantile(flat, low_kick_quantile)) if flat.size else 0.0
    q_hi = float(np.quantile(flat, high_kick_quantile)) if flat.size else 1.0

    d_ff = int(intermediate_size) if intermediate_size is not None else spec.hidden_size * 4
    imatrix: dict[str, np.ndarray] = {}

    for li in range(spec.num_layers):
        layer_kicks = kicks[li]  # [n_q]
        layer_med = float(np.median(layer_kicks)) if layer_kicks.size else 1.0
        layer_scale = float(np.clip(layer_med / max(float(np.median(flat)), 1e-6), 0.5, 2.0))

        # Per-head importance for Q projection [n_q * head_dim]
        q_imp = np.ones(spec.num_attention_heads * spec.head_dim, dtype=np.float32)
        for hi in range(spec.num_attention_heads):
            hs, he = hi * spec.head_dim, (hi + 1) * spec.head_dim
            val = float(layer_kicks[hi])
            if val <= q_lo:
                q_imp[hs:he] = suppress_low_kick
            elif val >= q_hi:
                q_imp[hs:he] = boost_high_kick
            else:
                q_imp[hs:he] = 1.0

        # Group-max importance for K/V projections [n_kv * head_dim]
        kv_imp = np.ones(spec.num_key_value_heads * spec.head_dim, dtype=np.float32)
        n_g = spec.num_kv_groups
        for gi in range(spec.num_key_value_heads):
            g_max = float(layer_kicks[gi * n_g : (gi + 1) * n_g].max())
            gs, ge = gi * spec.head_dim, (gi + 1) * spec.head_dim
            if g_max <= q_lo:
                kv_imp[gs:ge] = suppress_low_kick
            elif g_max >= q_hi:
                kv_imp[gs:ge] = boost_high_kick

        o_imp = np.full(spec.hidden_size, layer_scale, dtype=np.float32)
        ffn_in = np.full(d_ff, layer_scale, dtype=np.float32)
        ffn_out = np.full(spec.hidden_size, layer_scale, dtype=np.float32)

        prefix = f"blk.{li}"
        imatrix[f"{prefix}.attn_q.weight"] = q_imp
        imatrix[f"{prefix}.attn_k.weight"] = kv_imp
        imatrix[f"{prefix}.attn_v.weight"] = kv_imp
        imatrix[f"{prefix}.attn_output.weight"] = o_imp
        imatrix[f"{prefix}.ffn_gate.weight"] = ffn_in
        imatrix[f"{prefix}.ffn_up.weight"] = ffn_in
        imatrix[f"{prefix}.ffn_down.weight"] = ffn_out

    return imatrix


def write_imatrix(imatrix: dict[str, np.ndarray], output_path: str | Path) -> Path:
    """Serialize importance dictionary to standard ``llama.cpp`` binary imatrix format."""
    path = Path(output_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as f:
        f.write(struct.pack("<i", len(imatrix)))
        for name, values in imatrix.items():
            name_bytes = name.encode("utf-8")
            arr = np.ascontiguousarray(values, dtype=np.float32)
            f.write(struct.pack("<i", len(name_bytes)))
            f.write(name_bytes)
            f.write(struct.pack("<i", int(arr.size)))
            f.write(arr.tobytes())
    return path


def read_imatrix(input_path: str | Path) -> dict[str, np.ndarray]:
    """Read back a binary ``llama.cpp`` imatrix file into ``name -> float32`` arrays."""
    path = Path(input_path)
    out: dict[str, np.ndarray] = {}
    with open(path, "rb") as f:
        (n_entries,) = struct.unpack("<i", f.read(4))
        for _ in range(n_entries):
            (name_len,) = struct.unpack("<i", f.read(4))
            name = f.read(name_len).decode("utf-8")
            (n_vals,) = struct.unpack("<i", f.read(4))
            arr = np.frombuffer(f.read(4 * n_vals), dtype=np.float32).copy()
            out[name] = arr
    return out
