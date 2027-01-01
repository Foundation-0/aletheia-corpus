"""Shared-Carrier Hippocampal Swarm Memory (.phasepkt): Safe Zero-Pickle SHA-256 KV Packet Codec.

Serializes a compressed PhaseAttnCache (uint8 lattice codes, FP16 RMS scales & gauge carriers,
and BF16 sink/recent anchors) into a compact binary `.phasepkt` file with SHA-256 integrity
verification so Agent A can hand 100K+ tokens of working memory to Agent B (running a different
KV-Invariant Skill LoRA) with zero re-prefill and zero pickle code-execution risk.
"""

from __future__ import annotations

import hashlib
import json
import struct
from pathlib import Path
from typing import Any

import numpy as np
import torch

from phase_attn.cache import PRESETS, PhaseAttnCache, PhaseAttnConfig
from phase_attn.gauge import LayerGaugeFrame, PackedKeyBlock, PackedValueBlock

PACKET_MAGIC = b"PHPKT001"

_DTYPE_TO_TAG: dict[torch.dtype, str] = {
    torch.uint8: "uint8",
    torch.int32: "int32",
    torch.float16: "float16",
    torch.float32: "float32",
    torch.bfloat16: "bfloat16",
}


def _tensor_to_bytes(t: torch.Tensor) -> tuple[str, list[int], bytes]:
    cpu = t.detach().cpu().contiguous()
    if cpu.dtype == torch.bfloat16:
        raw = cpu.view(torch.uint16).numpy().astype("<u2", copy=False).tobytes()
        return "bfloat16", list(cpu.shape), raw
    if cpu.dtype == torch.float16:
        raw = cpu.numpy().astype("<f2", copy=False).tobytes()
        return "float16", list(cpu.shape), raw
    if cpu.dtype == torch.float32:
        raw = cpu.numpy().astype("<f4", copy=False).tobytes()
        return "float32", list(cpu.shape), raw
    if cpu.dtype == torch.int32:
        raw = cpu.numpy().astype("<i4", copy=False).tobytes()
        return "int32", list(cpu.shape), raw
    if cpu.dtype == torch.uint8:
        raw = cpu.numpy().astype("u1", copy=False).tobytes()
        return "uint8", list(cpu.shape), raw
    raise TypeError(f"Unsupported PhasePacket tensor dtype: {cpu.dtype}")


def _bytes_to_tensor(tag: str, shape: list[int], buf: memoryview, device: str | torch.device) -> torch.Tensor:
    if tag == "bfloat16":
        arr = np.frombuffer(buf, dtype="<u2").copy()
        t = torch.from_numpy(arr).view(torch.bfloat16).reshape(shape)
    elif tag == "float16":
        arr = np.frombuffer(buf, dtype="<f2").copy()
        t = torch.from_numpy(arr).reshape(shape)
    elif tag == "float32":
        arr = np.frombuffer(buf, dtype="<f4").copy()
        t = torch.from_numpy(arr).reshape(shape)
    elif tag == "int32":
        arr = np.frombuffer(buf, dtype="<i4").copy()
        t = torch.from_numpy(arr).reshape(shape)
    elif tag == "uint8":
        arr = np.frombuffer(buf, dtype="u1").copy()
        t = torch.from_numpy(arr).reshape(shape)
    else:
        raise ValueError(f"Unsupported PhasePacket dtype tag: {tag}")
    return t.to(device=device)


def save_phase_packet(
    cache: PhaseAttnCache,
    path: str | Path,
    metadata: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Serialize a PhaseAttnCache to a safe, SHA-256-verified `.phasepkt` binary file."""
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)

    blob = bytearray()
    manifest: list[dict[str, Any]] = []

    def add_tensor(name: str, tensor: torch.Tensor | None) -> None:
        if tensor is None:
            return
        tag, shape, raw = _tensor_to_bytes(tensor)
        offset = len(blob)
        blob.extend(raw)
        manifest.append({"name": name, "dtype": tag, "shape": shape, "offset": offset, "nbytes": len(raw)})

    layer_meta: list[dict[str, Any]] = []
    for li, st in enumerate(cache._layers):
        add_tensor(f"L{li}.inv_freq", st.inv_freq)
        add_tensor(f"L{li}.wo_norm", st.wo_norm)
        add_tensor(f"L{li}.sink_k", st.sink_k)
        add_tensor(f"L{li}.sink_v", st.sink_v)
        add_tensor(f"L{li}.recent_k", st.recent_k)
        add_tensor(f"L{li}.recent_v", st.recent_v)
        has_gauge = st.gauge is not None
        if st.gauge is not None:
            add_tensor(f"L{li}.mu_k", st.gauge.mu_k)
            add_tensor(f"L{li}.w_k", st.gauge.w_k)
            add_tensor(f"L{li}.mu_v", st.gauge.mu_v)
        blocks_meta = []
        for bi, (pk, pv) in enumerate(zip(st.packed_k, st.packed_v)):
            add_tensor(f"L{li}.B{bi}.k_packed", pk.packed)
            add_tensor(f"L{li}.B{bi}.k_rms", pk.rms)
            add_tensor(f"L{li}.B{bi}.k_pos", pk.positions)
            add_tensor(f"L{li}.B{bi}.v_packed", pv.packed)
            add_tensor(f"L{li}.B{bi}.v_rms", pv.rms)
            blocks_meta.append({"k_n_blocks": pk.n_blocks, "v_n_blocks": pv.n_blocks})
        layer_meta.append({
            "seq_len": st.seq_len,
            "dtype": _DTYPE_TO_TAG.get(st.dtype, "bfloat16"),
            "has_gauge": has_gauge,
            "blocks": blocks_meta,
        })

    payload_sha256 = hashlib.sha256(blob).hexdigest()
    header = {
        "format": "phasepkt.v1",
        "config": {
            "preset": cache.config.preset,
            "key_codebook": cache.config.key_codebook,
            "value_codebook": cache.config.value_codebook,
            "sink_tokens": cache.config.sink_tokens,
            "recent_window": cache.config.recent_window,
            "rope_style": cache.config.rope_style,
            "waterfill_alpha": cache.config.waterfill_alpha,
        },
        "num_layers": len(cache._layers),
        "seq_len": cache.get_seq_length(0),
        "layers": layer_meta,
        "manifest": manifest,
        "payload_sha256": payload_sha256,
        "metadata": metadata or {},
    }
    header_bytes = json.dumps(header, sort_keys=True, separators=(",", ":")).encode("utf-8")

    with open(out_path, "wb") as f:
        f.write(PACKET_MAGIC)
        f.write(struct.pack("<I", len(header_bytes)))
        f.write(header_bytes)
        f.write(blob)

    file_bytes = out_path.stat().st_size
    bf16_bytes = cache.bf16_equivalent_nbytes()
    return {
        "path": str(out_path),
        "file_bytes": file_bytes,
        "bf16_bytes": bf16_bytes,
        "wire_compression_ratio": round(bf16_bytes / max(1, file_bytes), 3),
        "seq_len": cache.get_seq_length(0),
        "num_layers": len(cache._layers),
        "payload_sha256": payload_sha256,
    }


def load_phase_packet(
    path: str | Path,
    device: str | torch.device = "cpu",
    verify_sha256: bool = True,
) -> tuple[PhaseAttnCache, dict[str, Any]]:
    """Load and cryptographically verify a `.phasepkt` compressed KV cache onto target device."""
    raw = Path(path).read_bytes()
    if len(raw) < 12 or raw[:8] != PACKET_MAGIC:
        raise ValueError(f"Invalid PhasePacket magic header in {path}")
    hdr_len = struct.unpack_from("<I", raw, 8)[0]
    hdr_end = 12 + hdr_len
    if hdr_end > len(raw):
        raise ValueError(f"Truncated PhasePacket header in {path}")

    header = json.loads(raw[12:hdr_end].decode("utf-8"))
    payload_mv = memoryview(raw)[hdr_end:]
    actual_sha = hashlib.sha256(payload_mv).hexdigest()
    claimed_sha = str(header.get("payload_sha256", ""))
    if verify_sha256 and actual_sha != claimed_sha:
        raise ValueError(f"PhasePacket SHA-256 mismatch! claimed={claimed_sha} actual={actual_sha}")

    tensors: dict[str, torch.Tensor] = {}
    for entry in header["manifest"]:
        off = int(entry["offset"])
        nb = int(entry["nbytes"])
        tensors[entry["name"]] = _bytes_to_tensor(entry["dtype"], entry["shape"], payload_mv[off : off + nb], device)

    c = header["config"]
    cfg = PhaseAttnConfig(
        preset=c["preset"],
        key_codebook=c["key_codebook"],
        value_codebook=c["value_codebook"],
        sink_tokens=int(c["sink_tokens"]),
        recent_window=int(c["recent_window"]),
        rope_style=c["rope_style"],
        waterfill_alpha=float(c["waterfill_alpha"]),
    )
    num_layers = int(header["num_layers"])
    inv_freq = tensors["L0.inv_freq"]
    wo_norms = [tensors[f"L{li}.wo_norm"] for li in range(num_layers)]
    cache = PhaseAttnCache(num_layers=num_layers, inv_freq=inv_freq, wo_norms=wo_norms, config=cfg)

    tag_to_dtype = {v: k for k, v in _DTYPE_TO_TAG.items()}
    for li, lm in enumerate(header["layers"]):
        st = cache._layers[li]
        st.seq_len = int(lm["seq_len"])
        st.dtype = tag_to_dtype.get(lm["dtype"], torch.bfloat16)
        st.sink_k = tensors.get(f"L{li}.sink_k")
        st.sink_v = tensors.get(f"L{li}.sink_v")
        st.recent_k = tensors.get(f"L{li}.recent_k")
        st.recent_v = tensors.get(f"L{li}.recent_v")
        if lm["has_gauge"]:
            st.gauge = LayerGaugeFrame(
                mu_k=tensors[f"L{li}.mu_k"],
                w_k=tensors[f"L{li}.w_k"],
                mu_v=tensors[f"L{li}.mu_v"],
            )
        for bi, bm in enumerate(lm["blocks"]):
            st.packed_k.append(
                PackedKeyBlock(
                    packed=tensors[f"L{li}.B{bi}.k_packed"],
                    rms=tensors[f"L{li}.B{bi}.k_rms"],
                    positions=tensors[f"L{li}.B{bi}.k_pos"],
                    n_blocks=int(bm["k_n_blocks"]),
                )
            )
            st.packed_v.append(
                PackedValueBlock(
                    packed=tensors[f"L{li}.B{bi}.v_packed"],
                    rms=tensors[f"L{li}.B{bi}.v_rms"],
                    n_blocks=int(bm["v_n_blocks"]),
                )
            )

    info = {
        "format": header["format"],
        "payload_sha256": actual_sha,
        "seq_len": int(header["seq_len"]),
        "num_layers": num_layers,
        "metadata": header.get("metadata", {}),
    }
    return cache, info
