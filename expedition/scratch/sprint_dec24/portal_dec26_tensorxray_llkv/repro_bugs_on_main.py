#!/usr/bin/env python3
"""Empirical repro of suspected tensor-xray bugs against UNMODIFIED upstream main.

Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B repro_bugs_on_main.py
(the script inserts <clone>/src into sys.path itself)
"""
import json
import struct
import sys
import tempfile
from pathlib import Path

import numpy as np

CLONE = Path(__file__).resolve().parent / "tensor_xray_pr_work"
sys.path.insert(0, str(CLONE / "src"))

from tensor_xray import safetensors_xray as S  # noqa: E402


def write_st(path: Path, tensors: dict) -> None:
    """tensors: name -> (dtype_str, shape, raw_bytes)."""
    header, blobs, off = {}, [], 0
    for name, (dt, shape, raw) in tensors.items():
        header[name] = {"dtype": dt, "shape": list(shape), "data_offsets": [off, off + len(raw)]}
        blobs.append(raw)
        off += len(raw)
    hb = json.dumps(header, separators=(",", ":")).encode()
    path.write_bytes(struct.pack("<Q", len(hb)) + hb + b"".join(blobs))


def read_header(path: Path):
    with path.open("rb") as f:
        hlen = struct.unpack("<Q", f.read(8))[0]
        hdr = json.loads(f.read(hlen).decode())
    return 8 + hlen, hdr


print("=== upstream main HEAD:", end=" ")
import subprocess  # noqa: E402
print(subprocess.run(["git", "-C", str(CLONE), "rev-parse", "--short", "HEAD"],
                     capture_output=True, text=True).stdout.strip())

# ---------------------------------------------------------------- Bug A
print("\n--- Bug A: E4M3FN_LUT NameError in local FP8 decode (no scale tensor) ---")
codes = np.full((4, 4), 0x38, dtype=np.uint8)  # E4M3FN 0x38 == 1.0
with tempfile.TemporaryDirectory() as td:
    p = Path(td) / "m.safetensors"
    write_st(p, {"model.layers.0.self_attn.o_proj.weight": ("F8_E4M3", [4, 4], codes.tobytes())})
    dstart, hdr = read_header(p)
    try:
        S._decode_local_safetensors_tensor(str(p), dstart, hdr,
                                           "model.layers.0.self_attn.o_proj.weight")
        print("Bug A: NO NameError (unexpected)")
    except NameError as e:
        print(f"Bug A CONFIRMED: NameError: {e}")
    # via public inspect path (exception swallowed into error record)
    rep = S.inspect_safetensors_source(str(p), compute_svd=False)
    errs = [a for a in rep.get("anchor_samples", []) if "error" in a]
    print(f"Bug A via inspect_safetensors_source: {len(errs)} anchor error record(s): "
          f"{errs[0]['error'] if errs else 'none'}")

# ---------------------------------------------------------------- Bug B
print("\n--- Bug B: FP8 scale key mismatch (.scale vs _scale_inv) ---")
# Remote path (decode_safetensors_tensor) with stream_tensor_raw monkeypatched offline.
# Checkpoint uses the '<name>_scale_inv' convention (scale key includes '.weight').
scales_u8 = np.full((1, 1), 128, dtype=np.uint8)  # UE8M0 128 == 2.0
remote_bytes = {
    "model.layers.0.self_attn.o_proj.weight": codes.tobytes(),
    "model.layers.0.self_attn.o_proj.weight_scale_inv": scales_u8.tobytes(),
}
hdr_remote = {
    "model.layers.0.self_attn.o_proj.weight": {"dtype": "F8_E4M3", "shape": [4, 4]},
    "model.layers.0.self_attn.o_proj.weight_scale_inv": {"dtype": "F8_E8M0", "shape": [1, 1]},
}
orig_stream = S.stream_tensor_raw
S.stream_tensor_raw = lambda repo, rev, shard, data_start, meta: remote_bytes[
    [k for k, v in hdr_remote.items() if v is meta][0]]
try:
    arr, extra = S.decode_safetensors_tensor(
        "org/repo", "main", "shard.safetensors", 0, hdr_remote,
        "model.layers.0.self_attn.o_proj.weight")
    print(f"Bug B remote path with _scale_inv convention: scale_tensor={extra.get('scale_tensor')!r} "
          f"decoded[0,0]={arr[0,0]!r} (expected 2.0 = 1.0 code * 2.0 scale)")
    print("Bug B CONFIRMED (remote misses _scale_inv, decodes unscaled)"
          if arr[0, 0] != 2.0 else "Bug B remote: scale applied (unexpected)")
finally:
    S.stream_tensor_raw = orig_stream

# Local path with the '.scale' convention (stem.scale, no '.weight' in key).
with tempfile.TemporaryDirectory() as td:
    p = Path(td) / "m.safetensors"
    write_st(p, {
        "model.layers.0.self_attn.o_proj.weight": ("F8_E4M3", [4, 4], codes.tobytes()),
        "model.layers.0.self_attn.o_proj.scale": ("F8_E8M0", [1, 1], scales_u8.tobytes()),
    })
    dstart, hdr = read_header(p)
    try:
        arr, meta = S._decode_local_safetensors_tensor(
            str(p), dstart, hdr, "model.layers.0.self_attn.o_proj.weight")
        print(f"Bug B local path with .scale convention: decoded[0,0]={arr[0,0]!r} (expected 2.0)")
    except NameError as e:
        print(f"Bug B local path with .scale convention: NameError (Bug A masks it): {e}")

# Local path with '_scale_inv' convention works on main (control).
with tempfile.TemporaryDirectory() as td:
    p = Path(td) / "m.safetensors"
    write_st(p, {
        "model.layers.0.self_attn.o_proj.weight": ("F8_E4M3", [4, 4], codes.tobytes()),
        "model.layers.0.self_attn.o_proj.weight_scale_inv": ("F8_E8M0", [1, 1], scales_u8.tobytes()),
    })
    dstart, hdr = read_header(p)
    arr, meta = S._decode_local_safetensors_tensor(
        str(p), dstart, hdr, "model.layers.0.self_attn.o_proj.weight")
    print(f"Bug B control (local, _scale_inv present): decoded[0,0]={arr[0,0]!r} (expected 2.0)")

# ---------------------------------------------------------------- Bug C
print("\n--- Bug C: BBP metrics computed on 5-decimal-rounded top_svals ---")
rng = np.random.default_rng(7)
for sigma1 in (1.0, 1e-2, 1e-3):
    d = 64
    u = rng.normal(size=d); u /= np.linalg.norm(u)
    v = rng.normal(size=d); v /= np.linalg.norm(v)
    delta = np.outer(u, v).astype(np.float32) * np.float32(sigma1)  # exact rank-1
    svd = S.svd_spectrum_summary(delta)
    bbp = S.compute_bbp_spike_metrics(svd)
    # exact reference: full float64 spectrum, unrounded
    x = delta.astype(np.float64)
    ev = np.linalg.eigvalsh(x @ x.T)[::-1]
    ev = np.maximum(ev, 0.0)
    s = np.sqrt(ev)
    s_pos = s[s > 0]
    exact_s1s2 = float(s_pos[0] / s_pos[1]) if len(s_pos) > 1 else float("inf")
    exact_top1 = float(ev[0] / ev.sum())
    print(f"sigma1={sigma1:g}: rounded top_svals={svd['top_svals'][:4]}")
    print(f"  main:  s1_over_s2={bbp['s1_over_s2']} s1_over_bulk={bbp['s1_over_bulk']} "
          f"spike_detected={bbp['spike_detected']}")
    print(f"  exact: s1_over_s2={exact_s1s2:.6g} top1_energy={exact_top1:.6g} "
          f"-> should spike: {exact_top1 >= 0.01 and exact_s1s2 >= 2.2}")
