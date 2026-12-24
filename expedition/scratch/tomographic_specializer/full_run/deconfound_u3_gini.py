#!/usr/bin/env python3
"""Deconfound U-3 L19->L20 Gini jump: compute IDENTICAL continuous dequantized rel_frob
on NVFP4 L0, L10, L18, L19 (w2_weight) vs MXFP8 L20, L21, L22, L23 (w2_weight)."""
import json
import struct
import numpy as np

BASE_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors"
POST_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors"

# Exact FP4 E2M1 LUT (16 codes: sign bit 3, exp bits 2:1, mant bit 0)
FP4_LUT = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0,
                    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0], dtype=np.float32)

# Exact OCP FP8 E4M3FN LUT
FP8_LUT = np.zeros(256, dtype=np.float32)
for c in range(256):
    s, e, m = (c >> 7) & 1, (c >> 3) & 0xF, c & 7
    if e == 15 and m == 7:
        v = np.nan
    elif e == 0:
        v = (m / 8.0) * (2.0 ** -6)
    else:
        v = (1.0 + m / 8.0) * (2.0 ** (e - 7))
    FP8_LUT[c] = -v if (s and not np.isnan(v)) else v

def gini(x):
    x = np.sort(np.asarray(x, dtype=np.float64))
    n = len(x)
    return float((2 * np.sum(np.arange(1, n + 1) * x) / (n * np.sum(x))) - (n + 1) / n)

def read_arr(f, data_off, hdr, name):
    info = hdr[name]
    s0, s1 = info["data_offsets"]
    f.seek(data_off + s0)
    dt = np.uint8 if info["dtype"] in ("U8", "F8_E4M3") else np.float32
    return np.frombuffer(f.read(s1 - s0), dtype=dt).reshape(info["shape"])

with open(BASE_ST, "rb") as fb, open(POST_ST, "rb") as fp:
    hlen = struct.unpack("<Q", fb.read(8))[0]
    hdr = json.loads(fb.read(hlen))
    data_off = 8 + hlen
    print("LAYER FMT    DEQ_RF_MEAN  DEQ_GINI  TOP10/BOT10  ORIG_RAW_GINI")
    rep = json.loads(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/TOMOGRAPHY_DISCOVERY_REPORT.json").read())
    conc = rep["scan1_expert_census"]["concentration"]
    for L in [0, 10, 18, 19]:
        wn = f"model.llm.layers.{L}.mlp.experts.w2_weight"
        sn = f"model.llm.layers.{L}.mlp.experts.w2_weight_scale"
        gn = next((k for k in hdr if f"layers.{L}.mlp.experts.w2" in k and ("scale_2" in k or "global" in k or "amax" in k)), None)
        wb = read_arr(fb, data_off, hdr, wn); wp = read_arr(fp, data_off, hdr, wn)
        sb = read_arr(fb, data_off, hdr, sn); sp = read_arr(fp, data_off, hdr, sn)
        gb = read_arr(fb, data_off, hdr, gn) if gn else np.ones(wb.shape[0], dtype=np.float32)
        gp = read_arr(fp, data_off, hdr, gn) if gn else np.ones(wp.shape[0], dtype=np.float32)
        rfs = []
        for e in range(wb.shape[0]):
            # Unpack 2 nibbles per byte -> [2304, 1152], blocks of 16 -> [2304, 72, 16]
            b_lo = FP4_LUT[wb[e] & 0xF]; b_hi = FP4_LUT[(wb[e] >> 4) & 0xF]
            p_lo = FP4_LUT[wp[e] & 0xF]; p_hi = FP4_LUT[(wp[e] >> 4) & 0xF]
            b_f = np.stack([b_lo, b_hi], axis=-1).reshape(wb.shape[1], sb.shape[2], 16)
            p_f = np.stack([p_lo, p_hi], axis=-1).reshape(wp.shape[1], sp.shape[2], 16)
            b_d = b_f * FP8_LUT[sb[e]][..., None] * float(gb[e] if gb.ndim == 1 else gb.flat[0])
            p_d = p_f * FP8_LUT[sp[e]][..., None] * float(gp[e] if gp.ndim == 1 else gp.flat[0])
            nb = float(np.linalg.norm(b_d))
            rfs.append(float(np.linalg.norm(p_d - b_d) / nb) if nb > 0 else 0.0)
        rfs = np.array(rfs)
        s = np.sort(rfs)
        print(f"L{L:2d}   NVFP4  {rfs.mean():.5f}      {gini(rfs):.5f}   {s[-13:].mean()/s[:13].mean():.4f}       {conc[f'layer_{L}']['gini']:.5f}")
    for L in [20, 21, 22, 23]:
        wn = f"model.llm.layers.{L}.mlp.experts.w2_weight"
        sn = f"model.llm.layers.{L}.mlp.experts.w2_weight_scale"
        wb = read_arr(fb, data_off, hdr, wn); wp = read_arr(fp, data_off, hdr, wn)
        sb = read_arr(fb, data_off, hdr, sn); sp = read_arr(fp, data_off, hdr, sn)
        rfs = []
        for e in range(wb.shape[0]):
            b_f = FP8_LUT[wb[e]].reshape(wb.shape[1], sb.shape[2], -1)
            p_f = FP8_LUT[wp[e]].reshape(wp.shape[1], sp.shape[2], -1)
            b_s = np.exp2(sb[e].astype(np.float32) - 127.0)[..., None]
            p_s = np.exp2(sp[e].astype(np.float32) - 127.0)[..., None]
            b_d = b_f * b_s; p_d = p_f * p_s
            nb = float(np.linalg.norm(b_d))
            rfs.append(float(np.linalg.norm(p_d - b_d) / nb) if nb > 0 else 0.0)
        rfs = np.array(rfs)
        s = np.sort(rfs)
        print(f"L{L:2d}   MXFP8  {rfs.mean():.5f}      {gini(rfs):.5f}   {s[-13:].mean()/s[:13].mean():.4f}       {conc[f'layer_{L}']['gini']:.5f}")
