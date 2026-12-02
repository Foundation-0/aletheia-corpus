#!/usr/bin/env python3
"""M6-v2 diagnostics: per-tensor INT8 error ablation + latency profile (train/val only)."""
from __future__ import annotations

import io
import json
import os
import sys
import time
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
HERE = Path(__file__).resolve().parents[1] / "track-s254-aletheia-micromodels" / "m6_harness_oracle"
sys.path.insert(0, str(HERE))
import numpy as np
import torch
import train_harness_oracle as tho
import oracle_infer as oi

torch.set_num_threads(4)
EXPORT = tho.EXPORT

manifest, raw, rows, splits = tho.load_corpus()
cfg = json.loads((EXPORT / "config.json").read_bytes())
fp = json.loads((EXPORT / "model_fp32.json").read_bytes())
state = {k: torch.tensor(v, dtype=torch.float32) for k, v in fp["state"].items()}
din = len(cfg["vocab"]) + len(cfg["cue_mean"])

for s in ("train", "val"):
    lens = np.array([len(r["text"]) for r in splits[s]])
    print(f"[len:{s}] n={len(lens)} p50={np.percentile(lens,50):.0f} p90={np.percentile(lens,90):.0f} "
          f"p99={np.percentile(lens,99):.0f} max={lens.max()}")

feat = {s: tho.dense_features(part, cfg) for s, part in splits.items() if s != "test"}
xs = {s: torch.from_numpy(a) for s, a in feat.items()}
ys = {s: tho.label_arrays(part) for s, part in splits.items() if s != "test"}


def probs_of(st):
    m = tho.make_model(cfg["promoted_model"], din)
    m.load_state_dict(st)
    m.eval()
    return {s: tho.predict(m, x) for s, x in xs.items()}


base = probs_of(state)


def err(st):
    p = probs_of(st)
    out = {}
    for s in p:
        per = [float(np.abs(np.round(a, 6) - np.round(b, 6)).max()) for a, b in zip(base[s], p[s])]
        agree = float(np.mean([np.round(a, 6).argmax(1) == np.round(b, 6).argmax(1)
                               for a, b in zip(base[s], p[s])]))
        out[s] = {"heads": [round(v, 6) for v in per], "agree": round(agree, 4),
                  "lane_f1": round(tho.macro_for(ys[s][0].numpy(), p[s][0], 5), 4)}
    return out


print("\n[baseline lane_f1]", {s: round(tho.macro_for(ys[s][0].numpy(), base[s][0], 5), 4) for s in base})
full = tho.dequantize(tho.quantize(state))
print("[FULL per-row INT8]", json.dumps(err(full), sort_keys=True))

print("\n[per-tensor ablation on val]")
report = []
for name in state:
    t = state[name]
    if t.ndim < 2:
        continue
    st = {k: v.clone() for k, v in state.items()}
    st[name] = tho.dequantize(tho.quantize({name: t}))[name]
    e = err(st)["val"]
    rel = float((st[name] - t).abs().max() / t.abs().max().clamp(min=1e-9))
    report.append((max(e["heads"]), name, list(t.shape), e, rel))
for _, name, shape, e, rel in sorted(report, reverse=True):
    print(f"  {name:16s} {str(shape):16s} rel_w={rel:.5f} heads={e['heads']} "
          f"agree={e['agree']} lane_f1={e['lane_f1']}")

runtime, _, _, _ = oi.load_verified(EXPORT)
texts = [r["text"] for r in splits["val"]]
t_feat = t_pred = 0.0
each = []
for text in texts:
    a = time.perf_counter()
    sp = oi.sparse_features(text, runtime)
    b = time.perf_counter()
    oi.predict_sparse(runtime, sp)
    c = time.perf_counter()
    t_feat += b - a
    t_pred += c - b
    each.append((c - a) * 1000)
print(f"\n[latency val] n={len(texts)} feat_ms={t_feat*1000/len(texts):.3f} "
      f"pred_ms={t_pred*1000/len(texts):.3f} p50={np.percentile(each,50):.3f} "
      f"p99={np.percentile(each,99):.3f} max={max(each):.3f}")
nnz = [len(oi.sparse_features(t, runtime)) for t in texts]
print(f"[nnz] p50={np.percentile(nnz,50):.0f} p99={np.percentile(nnz,99):.0f} max={max(nnz)}")

text = max(texts, key=len)
import cProfile
import pstats
pr = cProfile.Profile()
pr.enable()
for _ in range(20):
    oi.predict_sparse(runtime, oi.sparse_features(text, runtime))
pr.disable()
s = io.StringIO()
pstats.Stats(pr, stream=s).sort_stats("tottime").print_stats(14)
print("\n[profile longest val text]\n" + s.getvalue())
