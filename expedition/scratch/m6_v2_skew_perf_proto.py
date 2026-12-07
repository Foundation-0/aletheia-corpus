#!/usr/bin/env python3
"""M6-v2: confirm train/serve feature skew, prototype fast featurization + residual INT8."""
from __future__ import annotations

import json
import math
import operator
import os
import re
import sys
import time
from collections import Counter
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["OMP_NUM_THREADS"] = "4"
HERE = Path(__file__).resolve().parents[1] / "track-s254-aletheia-micromodels" / "m6_harness_oracle"
sys.path.insert(0, str(HERE))
import numpy as np
import torch
import train_harness_oracle as tho
import oracle_infer as oi

torch.set_num_threads(4)
E = tho.EXPORT
manifest, raw, rows, splits = tho.load_corpus()
cfg = json.loads((E / "config.json").read_bytes())
cfg["tfidf_text_window_chars"] = 4096
fp = json.loads((E / "model_fp32.json").read_bytes())
tstate = {k: torch.tensor(v, dtype=torch.float32) for k, v in fp["state"].items()}
din = len(cfg["vocab"]) + len(cfg["cue_mean"])
WORD = oi.WORD_RE


def mk_runtime(state):
    return {"config": cfg, "state": state,
            "vocab_index": {t: i for i, t in enumerate(cfg["vocab"])},
            "ci": [re.compile(p, re.I) for p in cfg["tier0_patterns_ci"]],
            "cs": [re.compile(p) for p in cfg["tier0_patterns_cs"]],
            "ci_all": re.compile("|".join("(?:" + p + ")" for p in cfg["tier0_patterns_ci"]), re.I),
            "cs_all": re.compile("|".join("(?:" + p + ")" for p in cfg["tier0_patterns_cs"])),
            "lanes": tuple(cfg["lanes"]),
            "kw": {k: [re.compile(p, re.I)] for k, p in cfg["b0_keywords"].items()}}


rt_fp = mk_runtime({k: v.tolist() for k, v in tstate.items()})
model = tho.make_model(cfg["promoted_model"], din)
model.load_state_dict(tstate)
model.eval()

print("=== train/serve skew: torch dense_features vs pure-Python sparse_features (val) ===")
worst = 0.0
n_long = 0
for s in ("train", "val"):
    X = torch.from_numpy(tho.dense_features(splits[s], cfg))
    tp = tho.predict(model, X)
    pp = tuple(np.array([oi.predict_sparse(rt_fp, oi.sparse_features(r["text"], rt_fp))[h]
                         for r in splits[s]]) for h in range(4))
    per = [float(np.abs(np.round(a, 6) - np.round(b, 6)).max()) for a, b in zip(tp, pp)]
    agree = float(np.mean([np.round(a, 6).argmax(1) == np.round(b, 6).argmax(1) for a, b in zip(tp, pp)]))
    nl = sum(len(" ".join(r["text"].lower().split())) > 4096 for r in splits[s])
    print(f"  {s}: per-head max|torch-py| = {[round(v,6) for v in per]}  agree={agree:.4f}  n_over_window={nl}/{len(splits[s])}")
    worst = max(worst, max(per))
print(f"  WORST skew = {worst:.6f}  (verdict int8_fp32.max_abs_err = 0.064419)")

# ---------------- optimized featurization prototype ----------------
CHAR_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("c:")}
WORD_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("w:")}
IDF = cfg["idf"]
CUE_MEAN, CUE_STD = cfg["cue_mean"], cfg["cue_std"]
NV = len(cfg["vocab"])
KW = [rt_fp["kw"][l][0] for l in cfg["lanes"]]
WIN = cfg["tfidf_text_window_chars"]


def fast_cues(text, cache):
    words = WORD.findall(text.lower())
    size = max(len(text), 1)
    digits = uppers = alnum = space = 0
    for ch, n in Counter(text).items():
        f = cache.get(ch)
        if f is None:
            f = cache[ch] = (ch.isdigit(), ch.isupper(), ch.isalnum(), ch.isspace())
        digits += n * f[0]
        uppers += n * f[1]
        alnum += n * f[2]
        space += n * f[3]
    return [math.log1p(len(text)), math.log1p(len(words)), math.log1p(text.count("\n") + 1),
            digits / size, uppers / size, (len(text) - alnum - space) / size,
            *[len(p.findall(text)) for p in KW],
            sum(map(len, words)) / max(len(words), 1)]


def fast_features(text, cache):
    normalized = " ".join(text.lower().split())[:WIN]
    counts = Counter(WORD.findall(normalized))
    weighted = {}
    norm_sq = 0.0
    for w, c in counts.items():
        j = WORD_VOCAB.get(w)
        if j is not None:
            v = (1.0 + math.log(c)) * IDF[j]
            weighted[j] = v
            norm_sq += v * v
    grams = Counter()
    for n in (3, 4, 5):
        if len(normalized) >= n:
            grams.update(map("".join, zip(*[normalized[k:] for k in range(n)])))
    for g, c in grams.items():
        j = CHAR_VOCAB.get(g)
        if j is not None:
            v = (1.0 + math.log(c)) * IDF[j]
            weighted[j] = v
            norm_sq += v * v
    if norm_sq:
        inv = 1.0 / math.sqrt(norm_sq)
        for j in weighted:
            weighted[j] *= inv
    cues = fast_cues(text, cache)
    for i, value in enumerate(cues):
        scaled = (value - CUE_MEAN[i]) / CUE_STD[i]
        if scaled:
            weighted[NV + i] = scaled
    return sorted(weighted.items())


def fast_linear_sparse(weight, bias, sparse):
    idx = [i for i, _ in sparse]
    vals = [v for _, v in sparse]
    get = operator.itemgetter(*idx)
    mul = operator.mul
    return [b + sum(map(mul, get(row), vals)) for b, row in zip(bias, weight)]


print("\n=== correctness of fast featurization vs TRAINER tho.sparse_features (val) ===")
cache = {}
worst_f = 0.0
for r in splits["val"]:
    da = tho.sparse_features(r["text"], cfg)
    db = dict(fast_features(r["text"], cache))
    if set(da) != set(db):
        print("  INDEX SET DIFF", len(da), len(db), sorted(set(da) ^ set(db))[:6])
        break
    worst_f = max(worst_f, max(abs(da[k] - db[k]) for k in da))
print(f"  max feature value diff = {worst_f:.3e}")

oi_linear = oi.linear_sparse
oi.linear_sparse = fast_linear_sparse
oi.sparse_features = fast_features
rt_fast = mk_runtime(rt_fp["state"])
rt_fast["char_cache"] = cache
# patch text_cues path: fast_features ignores runtime cues, so wire cache via closure
worst_p = 0.0
for s in ("train", "val"):
    X = torch.from_numpy(tho.dense_features(splits[s], cfg))
    tp = tho.predict(model, X)
    pp = tuple(np.array([oi.predict_sparse(rt_fast, fast_features(r["text"], cache))[h]
                         for r in splits[s]]) for h in range(4))
    per = [float(np.abs(np.round(a, 6) - np.round(b, 6)).max()) for a, b in zip(tp, pp)]
    print(f"  fast {s}: per-head max|torch-py| = {[round(v,6) for v in per]}")

print("\n=== latency: current vs fast (val texts) ===")
texts = [r["text"] for r in splits["val"]]
oi.linear_sparse = oi_linear
import importlib
importlib.reload(oi)
rt_old = mk_runtime({k: v.tolist() for k, v in tstate.items()})
rt_old["config"] = cfg


def bench(fn, label):
    each = []
    for t in texts:
        a = time.perf_counter()
        fn(t)
        each.append((time.perf_counter() - a) * 1000)
    print(f"  {label:22s} p50={np.percentile(each,50):.3f} p90={np.percentile(each,90):.3f} "
          f"p99={np.percentile(each,99):.3f} max={max(each):.3f} mean={np.mean(each):.3f}")


bench(lambda t: oi.predict_sparse(rt_old, oi.sparse_features(t, rt_old)), "current full")
bench(lambda t: oi.sparse_features(t, rt_old), "current features only")
bench(lambda t: fast_features(t, cache), "fast features only")
bench(lambda t: oi.predict_sparse(rt_old, fast_features(t, cache)), "fastfeat+oldlinear")
oi.linear_sparse = fast_linear_sparse
bench(lambda t: oi.predict_sparse(rt_old, fast_features(t, cache)), "fast full")
bench(lambda t: oi.predict_sparse(rt_old, oi.sparse_features(t, rt_old)), "oldfeat+fastlinear")

# ---------------- residual INT8 prototype ----------------
print("\n=== residual INT8 (2-plane) parity prototype ===")


def quant2(state):
    payload = {"qstate": {}, "scales": {}, "shapes": {}, "fp32": {}, "residual": {}}
    for name, value in state.items():
        t = value.detach().float()
        if t.ndim >= 2:
            scale = t.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8) / 127.0
            q = torch.round(t / scale).clamp(-127, 127)
            resid = t - q * scale
            rscale = resid.abs().amax(dim=-1, keepdim=True).clamp(min=1e-12) / 127.0
            rq = torch.round(resid / rscale).clamp(-127, 127).to(torch.int8)
            payload["qstate"][name] = q.to(torch.int8).numpy().tobytes().hex()
            payload["residual"][name] = rq.numpy().tobytes().hex()
            payload["scales"][name] = [scale.squeeze(-1).reshape(-1).tolist(),
                                       rscale.squeeze(-1).reshape(-1).tolist()]
            payload["shapes"][name] = list(t.shape)
        else:
            payload["fp32"][name] = t.tolist()
    return payload


def dequant2(payload):
    st = {}
    for name, hx in payload["qstate"].items():
        shape = payload["shapes"][name]
        q = np.frombuffer(bytes.fromhex(hx), dtype=np.int8).astype(np.float32).reshape(shape)
        rq = np.frombuffer(bytes.fromhex(payload["residual"][name]), dtype=np.int8).astype(np.float32).reshape(shape)
        s1, s2 = payload["scales"][name]
        s1 = np.asarray(s1, np.float32).reshape(shape[:-1] + [1])
        s2 = np.asarray(s2, np.float32).reshape(shape[:-1] + [1])
        st[name] = torch.from_numpy(q * s1 + rq * s2)
    for name, v in payload["fp32"].items():
        st[name] = torch.tensor(v, dtype=torch.float32)
    return st


for label, st in (("1-plane", tho.dequantize(tho.quantize(tstate))), ("2-plane residual", dequant2(quant2(tstate)))):
    m2 = tho.make_model(cfg["promoted_model"], din)
    m2.load_state_dict(st)
    m2.eval()
    line = []
    for s in ("train", "val"):
        X = torch.from_numpy(tho.dense_features(splits[s], cfg))
        a, b = tho.predict(model, X), tho.predict(m2, X)
        per = [float(np.abs(np.round(x, 6) - np.round(y, 6)).max()) for x, y in zip(a, b)]
        ag = float(np.mean([np.round(x, 6).argmax(1) == np.round(y, 6).argmax(1) for x, y in zip(a, b)]))
        line.append(f"{s}: heads={[round(v,6) for v in per]} agree={ag:.4f}")
    print(f"  {label:18s} " + " | ".join(line))
