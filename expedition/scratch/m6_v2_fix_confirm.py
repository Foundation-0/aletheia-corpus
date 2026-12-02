#!/usr/bin/env python3
"""M6-v2: confirm transpose+window fixes give exact parity; profile predict; keyword-count alternatives."""
from __future__ import annotations

import copy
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
model = tho.make_model(cfg["promoted_model"], din)
model.load_state_dict(tstate)
model.eval()

print("=== corpus text lengths (all splits, lengths only) ===")
for s in ("train", "val", "test"):
    L = np.array([len(r["text"]) for r in splits[s]])
    N = np.array([len(" ".join(r["text"].lower().split())) for r in splits[s]])
    print(f"  {s:5s} raw p50={np.percentile(L,50):.0f} p99={np.percentile(L,99):.0f} max={L.max()} | "
          f"norm p50={np.percentile(N,50):.0f} p99={np.percentile(N,99):.0f} max={N.max()}")

row = splits["val"][0]
X = torch.from_numpy(tho.dense_features([row], cfg))
with torch.no_grad():
    h_t = model.proj(X)
    e_t = torch.relu(torch.einsum("bi,eih->beh", h_t, model.W1) + model.b1).square()
h = h_t[0].tolist()
W1, b1 = tstate["W1"].tolist(), tstate["b1"].tolist()
ref = e_t[0].tolist()
W1T = [[list(c) for c in zip(*plane)] for plane in W1]
for label, M in (("as-is [e][out][in]", W1), ("transposed [e][in][out]", W1T)):
    got = [[b1[e][j] + sum(map(operator.mul, M[e][j], h)) for j in range(48)] for e in range(4)]
    print(f"  e1 {label:26s} max|py-torch| = {max(abs(a-b) for A,B in zip(got,ref) for a,b in zip(A,B)):.3e}")


def mk(state):
    return {"config": cfg, "state": state,
            "vocab_index": {t: i for i, t in enumerate(cfg["vocab"])},
            "ci": [], "cs": [], "ci_all": re.compile("(?!)"), "cs_all": re.compile("(?!)"),
            "lanes": tuple(cfg["lanes"]),
            "kw": {k: [re.compile(p, re.I)] for k, p in cfg["b0_keywords"].items()}}


CHAR_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("c:")}
WORD_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("w:")}
IDF, CM, CS = cfg["idf"], cfg["cue_mean"], cfg["cue_std"]
NV = len(cfg["vocab"])
KW = [re.compile(p, re.I) for p in cfg["b0_keywords"].values()]
WIN = 4096
WORD = oi.WORD_RE


def fast_features(text, cache, kwfn):
    normalized = " ".join(text.lower().split())[:WIN]
    weighted = {}
    norm_sq = 0.0
    for w, c in Counter(WORD.findall(normalized)).items():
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
    cues = [math.log1p(len(text)), math.log1p(len(words)), math.log1p(text.count("\n") + 1),
            digits / size, uppers / size, (len(text) - alnum - space) / size,
            *kwfn(text), sum(map(len, words)) / max(len(words), 1)]
    for i, value in enumerate(cues):
        scaled = (value - CM[i]) / CS[i]
        if scaled:
            weighted[NV + i] = scaled
    return sorted(weighted.items())


def kw_separate(text):
    return [len(p.findall(text)) for p in KW]


COMBINED = re.compile("|".join(f"(?P<L{i}>{p})" for i, p in enumerate(cfg["b0_keywords"].values())), re.I)


def kw_combined(text):
    c = [0] * 5
    for m in COMBINED.finditer(text):
        c[int(m.lastgroup[1:])] += 1
    return c


print("\n=== keyword count equality (train+val only) ===")
diff = 0
for s in ("train", "val"):
    for r in splits[s]:
        if kw_separate(r["text"]) != kw_combined(r["text"]):
            diff += 1
print(f"  rows where combined != separate: {diff}/{len(splits['train'])+len(splits['val'])}")

cache = {}
st = {k: v.tolist() for k, v in tstate.items()}
stT = copy.deepcopy(st)
stT.update({n: [[list(c) for c in zip(*p)] for p in stT[n]] for n in ("W1", "W2")})
rt = mk(stT)
oi.linear_sparse = lambda w, b, sp: [bb + sum(map(operator.mul, operator.itemgetter(*[i for i, _ in sp])(row),
                                                     [v for _, v in sp])) for bb, row in zip(b, w)]
print("\n=== FP32 torch vs pure-Python with BOTH fixes ===")
for s in ("train", "val"):
    Xt = torch.from_numpy(tho.dense_features(splits[s], cfg))
    tp = tho.predict(model, Xt)
    pp = tuple(np.array([oi.predict_sparse(rt, fast_features(r["text"], cache, kw_separate))[h_]
                         for r in splits[s]]) for h_ in range(4))
    per = [float(np.abs(np.round(a, 6) - np.round(b, 6)).max()) for a, b in zip(tp, pp)]
    ag = float(np.mean([np.round(a, 6).argmax(1) == np.round(b, 6).argmax(1) for a, b in zip(tp, pp)]))
    print(f"  {s}: per-head max err = {[round(v,8) for v in per]} agree={ag:.4f}")

print("\n=== predict_sparse profile (longest val text) ===")
text = max((r["text"] for r in splits["val"]), key=len)
sp = fast_features(text, cache, kw_separate)


def timeit(fn, n=80):
    a = time.perf_counter()
    for _ in range(n):
        fn()
    return (time.perf_counter() - a) * 1000 / n


print(f"  nnz={len(sp)}")
print(f"  full predict_sparse : {timeit(lambda: oi.predict_sparse(rt, sp)):.3f} ms")
print(f"  fast_features       : {timeit(lambda: fast_features(text, cache, kw_separate)):.3f} ms")
print(f"  fast_features(comb) : {timeit(lambda: fast_features(text, cache, kw_combined)):.3f} ms")
print(f"  kw_separate         : {timeit(lambda: kw_separate(text)):.3f} ms")
print(f"  kw_combined         : {timeit(lambda: kw_combined(text)):.3f} ms")
state = rt["state"]
h = oi.linear_sparse(state["proj.weight"], state["proj.bias"], sp)
print(f"  proj linear_sparse  : {timeit(lambda: oi.linear_sparse(state['proj.weight'], state['proj.bias'], sp)):.3f} ms")


def experts():
    rl = oi.linear_dense(state["router.weight"], state["router_bias"], h)
    scores = [oi.sigmoid(v) for v in rl]
    chosen = sorted(range(4), key=lambda i: scores[i], reverse=True)[:2]
    denom = sum(scores[i] for i in chosen) or 1e-12
    out = {}
    for e in chosen:
        e1 = [state["b1"][e][j] + sum(map(operator.mul, state["W1"][e][j], h)) for j in range(48)]
        a = oi.relu2(e1)
        e2 = [state["b2"][e][j] + sum(map(operator.mul, state["W2"][e][j], a)) for j in range(48)]
        out[e] = oi.rms_norm(e2, state["norm_w"][e])
    return out


print(f"  router+2 experts    : {timeit(experts):.3f} ms")
print(f"  4 head linear_dense : {timeit(lambda: [oi.linear_dense(state[n+'.weight'], state[n+'.bias'], h) for n in ('hl','hh','hb','hd')]):.3f} ms")

print("\n=== end-to-end latency, both fixes, val ===")
for label, kwfn in (("separate", kw_separate), ("combined", kw_combined)):
    each = []
    for r in splits["val"]:
        a = time.perf_counter()
        oi.predict_sparse(rt, fast_features(r["text"], cache, kwfn))
        each.append((time.perf_counter() - a) * 1000)
    print(f"  kw={label:9s} p50={np.percentile(each,50):.3f} p90={np.percentile(each,90):.3f} "
          f"p99={np.percentile(each,99):.3f} max={max(each):.3f}")
