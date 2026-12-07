#!/usr/bin/env python3
"""M6-v2: isolate the forward-math mismatch (expert einsum layout) + featurization micro-bench."""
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
model = tho.make_model(cfg["promoted_model"], din)
model.load_state_dict(tstate)
model.eval()

# --- single-row torch vs python, with and without transposed expert planes ---
row = splits["val"][0]
X = torch.from_numpy(tho.dense_features([row], cfg))
with torch.no_grad():
    h_t = model.proj(X)
    e_t = torch.relu(torch.einsum("bi,eih->beh", h_t, model.W1) + model.b1).square()
    e2_t = torch.einsum("beh,eho->beo", e_t, model.W2) + model.b2
h = h_t[0].tolist()
W1 = tstate["W1"].tolist()
b1 = tstate["b1"].tolist()
as_is = [[b1[e][j] + sum(map(operator.mul, W1[e][j], h)) for j in range(48)] for e in range(4)]
W1T = [[list(c) for c in zip(*plane)] for plane in W1]
transposed = [[b1[e][j] + sum(map(operator.mul, W1T[e][j], h)) for j in range(48)] for e in range(4)]
ref = torch.relu(e_t[0]).square().tolist()
print("expert e1 max|python_as_is - torch|   =", round(max(abs(a - b) for A, B in zip(as_is, ref) for a, b in zip(A, B)), 8))
print("expert e1 max|python_transposed - torch| =", round(max(abs(a - b) for A, B in zip(transposed, ref) for a, b in zip(A, B)), 8))


def mk(state):
    return {"config": cfg, "state": state,
            "vocab_index": {t: i for i, t in enumerate(cfg["vocab"])},
            "ci": [], "cs": [], "ci_all": re.compile("(?!)"), "cs_all": re.compile("(?!)"),
            "lanes": tuple(cfg["lanes"]),
            "kw": {k: [re.compile(p, re.I)] for k, p in cfg["b0_keywords"].items()}}


st = {k: v.tolist() for k, v in tstate.items()}
for label, mutate in (("as-is", lambda s: None),
                      ("W1/W2 transposed", lambda s: s.update(
                          {n: [[list(c) for c in zip(*p)] for p in s[n]] for n in ("W1", "W2")}))):
    import copy
    s2 = copy.deepcopy(st)
    mutate(s2)
    rt = mk(s2)
    per = []
    for split in ("train", "val"):
        Xt = torch.from_numpy(tho.dense_features(splits[split], cfg))
        tp = tho.predict(model, Xt)
        pp = tuple(np.array([oi.predict_sparse(rt, oi.sparse_features(r["text"], rt))[h_]
                             for r in splits[split]]) for h_ in range(4))
        per.append((split, [round(float(np.abs(np.round(a, 6) - np.round(b, 6)).max()), 6)
                            for a, b in zip(tp, pp)],
                    round(float(np.mean([np.round(a, 6).argmax(1) == np.round(b, 6).argmax(1)
                                         for a, b in zip(tp, pp)])), 4)))
    print(f"  {label:18s} {per}")

# --- featurization micro-bench on the longest val text ---
text = max((r["text"] for r in splits["val"]), key=len)
norm = " ".join(text.lower().split())[:4096]
CHAR_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("c:")}
WORD_VOCAB = {t[2:]: i for i, t in enumerate(cfg["vocab"]) if t.startswith("w:")}
print(f"\nlongest val text len={len(text)} norm={len(norm)} char_vocab={len(CHAR_VOCAB)} word_vocab={len(WORD_VOCAB)}")


def timeit(fn, n=60):
    a = time.perf_counter()
    for _ in range(n):
        fn()
    return (time.perf_counter() - a) * 1000 / n


def zip_grams():
    g = Counter()
    for n in (3, 4, 5):
        g.update(map("".join, zip(*[norm[k:] for k in range(n)])))
    return g


def count_grams():
    return {t: norm.count(t) for t in CHAR_VOCAB}


def loop_grams():
    d = {}
    for n in (3, 4, 5):
        for i in range(len(norm) - n + 1):
            t = norm[i:i + n]
            if t in CHAR_VOCAB:
                d[t] = d.get(t, 0) + 1
    return d


print(f"  zip/map/Counter grams : {timeit(zip_grams):.3f} ms")
print(f"  str.count per term    : {timeit(count_grams):.3f} ms")
print(f"  python loop grams     : {timeit(loop_grams):.3f} ms")
print(f"  lower/split/join      : {timeit(lambda: ' '.join(text.lower().split())[:4096]):.3f} ms")
print(f"  word findall+Counter  : {timeit(lambda: Counter(oi.WORD_RE.findall(norm))):.3f} ms")
print(f"  Counter(text)         : {timeit(lambda: Counter(text)):.3f} ms")
print(f"  5x keyword findall    : {timeit(lambda: [len(re.compile(p, re.I).findall(text)) for p in cfg['b0_keywords'].values()]):.3f} ms")
kw = [re.compile(p, re.I) for p in cfg["b0_keywords"].values()]
print(f"  5x keyword precompiled: {timeit(lambda: [len(p.findall(text)) for p in kw]):.3f} ms")
print(f"  char loop cues (orig) : {timeit(lambda: [sum(ch.isdigit() for ch in text), sum(ch.isupper() for ch in text)]):.3f} ms")
