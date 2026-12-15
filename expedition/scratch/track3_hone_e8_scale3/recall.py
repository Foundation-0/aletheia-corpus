"""Paired four-skill operator experiment, not language-model perplexity."""
import json
import math
import os
import runpy
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np


oracle = runpy.run_path(str(Path(__file__).with_name("oracle.py")))
check = oracle["check"]
TGRID = (2048, 4096, 8192, 16384)
SEEDS = (17, 61, 103, 149, 211, 313)
EYE = np.eye(8, dtype=np.float32)


def features(rng, book):
    w = rng.integers(-2048, 2049, size=(4, 8, 8))
    keys = rng.normal(size=(4, 8, 8))
    _, _, codes = oracle["encode"](w, 1024)
    ew = book[codes].reshape(4, 8, 8)*.5
    # Fit ternary scale on the very same source weights, pack five trits/byte;
    # grant this smaller-payload arm equal allocated model bytes by zero padding.
    s = min(range(512, 2049, 32), key=lambda s: oracle["errors"](w, s, "ternary"))
    digits = ((w > s/2).astype(int) - (w < -s/2) + 1).ravel()
    pow3 = 3**np.arange(5)
    packed = np.zeros(codes.nbytes, dtype=np.uint8)
    data = np.pad(digits, (0, -len(digits) % 5)).reshape(-1, 5) @ pow3
    packed[:len(data)] = data
    tw = ((packed[:, None]//pow3 % 3).ravel()[:w.size].reshape(w.shape)-1)*(s/1024)
    check(codes.nbytes == packed.nbytes == 64, "weight budget")
    def project(weight):
        k = (keys @ weight.transpose(0, 2, 1)).astype(np.float32)
        return k / np.linalg.norm(k, axis=-1, keepdims=True)
    return project(ew), project(tw)


def attention(k, v, q):
    logw = (k @ q)*16
    weight = np.exp(logw-logw.max())
    return np.bincount(v, weights=weight, minlength=8)/weight.sum()


class Heavy:
    """Causal H2O-style cumulative attention + protected recent half; oldest-first ties."""
    def __init__(self):
        self.buf = bytearray(512)
        self.cap = 13
        self.k = np.frombuffer(self.buf, np.float32, 104).reshape(13, 8)
        self.mass = np.frombuffer(self.buf, np.float32, 13, 416)
        self.v = np.frombuffer(self.buf, np.uint8, 13, 468)

    def add(self, k, v):
        n = self.buf[-1]
        if n:
            logits = (self.k[:n] @ k)*16
            att = np.exp(logits-logits.max())
            self.mass[:n] += att/att.sum()
        if n == self.cap:
            j = int(self.mass[:n-self.cap//2].argmin())
            for a in (self.k, self.v, self.mass):
                a[j:n-1] = a[j+1:n]
            n -= 1
        self.k[n], self.v[n], self.mass[n] = k, v, 0
        self.buf[-1] = n+1


class Window:
    def __init__(self):
        self.buf = bytearray(512)
        self.k = np.frombuffer(self.buf, np.float32, 120).reshape(15, 8)
        self.v = np.frombuffer(self.buf, np.uint8, 15, 480)

    def add(self, key, val):
        j = self.buf[-1]
        self.k[j], self.v[j] = key, val
        self.buf[-1] = (j+1) % 15


def update(P, M, k, v):
    # Hone WoodburyContextCompiler.compile_incremental_woodbury, rank <= 4.
    kp = k @ P
    P -= (P @ k.T) @ np.linalg.solve(np.eye(len(k), dtype=np.float32) + kp @ k.T, kp)
    M += EYE[v].T @ k


def trial(seed, book, result):
    rng = np.random.default_rng(seed)
    e, tr = features(rng, book)
    label = np.stack([rng.permutation(8) for _ in range(4)]).astype(np.uint8)
    # One occurrence of each of four early target keys, then four unrelated hot
    # distractor keys (consistent labels). Queries withheld until each prefix ends.
    stream = rng.integers(4, 8, size=(TGRID[-1]//4, 4))
    for i in range(4):
        stream[:8, i] = rng.permutation(8)
    # Permute only singleton needles: each scrambled query still targets an
    # equally old, equally frequent address in the same skill (fixed points allowed).
    shuffled = np.stack([np.r_[rng.permutation(4), np.arange(4, 8)] for _ in range(4)])
    p = np.tile(EYE*4, (2, 4, 1, 1))
    m = np.zeros_like(p)
    heavy = [Heavy() for _ in range(4)]
    window = [Window() for _ in range(4)]
    begin = 0
    for T in TGRID:
        n = T//4
        for d in range(4):
            idx = stream[begin:n, d]
            y = label[d, idx]
            for key, val in zip(e[d, idx], y):
                heavy[d].add(key, val)
                window[d].add(key, val)
            for a, keys in enumerate((e, tr)):
                z = keys[d, idx]
                for j in range(0, len(z), 4):
                    update(p[a, d], m[a, d], z[j:j+4], y[j:j+4])
        begin = n
        out = result[T]
        w = m @ p
        # Each learned skill occupies one disjoint 8-D address subspace of R^32;
        # explicitly compose four additive dense patches and unload in reverse.
        patches = np.zeros((4, 8, 32), np.float32)
        for d in range(4):
            patches[d, :, 8*d:8*d+8] = w[0, d]
        W = sum(patches)
        overlap = w[0].sum(axis=0)
        base = W.copy()
        for patch in reversed(patches):
            base -= patch
        out["unload_max"] = max(out["unload_max"], float(abs(base).max()))
        for d in range(4):
            idx = stream[:n, d]
            K, V = e[d, idx], label[d, idx]
            # Independent ridge normal-equation reference in binary64.
            kd = K.astype(np.float64)
            direct = np.linalg.solve(kd.T @ kd + .25*np.eye(8), kd.T @ EYE[V]).T
            out["max_vs_direct"] = max(out["max_vs_direct"], float(abs(direct-w[0, d]).max()))
            h = heavy[d]
            # Equal persistent numeric arena (512 B per skill): 15x33 B
            # window vs 13x37 B H2O vs two FP32 8x8 matrices. Remainder slack.
            win_k, win_v = window[d].k, window[d].v
            order = (np.arange(15) + window[d].buf[-1]) % 15
            check(np.array_equal(win_k[order], K[-15:]) and np.array_equal(win_v[order], V[-15:]),
                  "sliding window diverged from suffix")
            check(win_k.nbytes+win_v.nbytes == 495 and
                  h.k.nbytes+h.v.nbytes+h.mass.nbytes == 481, "KV allocation")
            def query(i, timed=False):
                q = e[d, i]
                lifted = np.zeros(32, np.float32)
                lifted[d*8:d*8+8] = q
                methods = {
                    "e8": lambda: W @ lifted,
                    "solo": lambda: w[0, d] @ q,
                    "naive_sum": lambda: overlap @ q,
                    "ternary": lambda: w[1, d] @ tr[d, i],
                    "window": lambda: attention(win_k, win_v, q),
                    "h2o": lambda: attention(h.k, h.v, q),
                    "full": lambda: attention(K, V, q),
                    "shuffled": lambda: w[0, d] @ e[d, shuffled[d, i]],
                }
                seen = {}
                for a, fn in methods.items():
                    if timed:
                        t0 = time.perf_counter_ns()
                        for _ in range(12):
                            fn()
                        out["us"][a].append((time.perf_counter_ns()-t0)/12000)
                    score = fn()
                    seen[a] = score
                    group = "needle" if i < 4 else "distractor"
                    out[group][a] = out[group].get(a, 0) + int(score.argmax() == label[d, i])
                    if i < 4:
                        # Same nonnegative, fixed-resolution predictive head on
                        # every arm's 8-dimensional scores. Preserve exact p(y).
                        mass = 1+np.maximum(0, np.rint(256*score)).astype(np.int64)
                        out["likelihood"][a] *= F(int(mass[label[d, i]]), int(mass.sum()))
                check(np.allclose(seen["e8"], seen["solo"], atol=1e-6), "patch interference")
                # Changing gauge on both sides is *not* a valid negative control.
                check(np.allclose(w[0, d][:, ::-1] @ q[::-1], seen["solo"], atol=2e-6),
                      "joint basis change altered prediction")
            for i in range(8):
                query(i, i == 0)


def run():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU only")
    arms = ("e8", "solo", "naive_sum", "ternary", "window", "h2o", "full", "shuffled")
    res = {t: dict(needle={}, distractor={}, us={a: [] for a in arms},
                   likelihood={a: F(1) for a in arms},
                   unload_max=0., max_vs_direct=0.) for t in TGRID}
    b = oracle["book"]()
    for seed in SEEDS:
        trial(seed, b, res)
    count = len(SEEDS)*16
    for T, row in res.items():
        row["trials_per_group"] = count
        row["us"] = {a: float(np.median(v)) for a, v in row["us"].items()}
        row["metrics"], row["e8_minus"] = {}, {}
        for a, hits in row["needle"].items():
            r = F(hits, count)
            p = row["likelihood"][a]
            nll = (math.log(p.denominator)-math.log(p.numerator))/count
            row["metrics"][a] = dict(recall=str(r), nll=nll, ppl=math.exp(nll))
        e = row["metrics"]["e8"]
        for a, z in row["metrics"].items():
            row["e8_minus"][a] = dict(recall=str(F(e["recall"])-F(z["recall"])),
                                       nll=e["nll"]-z["nll"], ppl=e["ppl"]-z["ppl"],
                                       likelihood_ratio=str(row["likelihood"]["e8"]/row["likelihood"][a]))
        row["likelihood"] = {a: str(v) for a, v in row["likelihood"].items()}
        noninferior = all(F(row["e8_minus"][a]["recall"]) >= F(-5, 100) for a in ("h2o", "window"))
        row["h8_kill_triggered"] = not noninferior or row["unload_max"] > 1e-6
        # Actual composed W @ lifted reads 1024 B, not 256 B (routed single skill).
        row["traffic_bytes_query"] = dict(e8=1024, solo=256, window=495, h2o=429, full=(T//4)*33)
        row["h8_promotion"] = (all(F(row["e8_minus"][a]["recall"]) >= F(5, 100)
                                    and row["traffic_bytes_query"][a] >= 3*1024
                                    for a in ("window", "h2o")) and row["unload_max"] <= 1e-6)
    return dict(seeds=SEEDS, context_arena_bytes=2048, results=res)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
