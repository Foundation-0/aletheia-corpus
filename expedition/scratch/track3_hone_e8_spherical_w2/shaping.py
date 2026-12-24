"""Finite-code experiment. All codebooks use signed integer quarter coordinates."""
import hashlib
import itertools
import json
import os
import random
import runpy
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
S1 = HERE.parent / "track3_hone_e8_scale3"
old = runpy.run_path(str(S1 / "oracle.py"))
check = old["check"]
REV = "f8027fd0eaeea54caa13c31d31b9fdc459c38b49"
TENSOR = "model.layers.0.self_attn.q_proj.weight"
WEIGHTS = (Path.home()/".cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M"
           /"snapshots"/REV/"model.safetensors")
SHA = "6de998ef5da7460eec8e1b97a308c3909eb9914bfd1c3bd73d7b95218259ff1c"
# Five-large-coordinate masks from Cornell-RelaxML/quip-sharp, latticee8_padded12.py,
# commit 1d8f873e9a2a8b86b12bb1064c312c5689b77d98. Same points, different wire order.
N12 = (241, 242, 244, 248, 55, 87, 103, 151, 167, 199, 59, 91, 107, 155, 171,
       203, 61, 93, 109, 157, 173, 206, 62, 94, 110, 158, 174, 236, 115)


def sha(a):
    return hashlib.sha256(a.tobytes(order="C")).hexdigest()


def member(q4, shifted):
    z = q4.astype(np.int32) - int(shifted)
    return ((z % 2 == 0).all(1) & ((z-z[:, :1]) % 4 == 0).all(1)
            & (z.sum(1) % 8 == 0))


def pure_books():
    shells = [[] for _ in range(13)]

    def visit(v, budget, parity):
        if len(v) == 8:
            if sum(v) % 4 == 0:
                shells[(48-budget)//4].append(v)
            return
        lim = isqrt(budget)
        for k in range(-lim + ((parity+lim) % 2), lim+1, 2):
            visit(v+(k,), budget-k*k, parity)
    for p in range(2):
        visit((), 48, p)
    counts = [len(s) for s in shells]
    check(counts == [1, 0, 240, 0, 2160, 0, 6720, 0, 17520, 0, 30240, 0, 60480],
          "theta series mismatch")

    def take(r, n):
        # Select antipodal pairs BEFORE the final singleton. The hash breaks equal
        # infinity-norm ties without privileging the first lexicographic orthant.
        v = [a for a in shells[r] if a < tuple(-k for k in a)]
        v.sort(key=lambda a: (max(map(abs, a)), hashlib.sha256(bytes(k+8 for k in a)).digest(), a))
        outer = [b for a in v[:(n+1)//2] for b in (a, tuple(-k for k in a))][:n]
        return 2*np.array(sum(shells[:r], [])+outer, np.int8)
    return {16: take(12, 8655), 12: take(6, 1695)}, counts


def table(bits):
    if bits == 16:
        base = [a for a in itertools.product((1, 3, 5), repeat=8) if sum(k*k for k in a) <= 40]
        check(len(base) == 227, "abs shell")
        masks = N12
    elif bits == 12:
        base = [(1,)*8]
        masks = [1 << j for j in range(8)] + [3 << j for j in range(7)]
    else:
        raise ValueError(bits)
    base.extend(tuple(1+2*((m >> j) & 1) for j in range(8)) for m in masks)
    t = np.array(base, np.int8)
    t[:, 7] *= (1-2*((t.sum(1)//2) % 2)).astype(np.int8)
    check((t.sum(1) % 4 == 0).all() and t.nbytes == 8*(1 << (bits-8)), "representative")
    return t


def shifted_book(t):
    q = []
    for s in range(256):
        neg = [(s >> j) & 1 for j in range(7)]
        signs = 1-2*np.array(neg+[sum(neg) % 2], np.int8)
        q.append(2*t*signs + (1 if s < 128 else -1))
    b = np.stack(q, axis=1).reshape(-1, 8)
    check(member(b, True).all() and not b.sum(0).any(), "shifted membership/mean")
    return b


def independent_sign_control(shifted, k):
    # Literal product of 256 free signs with k positive magnitude vectors.
    # Source magnitudes are from the shifted book, but taking their sign closure
    # does NOT keep the resulting book in that lattice.
    mag = sorted(map(tuple, np.unique(abs(shifted), axis=0).astype(int)),
                 key=lambda a: (sum(x*x for x in a), max(a), a))[:k]
    return (np.array(mag, np.int8)[:, None, :] *
            np.array(list(itertools.product((-1, 1), repeat=8)), np.int8)).reshape(-1, 8)


def layer():
    with Path(os.environ.get("SMOL_MODEL", WEIGHTS)).open("rb") as f:
        size = int.from_bytes(f.read(8), "little")
        h = json.loads(f.read(size))[TENSOR]
        check(h["dtype"] == "BF16" and h["shape"] == [960, 960], "wrong tensor")
        lo, hi = h["data_offsets"]
        f.seek(8+size+lo)
        raw = f.read(hi-lo)
    check(hashlib.sha256(raw).hexdigest() == SHA, "unrecognized trained weights")
    w = (np.frombuffer(raw, "<u2").astype("<u4") << 16).view("<f4").astype(np.float64)
    unit = 2**37
    x = (w*unit).astype(np.int64)
    check(np.array_equal(x/unit, w), "weight conversion not exact")
    x = x.reshape(-1, 8)
    ids = random.Random(71511).sample(range(len(x)), 1024)
    remaining = sorted(set(range(len(x)))-set(ids))
    test = random.Random(71512).sample(remaining, 10000)
    # Same relative step grid as the laws; power-of-two reference RMS from cal only.
    ref = F(2)**round(np.log2(np.sqrt(np.mean((x[ids]/unit)**2))).item())
    return x[ids], x[test], unit, ref, dict(repo="HuggingFaceTB/SmolLM2-360M", revision=REV,
        tensor=TENSOR, dtype="BF16", shape=h["shape"], tensor_sha256=SHA, reference_rms_grid=str(ref),
        calibration_block_ids_sha256=sha(np.array(ids, "<i4")), test_block_ids_sha256=sha(np.array(test, "<i4")))


def support(x, b):
    # For every occupied norm compute max x.q. Reuse that support for all
    # positive scales: the winning point within a shell is scale-independent.
    bound = int(abs(x).max())*int(abs(b).max())*8
    check(bound < 2**53, "integer dot not exact in binary64")
    dtype = np.float32 if bound < 2**24 else np.float64
    x = x.astype(dtype)
    norm = (b.astype(np.int32)**2).sum(1)
    r = np.unique(norm)
    best = np.empty((len(x), len(r)), np.int64)
    for j, n in enumerate(r):
        bt = np.ascontiguousarray(b[norm == n].astype(dtype).T)
        for lo in range(0, len(x), 96):
            best[lo:lo+96, j] = (x[lo:lo+96] @ bt).max(1)
    return 8*best, r


def measure(x, y, unit, ref, b):
    grid_unit = int(ref*unit)
    grid = range(grid_unit//4, 5*grid_unit+1, grid_unit//32)
    def term(s, dots, r):
        # Cancel a common positive s before minimising. Multiply the scalar sum
        # back in Python integers (raw BF16 fixed-point SSE exceeds int64).
        return s*int((s*r-dots).min(1).sum())
    check((int(abs(np.concatenate([x, y])).max())*8*8*int(abs(b).max())
           + grid[-1]*8*int(abs(b).max())**2)*max(len(x), len(y)) < 2**63, "support overflow")
    c, r = support(x, b)
    step = min(grid, key=lambda s: term(s, c, r))
    d, r = support(y, b)
    sse = 16*sum(int(k)**2 for k in y.flat)+term(step, d, r)
    check(sse >= 0, "negative SSE")
    return F(sse, 16*unit**2*y.size), F(step, unit)


def run():
    pure, counts = pure_books()
    books = {"e8": 2*old["book"](), "ternary": np.array(list(itertools.product((-4, 0, 4), repeat=8)), np.int8),
             "int2": np.array(list(itertools.product((-6, -2, 2, 6), repeat=8)), np.int8)}
    geom = {}
    for bits in (12, 16):
        shifted = shifted_book(table(bits))
        for kind, b in (("pure", pure[bits]), ("e8p", shifted),
                        ("free_sign", independent_sign_control(shifted, 1 << (bits-8)))):
            key = kind+str(bits)
            check(len(b) == len(np.unique(b, axis=0)) == 2**bits, "duplicate/missing "+key)
            if kind == "pure":
                check(member(b, False).all(), "non-lattice "+key)
            books[key] = b
            geom[key] = dict(words=len(b), q4_sha256=sha(b), coordinate_sum_q4=b.sum(0).tolist(),
                decoder_LUT_bytes=b.nbytes if kind == "pure" else table(bits).nbytes,
                members_of_shifted_coset=int(member(b, True).sum()))
    train, test = old["samples"](71511, 1024), old["samples"](71512, 10000)
    laws = {k: (train[k][0], y, u, F(1)) for k, (y, u) in test.items()}
    x, y, u, ref, meta = layer()
    laws["smol_q_proj"] = x, y, u, ref
    rows = {}
    frozen = json.loads((S1/"oracle.json").read_text())["laws"]
    for k, (x, y, u, ref) in laws.items():
        v = {a: measure(x, y, u, ref, b) for a, b in books.items()}
        rows[k] = {a: dict(mse=str(m), step=str(s), ratio_ternary=str(m/v["ternary"][0]),
                           cut_vs_ternary=str(1-m/v["ternary"][0]), ratio_int2=str(m/v["int2"][0]))
                   for a, (m, s) in v.items()}
        if k in frozen:
            for a in ("e8", "ternary", "int2"):
                check((str(v[a][0]), str(v[a][1])) ==
                      (frozen[k]["mse"][a], frozen[k]["scale"][a]), "Stage 1 regression")
        print(k, "complete", file=sys.stderr, flush=True)
    return dict(theta_counts_r2_0_to_12=counts, books=geom, layer=meta,
                calibration_blocks=1024, test_blocks=10000, laws=rows)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
