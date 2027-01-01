"""Measure from in-memory CPU RGB to a full label map back on CPU."""

import time
import numpy as np
from concurrent.futures import ThreadPoolExecutor

import torch
from torch.nn import functional as F
import datasets as ds
from shared import OUT, log, save, record
from train_net import images
from matched_net import cnn
from map_ridge import Local
from heads import SCALE
from pixel import Encoder
import reader


def up(v):
    return (
        F.interpolate(v, size=(360, 480), mode="bilinear", align_corners=False)
        .argmax(1)
        .byte()
        .cpu()
        .numpy()
    )


def time_all(pool):
    torch.set_float32_matmul_precision("highest")
    reg = Local("local", ds.GRID)
    y, _ = ds.load("camvid", label=True)
    reg.fit(torch.as_tensor(ds.grid("camvid", y), device="cuda"))
    m = cnn()
    enc = Encoder()
    x, ids = ds.load("camvid", "test")
    ref = dict(np.load(OUT / "maps.npz"))
    cal = torch.as_tensor(ref["calibration"], device="cuda")
    stored = np.load(OUT / "cnn.npz")["fine"][:, None]
    w = np.load(OUT / "pixel-weights.npz")
    mu, v = [torch.as_tensor(w[s], device="cuda") for s in ["mean", "compressed"]]
    compressed = np.load(OUT / "test-pixel.npz")["compressed"]

    def full(im):
        return up(m(images([im], (256, 192))).softmax(1))

    def window(im):
        u = np.stack(list(pool.map(lambda p: reader.resize(p, 384), ds.windows(im))))
        f = torch.as_tensor(u, device="cuda")
        z = torch.cat([enc.describe(p) for p in f.split(32)])
        z = (z * SCALE).round_().clamp_(-31, 31).half() / SCALE
        s = (z.float() @ reg.w).view_as(reg.prior) + reg.intercepts
        return up((s.half() * cal).permute(2, 0, 1)[None])

    def original(im):
        z = enc.query(list(ds.windows(im))).view(*ds.GRID, -1)
        return up(((z.float() - mu) @ v).permute(2, 0, 1)[None])

    def known(a):
        return up(torch.as_tensor(a, device="cuda").permute(2, 0, 1).float()[None])

    funcs = [window, original, full]
    select = np.linspace(0, len(x) - 1, 32, dtype=int)
    results = []
    mismatch = []
    # Four warmup images across the range.
    for p in select[::8]:
        for fn in funcs:
            fn(x[p])
    for i, p in enumerate(select):
        row = np.empty(3)
        diff = np.empty(3)
        truth = [
            known(ref["local"][0, p] * cal.cpu().numpy()),
            known(compressed[p]),
            stored[p],
        ]
        for j in np.roll(np.arange(3), i % 3):
            torch.cuda.synchronize()
            t = time.perf_counter()
            ans = funcs[j](x[p])
            torch.cuda.synchronize()
            row[j] = (time.perf_counter() - t) * 1000
            diff[j] = np.sum(ans != truth[j])
        log(p, row)
        results.append(row)
        mismatch.append(diff)
    save("timing.npz", ids=ids[select], milliseconds=results, changed_pixels=mismatch)
    record("clock", ["timing.npz", "maps.npz", "cnn.npz", "test-pixel.npz"])


if __name__ == "__main__":
    with ThreadPoolExecutor(6) as pool:
        time_all(pool)
