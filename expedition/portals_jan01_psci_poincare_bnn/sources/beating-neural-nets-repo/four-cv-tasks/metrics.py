"""Score every sealed prediction. Use on the compute box or with the downloaded answers."""

import os
from pathlib import Path
import sys

import numpy as np
import torch
from torch.nn.functional import interpolate

import datasets as ds

HOME = Path(os.environ.get("METRIC_ROOT", ds.HERE))
DEVICE = os.environ.get("METRIC_DEVICE", "cuda")
CROP = np.s_[:, 45:471, 41:601]


def inputs(k):
    y, ids = ds.load(k, "test", label=True)
    d = dict(np.load(HOME / k / "maps.npz"))
    np.testing.assert_array_equal(d.pop("ids"), ids)
    cal = d.pop("calibration")
    if k == "camvid":
        raw = {name + "_raw": v for name, v in d.items()}
        d = {name: v * cal for name, v in d.items()} | raw
    else:
        y = y.astype("f") * 0.001
        assert 0 < y.min() and y.max() <= 10.01
    c = dict(np.load(HOME / k / "cnn.npz"))
    np.testing.assert_array_equal(c["ids"], ids)
    d["cnn_grid"] = c["scores"]
    v = c["fine"]
    d["cnn"] = v[None] if k == "camvid" else 0.001 * v[None, ..., None].astype("f")
    return ids, y, d


def up(x, size):
    t = torch.as_tensor(x, device=DEVICE).float().permute(0, 3, 1, 2)
    return interpolate(t, size=size, mode="bilinear", align_corners=False).movedim(1, 3)


def hits(ok, which):
    return torch.stack([(ok * which).sum((1, 2)), which.float().sum((1, 2))], 1)


def segmentation(score, y, labels=False, flip=False):
    out = {}
    pred = score if labels else score.argmax(3)
    if not flip:
        c = torch.arange(len(y), device=DEVICE)[:, None, None]
        bins = (c * 12 + y) * 11 + pred
        m = bins.flatten().bincount(minlength=len(y) * 12 * 11)
        out.update(conf=m.reshape(len(y), 12, 11)[:, :11])
    if not labels:
        other = y.flip(2)
        use = (y != other) & (y < 11) & (other < 11)

        def take(ix):
            return score.gather(3, ix[..., None].clamp_max(10)).squeeze(3)

        diff = take(y) - take(other)
        # Candidate assignments for the pair are (A,B) or (B,A).
        signed = diff + diff.flip(2)
        out.update(order=hits((signed.sign() + 1) * 0.5, use))
        right = pred == y
        out.update(both=hits((right & right.flip(2)).float(), use))
    return out


def depth(score, y, labels=False, flip=False):
    full = score.squeeze(3).exp().clamp(0.001, 10.0)
    out = {}
    if not flip:
        p, t = full[CROP], y[CROP]
        a = (t - p).abs()
        dims = (1, 2)
        ratio = torch.maximum(p / t, t / p)
        out.update(
            rmse=a.square().mean(dims).sqrt(),
            absrel=(a / t).mean(dims),
            delta=(ratio < 1.25).float().mean(dims),
            mae=a.mean(dims),
        )
    other = y.flip(2)
    region = torch.zeros_like(y, dtype=torch.bool)
    region[CROP] = True
    use = (torch.maximum(y / other, other / y) > 1.25) & region & region.flip(2)
    signed = (full - full.flip(2)) * (y - other).sign()
    out.update(order=hits((signed.sign() + 1) * 0.5, use))
    return out


def score(k):
    ids, y, maps = inputs(k)
    lab = y if k == "camvid" else np.rint(y * 1000)
    maps["with_truth"] = ds.grid(k, lab)[None]
    stat = depth if k == "nyu" else segmentation
    allrows = {}
    for lo in range(0, len(y), 12):
        sl = slice(lo, lo + 12)
        t = torch.as_tensor(y[sl], device=DEVICE)
        if k == "camvid":
            t = t.long()
        for name, s in maps.items():
            direct = k == "camvid" and name == "cnn"
            for i, v in enumerate(s):
                p = (
                    torch.as_tensor(v[sl], device=DEVICE).long()
                    if direct
                    else up(v[sl], t.shape[1:])
                )
                measured = stat(p, t.flip(2) if i else t, labels=direct, flip=i)
                for metric, w in measured.items():
                    key = ".".join((name, metric + ("Flip" if i else "")))
                    allrows.setdefault(key, []).append(w)
        if lo % 60 == 0:
            print(lo, flush=True)
    evidence = {key: torch.cat(arr).cpu().numpy() for key, arr in allrows.items()}
    root = HOME / k
    checks = {n + "_pin": ds.sha(root / (n + ".npz")) for n in ["maps", "cnn"]}
    return dict(ids=ids, **checks, **evidence)


if __name__ == "__main__":
    which = sys.argv[1]
    r = score(which)
    with (HOME / which / "metrics.npz").open("xb") as f:
        np.savez_compressed(f, **r)
