"""Verify primary dense scores by an independent OpenCV/NumPy implementation."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
from zipfile import ZipFile
import json

import cv2
import numpy as np

import datasets as ds


def bigger(s, shape):
    return cv2.resize(
        s.astype("f"), (shape[1], shape[0]), interpolation=cv2.INTER_LINEAR
    )


def streets(y, s):
    if s.ndim == 2:
        idx = s
    else:
        idx = bigger(s, y.shape).argmax(2)
    z = 11 * y.astype("i") + idx
    return np.bincount(z.ravel(), minlength=132)[:121].reshape(11, 11)


def iou(c):
    t = np.diag(c)
    return t / (c.sum(0) + c.sum(1) - t).clip(1)


def rooms(y, s):
    crop = np.s_[45:471, 41:601]
    pred = np.exp(bigger(s, y.shape)).clip(0.001, 10.0)[crop]
    gold = y[crop].astype(float) * 0.001
    return np.sqrt(np.mean((gold - pred) ** 2)), np.mean(abs(gold - pred) / gold)


def val():
    with ZipFile(ds.file("camvid.zip")) as z:
        root = "SegNet-Tutorial-master/CamVid"
        names = [
            r.split()[1].replace("/SegNet/CamVid", root)
            for r in z.read(root + "/val.txt").decode().splitlines()
        ]
        y = np.stack([cv2.imdecode(np.frombuffer(z.read(p), "u1"), 0) for p in names])
        return y, np.array([Path(p).stem for p in names])


def main(k, split="test", mode="maps"):
    y, ids = val() if split == "val" else ds.load(k, "test", True)
    root = ds.HERE / "predictions"
    if mode == "maps":
        p = root / k if split == "test" else root / "holdback" / k
        scores = dict(np.load(p / "maps.npz"))
        met = np.load(p / "metrics.npz")
        np.testing.assert_array_equal(ids, scores.pop("ids"))
        scale = scores.pop("calibration")
        scores = {n: v[0] * scale for n, v in scores.items()}
        cnn = np.load(p / "cnn.npz")
        scores["cnn"] = (
            cnn["fine"] if k == "camvid" else 0.001 * cnn["fine"].astype("f")
        )
        scores["cnn_grid"] = cnn["scores"][0]
    else:
        p = root / k
        scores = dict(np.load(p / (split + "-pixel.npz")))
        np.testing.assert_array_equal(ids, scores.pop("ids"))
        met = np.load(p / (split + "-pixel-metrics.npz"))
    np.testing.assert_array_equal(ids, met["ids"])
    out = {}
    with ThreadPoolExecutor(6) as w:
        for n, v in scores.items():
            pred = np.stack(list(w.map(streets if k == "camvid" else rooms, y, v)))
            if k == "camvid":
                target = met[n + ".conf"]
                ci = iou(pred.sum(0)) - iou(target.sum(0))
                assert np.max(abs(ci)) < 1e-4
                pix = int(abs(target - pred).sum() // 2)
                out[n] = dict(
                    min_reassigned_pixels=pix,
                    delta_miou_pp=float(ci.mean() * 100),
                    pixels=int(pred.sum()),
                )
            else:
                target = np.stack([met[n + "." + m] for m in ("rmse", "absrel")], 1)
                errors = np.max(abs(pred - target), axis=0)
                assert np.max(errors) < 1e-5
                out[n] = dict(
                    max_delta_rmse=float(errors[0]), max_delta_absrel=float(errors[1])
                )
    return out


if __name__ == "__main__":
    print(json.dumps(main(*sys.argv[1:]), indent=2))
