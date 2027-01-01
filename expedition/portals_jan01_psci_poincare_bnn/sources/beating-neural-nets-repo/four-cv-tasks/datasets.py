"""Inputs and targets are separate. Inference processes do not request test targets."""

import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
from zipfile import ZipFile
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import cv2

cv2.setNumThreads(1)
HERE = Path(__file__).resolve().parent
DATA = Path(os.environ.get("TASK_DATA", HERE))
PINS = json.loads((HERE / "sources.json").read_bytes())
GRID = (12, 16)


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def file(name):
    p = DATA / name
    assert sha(p) == PINS["data"][name]["sha256"], p
    return p


def fashion(split, label):
    s = "train" if split == "train" else "t10k"
    p = file(s + ("-labels-idx1" if label else "-images-idx3") + "-ubyte.gz")
    with gzip.open(p, "rb") as f:
        assert f.read(3) == b"\x00\x00\x08"
        rank = f.read(1)[0]
        shape = struct.unpack(">" + "I" * rank, f.read(4 * rank))
        a = np.frombuffer(f.read(), "u1").reshape(shape)
    assert len(a) == (60000 if s == "train" else 10000)
    if not label:
        a = np.repeat(a[..., None], 3, 3)
    return a, np.arange(len(a)).astype(str)


def omni(split):
    background = split == "background"
    with ZipFile(file("omni_background.zip" if background else "episodes.zip")) as z:
        pref = "/training/" if split == "train" else "/test/"
        names = sorted(
            p
            for p in z.namelist()
            if p.endswith(".png")
            and (p.startswith("images_background/") if background else pref in p)
        )
        a = np.stack(
            [
                cv2.imdecode(np.frombuffer(z.read(p), "u1"), cv2.IMREAD_COLOR)
                for p in names
            ]
        )
    assert len(names) == (19280 if background else 400)
    assert np.array_equal(a[..., 0], a[..., 2])
    return a, np.array(names)


def street_or_room(k, split, label):
    street = k == "camvid"
    f = file(k + ".zip")
    with ZipFile(f) as z:
        if street:
            base = "SegNet-Tutorial-master/CamVid"
            rows = z.read(f"{base}/{split}.txt").decode().splitlines()
            keys = [r.split()[int(label)].replace("/SegNet/CamVid", base) for r in rows]
        else:
            s = "train" if split == "train" else "val"
            sub = "depth" if label else "images"
            pref = f"nyu-depth-png/{sub}/{s}/"
            keys = sorted(
                n
                for n in z.namelist()
                if n.startswith(pref) and n.endswith((".png", ".jpg"))
            )
        assert len(keys) == (
            (367 if split == "train" else 233)
            if street
            else (795 if split == "train" else 654)
        )
        ids = np.array([Path(n).stem for n in keys])
        shape = (360, 480) if street else (480, 640)
        out = np.empty(
            (len(keys), *shape, *(() if label else (3,))),
            "u1" if street or not label else "u2",
        )

        def read(pair):
            i, p = pair
            a = cv2.imdecode(np.frombuffer(z.read(p), "u1"), cv2.IMREAD_UNCHANGED)
            if not label:
                a = cv2.cvtColor(a, cv2.COLOR_BGR2RGB)
            assert out[i].shape == a.shape and out.dtype == a.dtype
            out[i] = a

        with ThreadPoolExecutor(4) as workers:
            list(workers.map(read, enumerate(keys)))
    return out, ids


def load(k, split="train", label=False):
    if k == "fashion":
        return fashion(split, label)
    if k == "omni":
        assert not label
        return omni(split)
    return street_or_room(k, split, label)


def grid(k, y):
    g, h = GRID

    def avg(a):
        return cv2.resize(a, (h, g), interpolation=cv2.INTER_AREA)

    def dist(a):
        assert a.max() <= 11
        bits = np.stack([avg(np.float32(a == c)) for c in range(11)], -1)
        return bits / np.maximum(bits.sum(-1, keepdims=True), 1e-5)

    def dep(a):
        assert a.min() > 0
        return avg(np.log(a.astype("f") * 0.001))[..., None]

    return np.stack([(dist if k == "camvid" else dep)(a) for a in y])


def windows(rgb):
    g, h = GRID
    y, x = rgb.shape[:2]
    r = y // 6
    pad = cv2.copyMakeBorder(rgb, r, r, r, r, cv2.BORDER_REFLECT_101)
    for i in range(g):
        a = int((i + 0.5) * y / g)
        for j in range(h):
            b = int((j + 0.5) * x / h)
            yield pad[a : a + 2 * r, b : b + 2 * r]
