"""Run the whole classifier on regular windows."""

from concurrent.futures import ThreadPoolExecutor
from zipfile import ZipFile
import sys

import cv2
import numpy as np
import torch
from torch.nn.functional import normalize

import datasets as ds
from shared import K, OUT, save, record, log
from heads import SCALE
from unchanged import solver, Clothes
import model
import reader
import quant
import runfit


def get(split, label=False):
    if split != "val":
        return ds.load(K, split, label)
    with ZipFile(ds.file("camvid.zip")) as z:
        root = "SegNet-Tutorial-master/CamVid"
        rows = z.read(root + "/val.txt").decode().splitlines()
        names = [p.split()[int(label)].replace("/SegNet/CamVid", root) for p in rows]
        pics = [cv2.imdecode(np.frombuffer(z.read(n), "u1"), -1) for n in names]
    keys = np.array([n.rsplit("/", 1)[1][:-4] for n in names])
    assert len(keys) == 101
    return np.stack([p if label else p[:, :, ::-1] for p in pics]), keys


class Encoder:
    def __init__(self):
        self.k = model.Kernels()
        self.v = model.vocabulary(np.load(OUT / "dictionary.npz"))

    def describe(self, x):
        return model.features(self.k, x, self.v)

    def query(self, patches):
        vec = []
        for i in range(0, len(patches), 8):
            q = patches[i : i + 8]
            x = torch.cat([model.device_views(self.k, t) for t in q])
            z = self.describe(x).reshape(len(q), 10, -1)
            vec.append(model.summarize(z).half())
        return torch.cat(vec)


def fit():
    x, keys = get("train")
    y, ids = get("train", True)
    np.testing.assert_array_equal(keys, ids)
    enc = Encoder()
    centers = y[:, 15::30, 15::30].reshape(len(y), -1)
    mask = centers != 11
    path = OUT / "pixel-training.dat"
    draws = iter(np.random.default_rng(0).random((mask.sum(), 4)))

    def pair(a):
        rgb, p = a
        return reader.resize(rgb, 384), reader.variant(rgb, 384, p)

    def q6(v):
        return (v * SCALE).round_().clamp_(-31, 31)

    with path.open("xb") as f, ThreadPoolExecutor(10) as pool:
        for i, im in enumerate(x):
            patches = (a for a, m in zip(ds.windows(im), mask[i]) if m)
            sel = [(p, next(draws)) for p in patches]
            for j in range(0, len(sel), 32):
                raw = list(pool.map(pair, sel[j : j + 32]))
                img = torch.as_tensor(np.asarray(raw), device="cuda")
                z = enc.describe(img.flatten(0, 1)).reshape(len(img), 2, -1)
                u = normalize(q6(z[:, 0]) / SCALE + 0.85 * z[:, 1])
                q6(u).char().cpu().numpy().tofile(f)
            if i % 30 == 0:
                log("fit windows", i)
    del enc
    d = 163840
    dataset = Clothes.__new__(Clothes)
    dataset.matrix = np.memmap(path, "i1", "c").reshape(-1, d)
    dataset.y = torch.as_tensor(centers[mask], device="cuda", dtype=torch.long)
    dataset.counts = dataset.y.bincount()
    dataset.n = len(dataset.y)
    dataset.test = True
    assert len(dataset.matrix) == dataset.n and len(dataset.counts) == 11
    torch.cuda.empty_cache()
    backend = solver(11, d)
    A, mu, (v, r), [(w, s)] = backend.train(dataset, 1.5, [(25, 30, 3072)], margin=0.72)
    table, q = quant.quant(w, 3, A)
    scales = runfit.scale(s, dataset.counts, 1.1, 0.0)
    ws = dict(
        mean=mu,
        ordinary=v * runfit.scale(r, dataset.counts, 1.1, 0.0),
        weighted=w * scales,
        compressed=q * scales,
    )
    save("pixel-weights.npz", **{name: t.cpu().numpy() for name, t in ws.items()})
    record(
        "pixel-fit",
        ["pixel-weights.npz", "dictionary.npz"],
        protocol=ds.sha(ds.HERE / "pixel-plan.md"),
        counts=dataset.counts.tolist(),
        peak_second=torch.cuda.max_memory_allocated(1),
    )


def predict(number):
    enc = Encoder()
    for split in ["test", "val"]:
        im, ids = get(split)
        keys = range(number, len(im), 2)
        name = f"windows-{split}-{number}"
        with (OUT / (name + ".dat")).open("xb") as f:
            for i in keys:
                enc.query(list(ds.windows(im[i]))).cpu().numpy().tofile(f)
                if i % 20 == number:
                    log(name, i)
        record(
            name,
            ["dictionary.npz"],
            file_size=(OUT / (name + ".dat")).stat().st_size,
            protocol=ds.sha(ds.HERE / "pixel-plan.md"),
            ids=ids[list(keys)].tolist(),
        )


if __name__ == "__main__":
    assert K == "camvid"
    fit() if sys.argv[2] == "fit" else predict(int(sys.argv[2]))
