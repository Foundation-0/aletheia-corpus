"""Uncompressed target-task ridge. Includes a small-sample exact version of the author's Woodbury solve."""

import json
import numpy as np
import torch
from shared import OUT

SCALE = 5.5 * 163840**0.5


def mapped(part, name):
    raw = json.loads((OUT / f"{part}.json").read_bytes())
    s = raw["layout"][name]
    p = OUT / f"{part}-{name}.dat"
    dt = np.dtype("i1" if s["byte"] else "<f2")
    shape = s["rows"], s["width"]
    assert p.stat().st_size == np.prod(shape) * dt.itemsize
    return np.memmap(p, dt, "c", shape=shape)


def features(part, name, half=False):
    v = mapped(part, name)
    out = torch.empty(
        v.shape, device="cuda", dtype=torch.float16 if half else torch.float
    )
    for i in range(0, len(v), 4096):
        out[i : i + 4096] = torch.as_tensor(v[i : i + 4096], device="cuda")
    if v.dtype.kind == "i":
        out /= SCALE
    return out


def ids(stage):
    return np.load(OUT / f"{stage}-source.npz")["ids"]


def predict_dense(x, y, q):
    n, g, d = x.shape
    assert y.shape[:2] == (n, g) and q.shape[1:] == (g, d)
    mu = x.mean(0)
    tar = y.mean(0)
    x = (x - mu).flatten(0, 1)
    gram = x @ x.T
    reg = 1.5 * torch.trace(gram) / d
    gram.diagonal().add_(reg)
    z = torch.cholesky_solve((y - tar).flatten(0, 1), torch.linalg.cholesky(gram))
    return (((q - mu).flatten(0, 1) @ x.T) @ z).reshape(len(q), g, -1) + tar


def small():
    """Batched 20x20 exact solve in training-image space."""

    def run(x, q):
        n, d = x.shape[-2:]
        x = x.double()
        mu = x.mean(1, keepdim=True)
        x = x - mu
        gram = x @ x.mT
        cross = (q.double() - mu) @ x.mT
        reg = (1.5 / d) * gram.diagonal(dim1=-2, dim2=-1).sum(-1)
        eye = torch.eye(n, device="cuda", dtype=torch.double)
        diags = 30 - 5 * eye
        out = {}
        for label, inc in [("base", torch.zeros_like(eye)), ("hard", diags)]:
            # (lambda I + (I + D)XX^T) c = y, one system per output class.
            h = (
                gram[:, None] * (1 + inc[None, :, :, None])
                + eye * reg[:, None, None, None]
            )
            rhs = eye[None, :, :, None].expand(len(x), -1, -1, -1)
            c = torch.linalg.solve(h, rhs).squeeze(-1).mT
            s = gram @ c
            sd = s.norm(dim=1, keepdim=True)
            scale = (sd.mean(2, keepdim=True) / sd.clamp(min=1e-12)) ** 1.1
            out[label] = (cross @ c) * scale
        out["cosine"] = (
            torch.nn.functional.normalize(q.double(), dim=-1)
            @ torch.nn.functional.normalize(x + mu, dim=-1).mT
        )
        return out

    return run
