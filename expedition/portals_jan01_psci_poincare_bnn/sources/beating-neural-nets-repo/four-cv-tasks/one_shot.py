"""One-shot recognition in the 20 original within-alphabet episodes."""

import numpy as np
import torch

from shared import log, save, record
from heads import features, small, ids


def task(mode):
    x = features("train", mode)
    q = features("test", mode)
    results = small()(x.reshape(20, 20, -1), q.reshape(20, 20, -1))
    # Optional supervised representation from the permitted background characters.
    raw = features("background", mode)
    mu = raw.mean(0)
    a = raw - mu
    del raw
    d = a.shape[1]
    g = a @ a.T
    reg = 1.5 * torch.trace(g) / d
    g.diagonal().add_(reg)
    cl = np.unique(
        [s.rsplit("/", 1)[0] for s in ids("background")], return_inverse=True
    )[1]
    target = torch.nn.functional.one_hot(
        torch.as_tensor(cl, device="cuda"), 964
    ).float()
    rhs = torch.cholesky_solve(target, torch.linalg.cholesky(g))
    # Class-score calibration from training projections.
    s = target - reg * rhs
    std = s.norm(dim=0).clamp(min=1e-9)
    adjust = (std.mean() / std) ** 1.1

    def describe(t):
        v = (((t - mu) @ a.T) @ rhs) * adjust
        return torch.nn.functional.normalize(v.reshape(20, 20, -1), dim=2)

    results["supervised"] = describe(q) @ describe(x).mT
    log(mode, "predicted")
    return {mode + "_" + k: s.float().cpu().numpy() for k, s in results.items()}


if __name__ == "__main__":
    torch.set_float32_matmul_precision("highest")
    save(
        "pred.npz",
        ids=ids("test"),
        support=ids("train"),
        **task("whole"),
        **task("hog"),
    )
    record("predict", ["pred.npz", "dictionary.npz"])
