"""A common dense prediction adapter. RGB only, including for depth."""

import numpy as np
import torch

import datasets as ds
from shared import save, record, log, K
from heads import features, ids, predict_dense
from map_ridge import Local

TEST = ("test", "testFlip")


def global_map(feat, y):
    a = features("train", feat)
    q = torch.cat([features(t, feat) for t in TEST])
    z = predict_dense(a[:, None], y.flatten(1)[:, None], q[:, None])
    return z.reshape(2, -1, *y.shape[1:])


def run():
    lab, keys = ds.load(K, label=True)
    np.testing.assert_array_equal(ids("train"), keys)
    np.testing.assert_array_equal(ids("test"), ids("testFlip"))
    n = len(ids("test"))
    y = torch.as_tensor(ds.grid(K, lab), device="cuda")
    cal = y.mean((0, 1, 2)).rsqrt() if K == "camvid" else y.new_ones(1)
    guesses = {}

    def take(name, x):
        assert torch.isfinite(x).all()
        assert x.shape == (2, n, *y.shape[1:])
        guesses[name] = x.half().cpu().numpy()
        log("predicted", name)

    take("prior", y.mean(0).expand(2, n, *y.shape[1:]))
    for feat in ["whole", "one", "oriented", "pooled", "hog"]:
        take(feat, global_map(feat, y))
    checks = {}
    for feat, larger in [("local", "whole"), ("local_hog", "hog")]:
        local = Local(feat, ds.GRID)
        torch.cuda.empty_cache()
        train, checks[feat] = local.fit(y)
        pred, swap = map(torch.stack, zip(*(local.test(t, n) for t in TEST)))
        take(feat, pred)
        take(feat + "_swap", swap)
        take(feat + "_context", pred + global_map(larger, y - train))
        del local
        torch.cuda.empty_cache()
    save("maps.npz", ids=ids("test"), calibration=cal.cpu().numpy(), **guesses)
    record(
        "predict",
        ["maps.npz", "dictionary.npz"],
        checks=checks,
        diagnostic_plan=ds.sha(ds.HERE / "spatial-check.md"),
    )


if __name__ == "__main__":
    torch.set_float32_matmul_precision("highest")
    run()
