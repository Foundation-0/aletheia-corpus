"""Clothing baseline and direct parity check with the frozen inference code."""

import numpy as np

import datasets as ds
from shared import K, HERE, OUT, save, record, log
from unchanged import solver, Clothes
from heads import ids, features
import runfit


def controls():
    data = Clothes("hog")
    d = data.matrix.shape[1]
    method = solver(10, d)
    default = method.factor
    method.factor = lambda a, reg: default(a, reg, 1024)
    _, mu, (w0, s0), [(w, s)] = method.train(data, 1.5, [(25, 30, 3072)], margin=0.72)
    q = features("test", "hog") - mu
    save(
        "control.npz",
        ids=ids("test"),
        hog_base=((q @ w0) * runfit.scale(s0, data.counts, 1.1, 0.0)).cpu().numpy(),
        hog_hard=((q @ w) * runfit.scale(s, data.counts, 1.1, 0.0)).cpu().numpy(),
    )
    original = (HERE / "author/model.py").read_text()
    edits = [
        ("==(" + "1000,d//", "==(10,d//"),
        ("torch.empty(1000,device", "torch.empty(10,device"),
        ("'classify',256000", "'classify',2560"),
        ("'words.npz'", "'dictionary.npz'"),
    ]
    for a, b in edits:
        assert original.count(a) == 1
        original = original.replace(a, b)
    env = {}
    exec(compile(original, "same_inference.py", "exec"), env)
    x, keys = ds.load(K, "test")
    frozen = env["load"](OUT)
    answers = []
    for p, image in enumerate(x):
        answers.append(frozen(image))
        if p % 2000 == 0:
            log("original prediction", p)
    a = np.array(answers, dtype="<i2")
    save("reference.npz", ids=keys, top5=a)
    batch = np.load(OUT / "clothes.npz")["whole_hard3"].argmax(1)
    discrepancies = np.flatnonzero(a[:, 0] != batch)
    log("batch versus original", discrepancies)
    record(
        "control",
        ["reference.npz", "linear.npz", "dictionary.npz", "clothes.npz", "control.npz"],
        batching_changes=discrepancies.tolist(),
    )


if __name__ == "__main__":
    controls()
