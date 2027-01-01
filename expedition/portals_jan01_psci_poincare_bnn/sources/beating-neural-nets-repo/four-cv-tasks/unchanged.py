"""Use the *actual* author training solve, calibration and quantizer."""

import types

import numpy as np
import torch
import datasets as ds
from heads import features, mapped, ids, SCALE
from shared import K, HERE, log, save, record
import quant
import runfit


def solver(classes, width):
    # The sealed source hardcodes the number of output columns.
    src = (HERE / "author/solver.py").read_text()
    import tokenize
    import io

    tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))
    new = [
        (
            t.type,
            str(classes)
            if t.type == tokenize.NUMBER and t.string == "1000"
            else t.string,
        )
        for t in tokens
    ]
    code = tokenize.untokenize(new)
    context = types.ModuleType("adapted_solver")
    exec(compile(code, "adapted_solver.py", "exec"), context.__dict__)
    context.D = width
    return context


class Clothes:
    def __init__(self, mode):
        labels, labids = ds.load(K, label=True)
        np.testing.assert_array_equal(labids, ids("train"))
        self.y = torch.tensor(labels, device="cuda", dtype=torch.long)
        self.counts = self.y.bincount()
        self.test = True
        self.matrix = mapped("train", mode)
        self.n = len(self.y)
        assert self.n == len(self.matrix) == 60000 and torch.all(self.counts == 6000)

    def blocks(self, i, end, bs=8192):
        for j in range(i, end, bs):
            v = torch.as_tensor(self.matrix[j : min(end, j + bs)], device="cuda").half()
            yield j, v.mul_(1.0 / SCALE) if self.matrix.dtype.kind == "i" else v


def fit(mode):
    data = Clothes(mode)
    method = solver(len(data.counts), data.matrix.shape[1])
    # The original functions explicitly set devices 0 and 1 in concurrent workers.
    A, mu, (w0, s0), [(w, s)] = method.train(data, 1.5, [(25, 30, 3072)], margin=0.72)

    def cal(scale):
        return runfit.scale(scale, data.counts, 1.1, 0.0)

    models = dict(base=w0 * cal(s0), hard=w * cal(s))
    if mode == "whole":
        tables, wq = quant.quant(w, 3, A)
        models["hard3"] = wq * cal(s)
        par = dict(
            q=quant.pack(tables["ids"]),
            mean=mu,
            row=tables["row"],
            table=tables["table"],
            col=tables["col"] * cal(s),
        )
        save("linear.npz", **{k: v.cpu().numpy() for k, v in par.items()})
    del A
    out = {}
    for name, v in models.items():
        y = torch.cat(
            [((a.float() - mu) @ v).argmax(1) for _, a in data.blocks(0, data.n)]
        )
        log("training hits", name, int((y == data.y).sum()))
    q = features("test", mode) - mu
    for k, v in models.items():
        out[mode + "_" + k] = (q @ v).cpu().numpy()
    return out


if __name__ == "__main__":
    assert K == "fashion" and torch.cuda.device_count() == 2
    # Reuse smaller Gram blocks for the short HOG baseline.
    scores = fit("whole")
    torch.cuda.empty_cache()
    save("clothes.npz", ids=ids("test"), **scores)
    record(
        "predict",
        ["clothes.npz", "dictionary.npz", "linear.npz"],
        peak_second=torch.cuda.max_memory_allocated(1),
    )
