"""Convex four-class readouts. The only learned values are the affine maps."""

import numpy as np
from design67 import *
from scipy.optimize import minimize
from scipy.special import logsumexp

EMPTY = [-1000000.0, -1000000.0, -1.0, 0.0]
FLAGS = [[0, 0, 0], [1, 1, 0], [1, 0, 1]]
SCALE = [5.0] * 4 + [50.0, 1.0, 1.0, 1.0] + [10.0] * 4 + [1.0]


def odds(raw):
    x = np.array(raw, dtype=np.float64).reshape(4, 2, 6)
    v = logsumexp(x, axis=2)
    return (v[:, 0] - v[:, 1]).tolist()


def vector(sc, l, head):
    return (
        sc["zero"][0]
        + [D.bits(sc["ptr"][4])]
        + FLAGS[l]
        + (sc["probe"][0] if head == "fusion" else [])
        + [1.0]
    )


def fit(rows, tape, name):
    # Every row is retained. Missing proposals have a forced output independent of parameters.
    data = []
    for t in rows:
        _, op, sc = tape[t["text"]]
        if op[2]:
            l = D.state(D.prior_ledger(t["prior"]), op)
            data.append((vector(sc, l, name), GOLD[t["cls"]]))
    x, y = zip(*data, strict=True)
    scale = np.array(SCALE[: len(x[0]) - 1] + [1.0])
    X = np.asarray(x) / scale
    Y = np.eye(4)[list(y)]

    def objective(flat):
        w = flat.reshape(-1, 4)
        z = X @ w
        logp = z - logsumexp(z, axis=1, keepdims=True)
        loss = -(Y * logp).sum() / len(rows) + 0.0005 * (w * w).sum()
        grad = X.T @ (np.exp(logp) - Y) / len(rows) + 0.001 * w
        return loss, grad.ravel()

    res = minimize(
        objective,
        np.zeros(4 * X.shape[1]),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-10, "ftol": 1e-13, "maxiter": 500},
    )
    need(np.max(np.abs(res.jac)) < 1e-6, "calibration convergence")
    w = (res.x.reshape(-1, 4) / scale[:, None]).tolist()
    return w, dict(
        parameters=len(res.x),
        final=pin(w),
        last_loss=float(res.fun),
        iterations=int(res.nit),
        active=len(x),
        max_grad=float(np.abs(res.jac).max()),
    )


def predict(sc, w, name):
    return [
        [
            sum(x * y for x, y in zip(v, col, strict=True))
            for col in zip(*w, strict=True)
        ]
        for v in [vector(sc, l, name) for l in range(3)]
    ]
