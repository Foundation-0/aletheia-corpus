"""Optional CPU seed replay. The certified inputs are the integer rays, not this search."""
import json
import os
from pathlib import Path

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""

import numpy as np
from scipy.optimize import linprog, minimize
from base import design

HERE = Path(__file__).parent


def base_points(d):
    X = np.array(design()) / np.sqrt(528)
    if d == 22:
        return X
    p = np.ones(22) / np.sqrt(22)
    neighbours = -4*p/11 - np.sqrt(10/11) * (np.eye(22) - 1/22)
    return np.vstack([p, neighbours, np.sqrt(120)/11*X + p/11])


def refine(Y, axes, scale, t, gap, iterations):
    """Evaluate normalized contact excesses via a second-order cancellation-free formula."""
    M = Y @ Y.T
    mask = (M > 0) & (M < 0.9)
    scl = scale[:, None]
    scale2 = scl*scl
    mscale = np.maximum(scale2, scale2.T)
    D = np.zeros_like(mscale)
    D[mask] = 1/mscale[mask]
    value = t-gap

    def objective(V, report=False):
        U = V.reshape((len(Y), -1))
        H = U[:, -1:] * scl
        R = U[:, :-1] * scale2
        R -= np.sum(R*Y, 1)[:, None]*Y
        rk = np.sum(R**2, axis=1)[:, None] + H*H
        C = np.sqrt(1+rk)
        b = rk/(1+C)
        G = R @ Y.T
        F = G + G.T + H@H.T + R@R.T - value*(b+b.T+b@b.T) + gap
        T = np.maximum(F*D, 0)
        O = np.maximum((abs(H)-scale.max()*C)/scl, 0)
        if report:
            return H[:, 0], Y+R
        W = T*D
        q = (W@C*value + O/scl*scale.max())/C
        gradR = W@(Y+R)-q*R
        gradR -= (gradR*Y).sum(1)[:, None]*Y
        gradH = W@H-q*H+O/scl*np.sign(H)
        gradient = np.column_stack((gradR*scale2, gradH*scl)).ravel()
        return np.sum(T*T)/4 + np.sum(O*O)/2, gradient

    start = np.zeros((len(Y), Y.shape[1]+1))
    start[:, -1] = axes
    result = minimize(objective, start.ravel(), jac=True, method="L-BFGS-B",
                      options=dict(ftol=1e-19, gtol=1e-11, maxiter=iterations, maxcor=8))
    return objective(result.x, True)


def replay(d, pairs, omit, gap, ratio, initial, end, iterations):
    Y = base_points(d)
    groups = np.array(pairs).reshape((-1, 4))
    axes = np.zeros(len(Y))
    initial, ratio = float(initial), float(ratio)
    scale = np.ones(len(Y))*(initial*ratio**(len(groups)-1))*float(end)
    for k, V in enumerate(groups):
        axes[V] = [1, 1, -1, -1]
        scale[V] = initial*ratio**k
    keep = np.delete(np.arange(len(Y)), np.array(omit, dtype=int))
    h, base = refine(Y[keep], axes[keep], scale[keep], 1/(34-d), float(gap), iterations)
    # Each new pole has last coordinate +/-1 and an independently chosen base projection.
    cost = np.zeros(base.shape[1]+1)
    cost[-1] = 1
    points = base
    for sign in (1, -1):
        lp = linprog(cost, A_ub=np.column_stack((base, -np.ones(len(h)))),
                     b_ub=-sign*h, bounds=(-1, 1), method="highs")
        if not lp.success:
            raise RuntimeError(lp.message)
        projection = lp.x[:-1]
        if d == 22:
            projection -= projection.mean()
        points = np.vstack([points, projection])
    heights = np.append(h, [1, -1])
    if d == 22:
        points += heights[:, None] / np.sqrt(22)
    else:
        points = np.column_stack((points, heights))
    return [[round(float(x)*10**16) for x in a] for a in points]


if __name__ == "__main__":
    settings = json.loads((HERE/"seeds.json").read_text())
    mismatch = []
    for label, params in settings.items():
        rays = replay(int(label.split("-")[0]), **params)
        if rays != json.loads((HERE/f"rows_{label}.json").read_text()):
            mismatch.append(label)
        else:
            print("Integer rays reproduced", label, flush=True)
    if mismatch:
        raise SystemExit(f"Numerical replay drift in {mismatch}")
