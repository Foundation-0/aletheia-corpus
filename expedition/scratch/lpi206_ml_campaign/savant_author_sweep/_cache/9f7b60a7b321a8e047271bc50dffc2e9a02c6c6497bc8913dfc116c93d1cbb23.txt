"""
Months with direction words, done the way a ring needs it.

Every ordered pair carries BOTH words: Mar is 'medium later' than Jan and also
'far before' Jan (the long way round). near = 1 month, medium = 2-3, far = 4+.

A phrase is not a fixed shift (that provably collapses on a ring). Each of the
six phrases gets a free 10x10 linear map M:   x_j ~ M[phrase] @ x_i
The fit is NOT told that the maps are turns, or that 'before' undoes 'later'.
"""
import numpy as np
from scipy.optimize import minimize

n, DIM = 12, 10
idx = np.arange(n)
FWD = (idx[None, :] - idx[:, None]) % n                 # months forward from i to j
HOP = np.minimum(FWD, n - FWD).astype(float)
COARSE = np.select([HOP <= 1, HOP <= 3, HOP <= 6], [1.0, 2.5, 5.0]) * (HOP > 0)
word = lambda f: np.select([f <= 1, f <= 3], [0, 1], 2)  # near / medium / far
PH = ["near later", "medium later", "far later", "near before", "medium before", "far before"]
PAIRS = []                                               # (phrase, i-array, j-array)
ii, jj = np.where(FWD > 0)
later, before = word(FWD[ii, jj]), 3 + word(n - FWD[ii, jj])
for p in range(6):
    m = (later == p) | (before == p)
    PAIRS.append((ii[m], jj[m]))
iu = np.triu_indices(n, 1)


def best_maps(X):
    return [np.linalg.lstsq(X[a], X[b], rcond=1e-8)[0].T for a, b in PAIRS]


def rel_loss(X, Ms):
    """sum |x_j - M x_i|^2 and its gradient in X (maps held fixed)."""
    L, G = 0.0, np.zeros_like(X)
    for (a, b), M in zip(PAIRS, Ms):
        r = X[b] - X[a] @ M.T
        L += (r ** 2).sum()
        np.add.at(G, b, 2 * r)
        np.add.at(G, a, -2 * r @ M)
    return L, G


def stress(X):
    d = X[iu[0]] - X[iu[1]]
    Ln = np.linalg.norm(d, axis=1) + 1e-12
    r = Ln - COARSE[iu]
    G = np.zeros_like(X)
    c = (2 * r / Ln)[:, None] * d
    np.add.at(G, iu[0], c); np.add.at(G, iu[1], -c)
    return (r ** 2).sum(), G


def fit(seed, use_distance=True, use_direction=True, lam=1.0):
    rng = np.random.default_rng(seed)

    def f(x):
        X = x.reshape(n, DIM)
        Xc = X - X.mean(0)
        L, G = 0.0, np.zeros_like(X)
        if use_direction:
            l, g = rel_loss(Xc, best_maps(Xc))
            g = g - g.mean(0)
            if use_distance:
                L += lam * l; G += lam * g
            else:                       # no length scale: fix it by total variance
                v = (Xc ** 2).sum()
                L += l / v; G += g / v - l / v ** 2 * 2 * Xc
        if use_distance:
            l, g = stress(X); L += l; G += g
        return L, G.ravel()

    res = minimize(f, rng.normal(size=n * DIM), jac=True, method="L-BFGS-B",
                   options=dict(maxiter=20000, maxfun=40000, ftol=1e-15, gtol=1e-10))
    X = res.x.reshape(n, DIM); X = X - X.mean(0)
    return X, best_maps(X)


def describe(X, Ms):
    U, S, Vt = np.linalg.svd(X, full_matrices=False)
    Y = U[:, :2] * S[:2]
    share = (S[:2] ** 2).sum() / (S ** 2).sum()
    th = np.arctan2(Y[:, 1], Y[:, 0]); d = np.diff(np.r_[th, th[0]])
    step = np.arctan2(np.sin(d), np.cos(d))
    r = np.linalg.norm(Y, axis=1)
    order_ok = bool(abs(step.sum()) > 6 and (np.sign(step) == np.sign(step.sum())).all())
    even = bool(share > 0.95 and r.std() / r.mean() < 0.05 and order_ok
                and np.abs(np.abs(step) - 2 * np.pi / n).max() < 0.15)
    sgn = np.sign(step.sum())           # report turns with 'later' as positive
    turns = []
    for M in Ms:
        B = Vt[:2] @ M @ Vt[:2].T       # the map inside the layout plane
        turns.append((sgn * np.degrees(np.arctan2(B[1, 0] - B[0, 1], B[0, 0] + B[1, 1])),
                      np.sqrt(abs(np.linalg.det(B)))))
    return dict(Y=Y, share=share, even=even, order_ok=order_ok, axis_ratio=S[1] / S[0],
                turns=turns, Vt=Vt)


if __name__ == "__main__":
    # 1) the shift model with BOTH words on every pair: does it still collapse?
    from coarse_relations import phrase_layout
    LAB1 = np.where(FWD > 0, word(FWD), -1); LAB2 = np.where(FWD > 0, 3 + word(n - FWD), -1)
    X = np.random.default_rng(0).normal(size=(n, DIM))
    mag = np.array([1, 2.5, 5, 1, 2.5, 5.0])
    for _ in range(300):
        Xn = np.zeros_like(X)
        for LAB in (LAB1, LAB2):
            a, b = np.where(LAB >= 0); lab = LAB[a, b]
            R = np.zeros((6, DIM)); np.add.at(R, lab, X[b] - X[a])
            R /= np.bincount(lab, minlength=6)[:, None].clip(1)
            R *= (mag / (np.linalg.norm(R, axis=1) + 1e-300))[:, None]
            np.add.at(Xn, b, R[lab]); np.add.at(Xn, a, -R[lab])
        X = Xn / (4 * n)
    print("shift model, both words per pair: largest coordinate after fitting = %.2e" % np.abs(X).max())

    for name, kw in [("direction words only", dict(use_distance=False)),
                     ("distance + direction words", dict())]:
        out = [describe(*fit(s, **kw)) for s in range(20)]
        print(f"\n{name}:  PC1+2 share median {np.median([o['share'] for o in out]):.3f}"
              f" | right cyclic order {sum(o['order_ok'] for o in out)}/20"
              f" | even circle {sum(o['even'] for o in out)}/20"
              f" | short/long axis median {np.median([o['axis_ratio'] for o in out]):.2f}"
              f" (range {min(o['axis_ratio'] for o in out):.2f}-{max(o['axis_ratio'] for o in out):.2f})")
        T = np.array([o["turns"] for o in out if o["order_ok"]])
        for p, nm in enumerate(PH):
            print(f"   {nm:14s} turn {np.median(T[:, p, 0]):7.1f} deg   scale {np.median(T[:, p, 1]):.2f}")
