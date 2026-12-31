"""CPU ridge on two unit vectors. A fixed isometry spans the zero-sum class plane."""
from archive75 import need

D = 3072
GRID = ("0.0001", "0.001", "0.01", "0.1", "1", "10")


def budget(dim=D):
    need(type(dim) is int and dim > 0, "dimension")
    count = 2 * (dim + 1)
    need(count <= 8192 and 4 * count <= 32768, "parameter cap")
    return dict(scalars=count, bytes=4*count)


def validate(w):
    import numpy as np
    need(w.shape == (D+1, 2) and w.dtype == np.float32 and w.nbytes == budget()["bytes"]
         and np.isfinite(w).all(), "probe storage")
    w.setflags(write=False)
    return w


def coordinates():
    import numpy as np
    return np.array([[1,-1,0], [1,1,-2]], dtype=np.float64) / np.sqrt([[2], [6]])


def predict(x, w):
    import numpy as np
    validate(w)
    need(x.ndim == 2 and x.shape[1] == D and x.dtype == np.float32, "feature shape")
    return (x @ w[:-1] + w[-1]) @ coordinates().astype(np.float32)


def fit(x, labels, v, targets):
    import numpy as np
    budget()
    for a,b,n in ((x,labels,720),(v,targets,150)):
        need(a.shape == (n,D) and a.dtype == np.float32 and np.isfinite(a).all()
             and len(b)==n and set(b)=={0,1,2}, "sample")
        need(np.max(np.abs(np.linalg.norm(a.reshape(-1,D//2),axis=1)-1))<1e-5,"feature norm")
    x64 = x.astype(np.float64)
    y = coordinates().T[labels]
    xm, ym = x64.mean(0), y.mean(0)
    xc, yc = x64-xm, y-ym
    gram = xc @ xc.T
    records, solutions = [], []
    for lam in GRID:
        ridge = float(lam)
        system = gram.copy()
        system.flat[::len(y)+1] += ridge
        alpha = np.linalg.solve(system, yc)
        beta = xc.T @ alpha
        intercept = ym - xm @ beta
        residual = x64 @ beta + intercept - y
        error = max(np.abs(x64.T @ residual + ridge * beta).max(), np.abs(residual.sum(0)).max())
        need(np.isfinite(error) and error < 1e-7, "normal equations")
        w = validate(np.vstack([beta, intercept]).astype(np.float32))
        scores = predict(v, w)
        mse = float(np.mean((scores - (np.eye(3)[targets]-1/3))**2))
        hits = int((scores.argmax(1)==targets).sum())
        records.append(dict(l2=lam, val_correct=hits, val_mse=mse, normal_max_abs=float(error)))
        solutions.append(w)
    chosen = min(range(len(GRID)), key=lambda j:(-records[j]["val_correct"], records[j]["val_mse"], -j))
    return solutions[chosen], dict(grid=records, chosen=GRID[chosen], **budget())
