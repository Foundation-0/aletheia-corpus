"""Thin probes around SciPy/LAPACK routines that record verdicts, exceptions and warnings.

Every probe runs with warnings captured ("always") so that a verdict counts as
silent only when no warning of any category and no exception was raised.
"""
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import warnings  # noqa: E402
from fractions import Fraction  # noqa: E402

import numpy as np  # noqa: E402
import scipy  # noqa: E402
import scipy.linalg as sla  # noqa: E402


def env_record():
    cfg = {}
    try:
        info = np.show_config(mode="dicts")
        lap = info.get("Build Dependencies", {}).get("lapack", {})
        cfg = {"lapack_name": lap.get("name"), "lapack_version": lap.get("version")}
    except Exception as exc:  # pragma: no cover - informational only
        cfg = {"lapack_error": type(exc).__name__}
    cfg.update({"numpy": np.__version__, "scipy": scipy.__version__,
                "openblas_num_threads": os.environ.get("OPENBLAS_NUM_THREADS")})
    return cfg


def to_f64(M):
    """float64 array of a Fraction matrix; Python's int/int division rounds correctly."""
    return np.array([[float(Fraction(x)) for x in row] for row in M], dtype=np.float64)


def digest(*arrays):
    """SHA-256 of the row-major little-endian binary64 bytes of the given arrays."""
    import hashlib
    h = hashlib.sha256()
    for a in arrays:
        h.update(np.ascontiguousarray(a, dtype="<f8").tobytes())
    return h.hexdigest()


def _call(fn):
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        try:
            out, err = fn(), None
        except (np.linalg.LinAlgError, ValueError) as exc:
            out, err = None, type(exc).__name__
    return out, err, sorted({w.category.__name__ for w in caught})


def _hex(x):
    return None if x is None else float(x).hex()


def probe_det(A):
    det, e1, w1 = _call(lambda: sla.det(A))
    lu, e2, w2 = _call(lambda: sla.lu_factor(A, check_finite=True))
    lu_sign = None
    if lu is not None:
        lu_mat, piv = lu
        d = np.diag(lu_mat)
        swaps = int(np.sum(piv != np.arange(len(piv))))
        neg = int(np.sum(d < 0)) + swaps
        lu_sign = 0 if np.any(d == 0) else (-1 if neg % 2 else 1)
    return {"det": _hex(det), "det_err": e1, "det_warn": w1,
            "lu_sign": lu_sign, "lu_err": e2, "lu_warn": w2}


def probe_sym(A):
    w, e1, w1 = _call(lambda: sla.eigh(A, eigvals_only=True, driver="evd"))
    _, e2, w2 = _call(lambda: sla.cholesky(A, lower=True))
    out = {"eigh_min": None if w is None else _hex(w[0]),
           "eigh_absmin": None if w is None else _hex(np.min(np.abs(w))),
           "eigh_err": e1, "eigh_warn": w1,
           "chol_ok": e2 is None, "chol_err": e2, "chol_warn": w2}
    out.update(probe_det(A))
    return out


def probe_kron(A, keep, elim):
    """Float64 Kron reduction: S = A_kk - A_ke solve(A_ee, A_ek); stable iff A_ee > 0 and S > 0."""
    Aee = A[np.ix_(elim, elim)]
    Aek = A[np.ix_(elim, keep)]
    Ake = A[np.ix_(keep, elim)]
    Akk = A[np.ix_(keep, keep)]
    X, e1, w1 = _call(lambda: sla.solve(Aee, Aek))
    if X is None:
        return {"kron_err": e1, "kron_warn": w1}
    S = Akk - Ake @ X
    S = (S + S.T) / 2
    ws, e2, w2 = _call(lambda: sla.eigh(S, eigvals_only=True, driver="evd"))
    we, e3, w3 = _call(lambda: sla.eigh(Aee, eigvals_only=True, driver="evd"))
    return {"kron_S_min": None if ws is None else _hex(ws[0]),
            "kron_Aee_min": None if we is None else _hex(we[0]),
            "kron_err": e1 or e2 or e3, "kron_warn": sorted(set(w1) | set(w2) | set(w3))}


def solve_probes(C, r):
    """Mahalanobis d^2 = r^T C^{-1} r through four production float64 paths."""
    out = {}
    # 1. Cholesky + triangular solve (dpotrf + dtrtrs)
    def chol_path():
        L = sla.cholesky(C, lower=True)
        y = sla.solve_triangular(L, r, lower=True)
        return float(y @ y)
    v, e, w = _call(chol_path)
    out["chol_d2"], out["chol_err"], out["chol_warn"] = _hex(v), e, w
    # 2. cho_factor / cho_solve
    def cho_path():
        cf = sla.cho_factor(C, lower=True)
        x = sla.cho_solve(cf, r)
        return float(r @ x)
    v, e, w = _call(cho_path)
    out["cho_d2"], out["cho_err"], out["cho_warn"] = _hex(v), e, w
    # 3. general solve (LU, dgesv family with rcond check)
    def solve_path():
        x = sla.solve(C, r)
        return float(r @ x)
    v, e, w = _call(solve_path)
    out["solve_d2"], out["solve_err"], out["solve_warn"] = _hex(v), e, w
    # 4. eigen-decomposition (dsyevd): sum (q_i . r)^2 / lambda_i
    def eig_path():
        lam, Q = sla.eigh(C, driver="evd")
        c = Q.T @ r
        return float(np.sum(c * c / lam))
    v, e, w = _call(eig_path)
    out["eig_d2"], out["eig_err"], out["eig_warn"] = _hex(v), e, w
    return out
