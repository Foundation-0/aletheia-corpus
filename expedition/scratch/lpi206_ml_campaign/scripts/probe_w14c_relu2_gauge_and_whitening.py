"""W14-C. Offline, guarded, FP32 native forwards. FP64 operator tests."""
import ast
import hashlib
import importlib.util
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
SOURCE = SCRIPT.with_name("probe_w14a_unembed_scalpel_and_q_inversion.py")
PRIOR = ROOT/"w14a_results.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if sha(SOURCE) != "45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f" or (
        sha(PRIOR) != "12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e"):
    raise ValueError("W14-A pin")
spec = importlib.util.spec_from_file_location("w14a", SOURCE)
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
p, w, w8, np, torch, F, check = a.p, a.w, a.w8, a.np, a.torch, a.F, a.check
SEED, N = 2101403, 128
KL_IDS = [7, a.FOCUS[0]]
ROLES = ("q", "k", "v", "o", "gate", "up", "down")
H = np.ones((1, 1))
while len(H) < N:
    H = np.kron(H, [[1, 1], [1, -1]])
R = np.random.default_rng(SEED).choice([-1, 1], (N, 1))*H/np.sqrt(N)
check(np.allclose(R.T@R, np.eye(N), atol=1e-14), "rotation")


def energy(x):
    return float(np.vdot(x, x))


def peak(x, axis):
    return np.abs(x).max(axis=axis, keepdims=True)


def rtn(x, q=7, axis=1):
    step = peak(x, axis)/q
    return np.rint(x/np.where(step == 0, 1, step))*step


def schur(x, z, q):
    """Dyadic input fold, then compensate each rounded block on its suffix."""
    tiny = 1e-24
    d = np.exp2(np.floor(.5*np.log2((peak(z, 0)+tiny)/(peak(x, 0)+tiny))))
    work, z = x*d, z/d
    check(np.array_equal(work/d, x), "fold")
    h = z.T@z/len(z)
    h += np.eye(N)*(.15*np.trace(h)/N+tiny)
    for i in range(0, N, 16):
        j = i+16
        block = work[:, i:j]
        fixed = rtn(block, q)
        if j < N:
            work[:, j:] += (block-fixed)@np.linalg.solve(h[j:, j:], h[j:, i:j]).T
        block[:] = fixed
    return work/d


def quant(x, mode, z, edge):
    q = 15 if edge else 7
    if mode == "tensor":
        return rtn(x, axis=None)
    if mode == "row":
        return rtn(x)
    if mode == "group16":
        return rtn(x.reshape(-1, 16)).reshape(x.shape)
    if mode == "had":
        return rtn(x@R)@R.T
    if mode == "cat5":
        return rtn(x, q)
    if mode == "dyadic4":
        return schur(x, z, 7)
    if mode == "dyadicCat5":
        return schur(x, z, q)
    raise ValueError(mode)


def rational():
    out = {}
    for k in (1, 2):
        u, d, s, g = Q(3, 5), Q(-4, 7), Q(7, 3), Q(-2, 3) if k == 1 else Q(1)
        y = g*d*u**k
        check(g*(d/s**k)*(u*s)**k == y, "symmetry")
        # Two equiprobable endpoints with exactly the uniform step variance
        # after dividing their second moment by 12.
        linear, finite = [], []
        for i, j in product((-1, 1), repeat=2):
            b, e = i*u/7, j*d/7
            l = g*(d*k*u**(k-1)*b+e*u**k)
            f = g*(d+e)*(u+b)**k-y
            check(f == l+g*(e*k*u**(k-1)*b+(k-1)*(d+e)*b*b), "remainder")
            check(g*(d+e)/s**k*((u+b)*s)**k-y == f, "pullback")
            linear.append(l*l)
            finite.append(str(f))
        mse = sum(linear)/48
        check(mse == (k*k+1)*y*y/(49*12), "uniform variance")
        out[k] = dict(y=str(y), first_mse=str(mse), finite=finite)
    return out


def gauge(x, u, d, gate, k, edge):
    """All arrays are in native coordinates except explicitly scaled weights."""
    z = x@u.T
    act = (lambda t: t*gate) if k == 1 else (lambda t: np.maximum(t, 0)**2)
    b = act(z)
    slope = gate if k == 1 else 2*np.maximum(z, 0)
    y = b@d.T
    den = energy(y)
    U, D = peak(u, 1).ravel(), peak(d, 0).ravel()
    A = ((slope**2).T@(x**2))*np.sum(d*d, axis=0)[:, None]
    B = (b*b).sum(0)
    # Fix the up maximum to 1. Minimum feasible down maximum t is optimal.
    t = max(D*U**k)
    lo, hi = (D/t)**(1/k), 1/U
    m = np.divide(A.sum(1), k*N*t*t*B, out=np.ones_like(B), where=B > 0)
    opt = np.clip(m**(1/(2*k+2)), lo, hi)
    static = (np.sqrt(k)*D/U)**(1/(k+1))
    scales = dict(base=np.ones(N), half=(D/U)**.5, cubic=(np.sqrt(2)*D/U)**(1/3),
                  optimal=opt, dyadic=np.exp2(np.rint(np.log2(static))),
                  down=D**(1/k), activation=1/np.maximum(peak(b, 0).ravel(), 1e-15)**(1/k))
    # Dead calibration channels have zero slope and zero output.
    scales["activation"][B == 0] = 1
    rows = {}
    closure = []
    for label, c in scales.items():
        cp = c**k
        uc, dc = u*c[:, None], d/cp
        bc = act(x@uc.T)
        drift = energy(bc@dc.T-y)/den
        check(drift < 1e-24, ("orbit", drift))
        row = rows[label] = dict(orbit=drift, static=float(sum((U*c)**2+(D/cp)**2)),
                                 c=c.tolist(), methods={})
        for mode in ("channel", "row", "tensor", "group16", "had", "cat5",
                     "dyadic4", "dyadicCat5", "actRow", "actChannel"):
            if mode.startswith("act"):
                # Factor homogeneous channel scales before rounding, including ties.
                aq = rtn(b, axis=0) if mode == "actChannel" else rtn(b*cp)/cp
                diff = (aq-b)@d.T
                loss = energy(diff)/den
                step = peak(b, 0) if mode == "actChannel" else peak(b*cp, 1)/cp
                noise = float(np.sum(np.broadcast_to(step, b.shape)**2*(d*d).sum(0))/(588*den))
                row["methods"][mode] = dict(relative=loss, linear=loss, noise=noise)
                continue
            if mode == "channel":
                uq, dq = rtn(u), rtn(d, axis=0)
            else:
                # Up row/group rounding also commutes with a row multiplier.
                uq = quant(uc, mode, x, edge)/c[:, None] if mode in (
                    "tensor", "dyadic4", "dyadicCat5") else quant(u, mode, x, edge)
                dq = quant(dc, mode, b*cp, edge)*cp
            dz, dd = x@(uq-u).T, dq-d
            db = act(z+dz)-b
            first = (slope*dz)@d.T+b@dd.T
            exact = act(x@uq.T)@dq.T-y
            rem = (db-slope*dz)@d.T+db@dd.T
            closure.append(energy(exact-first-rem)/den)
            rec = row["methods"][mode] = dict(relative=energy(exact)/den, linear=energy(first)/den,
                                               remainder=energy(rem)/den, crossings=int(((z>0)!=(z+dz>0)).sum()))
            if mode in ("channel", "row", "tensor", "group16", "cat5"):
                def bounds(mat, down):
                    if mode == "group16":
                        return np.repeat(peak(mat.reshape(-1, 16), 1), 16, 1).reshape(mat.shape)
                    return peak(mat, None if mode == "tensor" else (0 if down and mode == "channel" else 1))
                q = 15 if mode == "cat5" and edge else 7
                noise = (A*(bounds(uc, False)/c[:, None])**2).sum()
                noise += (B*np.broadcast_to(bounds(dc, True)*cp, d.shape)**2).sum()
                rec["noise"] = float(noise/(12*q*q*den))
    check(max(closure) < 1e-22, ("expansion", max(closure)))
    for metric in ("noise", "relative"):
        for mode in ("channel", "actChannel"):
            vals = [r["methods"][mode][metric] for r in rows.values()]
            check(np.allclose(vals, vals[0], atol=0, rtol=1e-12), mode)
    check(rows["optimal"]["methods"]["tensor"]["noise"] <=
          min(r["methods"]["tensor"]["noise"] for r in rows.values())*(1+1e-10), "tensor optimum")
    check(rows["half" if k == 1 else "cubic"]["static"] <=
          min(r["static"] for r in rows.values())*(1+1e-10), "static optimum")
    best = {mode:min(rows, key=lambda key: rows[key]["methods"][mode]["relative"])
            for mode in rows["base"]["methods"]}
    return dict(rows=rows, best_finite=best, closure=max(closure), energy_per_token=den/len(x), edge=edge)


def paired(x, u, d, g, edge):
    return {name:gauge(x, u, d, g, k, edge) for k, name in enumerate(("swi", "sq"), 1)}


def synthetic():
    rng = np.random.default_rng(SEED)
    x, u, d, g = rng.normal(size=(4, N, N))
    zipf = np.arange(1, N+1, dtype=float)**-.85
    u *= zipf[rng.permutation(N), None]
    d *= zipf[rng.permutation(N)]
    def normalize(t):
        return t*np.sqrt(N/energy(t))
    def polar(t):
        l, _, v = np.linalg.svd(t)
        return l@v
    out = {}
    for key, op in (("zipf", normalize), ("polar", polar)):
        gate = x@op(g).T
        out[key] = paired(x, op(u), op(d), gate/(1+np.exp(-gate)), True)
    return out

