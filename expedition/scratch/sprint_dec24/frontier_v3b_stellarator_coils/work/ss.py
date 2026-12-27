"""Single-stage vacuum QA solver: unknowns = coil dofs + currents + Boozer surfaces (Fourier) + iota.
Units: G = sum of linked J = 1, J = mu0 I/(2 pi), so |B| = 1/R for an axisymmetric field.
Boozer PDE in vacuum: G B/|B|^2 = x_phi + iota x_theta.  Gauss-Newton/LM with exact Jacobians."""
import numpy as np, time
from numpy import cos, sin, pi
F = np.diag([1., -1., -1.])
def rotz(a): return np.array([[cos(a), -sin(a), 0], [sin(a), cos(a), 0], [0, 0, 1.]])

class Fourier:                      # general modular coil: x_i(t)=a_i0+sum a_il cos lt + b_il sin lt
    kind = 'mod'
    def __init__(s, M, nq):
        s.M, s.nq = M, nq; s.t = t = 2*pi*np.arange(nq)/nq
        l = np.arange(1, M+1)
        s.P = np.hstack([np.ones((nq, 1)), cos(np.outer(t, l)), sin(np.outer(t, l))])
        s.D = np.hstack([np.zeros((nq, 1)), -l*sin(np.outer(t, l)), l*cos(np.outer(t, l))])
        s.D2 = np.hstack([np.zeros((nq, 1)), -l*l*cos(np.outer(t, l)), -l*l*sin(np.outer(t, l))])
        s.nd = 3*(2*M+1)
        e = np.eye(3)
        f = lambda A: np.einsum('qb,ij->qijb', A, e).reshape(nq, 3, -1)   # dof order (j,b)
        s.J0, s.J1, s.J2 = f(s.P), f(s.D), f(s.D2)
    def geo(s, p):
        c = p.reshape(3, -1).T
        return s.P@c, s.D@c, s.D2@c, s.J0, s.J1, s.J2

class Planar:                       # planar coil: centre, two angles, r(t) Fourier of order M
    kind = 'planar'
    def __init__(s, M, nq):
        s.M, s.nq = M, nq; s.t = t = 2*pi*np.arange(nq)/nq
        l = np.arange(1, M+1)
        s.P = np.hstack([np.ones((nq, 1)), cos(np.outer(t, l)), sin(np.outer(t, l))])
        s.D = np.hstack([np.zeros((nq, 1)), -l*sin(np.outer(t, l)), l*cos(np.outer(t, l))])
        s.D2 = np.hstack([np.zeros((nq, 1)), -l*l*cos(np.outer(t, l)), -l*l*sin(np.outer(t, l))])
        s.nd = 5+2*M+1
    def frame(s, a, b):
        ca, sa, cb, sb = cos(a), sin(a), cos(b), sin(b)
        e1 = np.array([-sb*ca, -sb*sa, cb]); e2 = np.array([sa, -ca, 0.])      # n x e1 with n=(cb ca, cb sa, sb)
        e1a = np.array([sb*sa, -sb*ca, 0.]); e1b = np.array([-cb*ca, -cb*sa, -sb])
        e2a = np.array([ca, sa, 0.])
        return e1, e2, e1a, e1b, e2a
    def geo(s, p):
        c, a, b, rc = p[:3], p[3], p[4], p[5:]
        e1, e2, e1a, e1b, e2a = s.frame(a, b)
        t = s.t; C, S = cos(t), sin(t)
        r, r1, r2 = s.P@rc, s.D@rc, s.D2@rc
        # radius curves u=r cos, v=r sin and derivatives (linear in rc)
        U = [s.P*C[:, None], s.D*C[:, None]-s.P*S[:, None], s.D2*C[:, None]-2*s.D*S[:, None]-s.P*C[:, None]]
        V = [s.P*S[:, None], s.D*S[:, None]+s.P*C[:, None], s.D2*S[:, None]+2*s.D*C[:, None]-s.P*S[:, None]]
        out, Js = [], []
        for k in range(3):
            u, v = U[k]@rc, V[k]@rc
            X = np.outer(u, e1)+np.outer(v, e2)
            J = np.zeros((s.nq, 3, s.nd))
            if k == 0:
                X = X+c; J[:, :, :3] = np.eye(3)
            J[:, :, 3] = np.outer(u, e1a)+np.outer(v, e2a); J[:, :, 4] = np.outer(u, e1b)
            J[:, :, 5:] = U[k][:, None, :]*e1[None, :, None]+V[k][:, None, :]*e2[None, :, None]
            out.append(X); Js.append(J)
        return (*out, *Js)

class Ring:                         # axisymmetric ring pair (R, +-Z)
    kind = 'ring'
    def __init__(s, nq): s.nq = nq; s.t = 2*pi*np.arange(nq)/nq; s.nd = 2
    def geo(s, p):
        C, S = cos(s.t), sin(s.t); o = 0*C
        E = [np.stack([C, S, o], 1), np.stack([-S, C, o], 1), np.stack([-C, -S, o], 1)]
        X = [p[0]*e for e in E]; X[0] = X[0]+np.array([0, 0, p[1]])
        J = [np.zeros((s.nq, 3, 2)) for _ in range(3)]
        for k in range(3): J[k][:, :, 0] = E[k]
        J[0][:, 2, 1] = 1
        return (*X, *J)

class Mono:                         # coil-free harmonic field: fictitious monopoles at fixed exterior points (Phi odd under stellarator flip)
    kind = 'mono'
    def __init__(s, pts, tik=1e-4): s.p, s.nd, s.nq, s.tik = pts, len(pts), 1, tik
    def geo(s, q): return (q,)*6
class TF:                           # ideal 1/R field
    kind = 'tf'
    def __init__(s): s.nd, s.nq = 0, 1
    def geo(s, q): return (q,)*6

def group(kind, nfp):
    if kind == 'ring': return [(np.eye(3), 1.), (F, -1.)]
    return [(rotz(2*pi*k/nfp)@S, s) for k in range(nfp) for S, s in ((np.eye(3), 1.), (F, -1.))]

def bs(P, X, Xt, w, jac=False):
    """field of a unit-J closed curve at P: (1/2) int dl x r/r^3; jac -> dB/dX(q), dB/dX'(q)"""
    r = P[:, None, :]-X[None]
    r2 = np.einsum('pqi,pqi->pq', r, r); i3 = r2**-1.5
    cr = np.cross(np.broadcast_to(Xt[None], r.shape), r)
    f = 0.5*w
    B = f*np.einsum('pqi,pq->pi', cr, i3)
    if not jac: return B
    # dB = f[ dXt x r i3 - Xt x dX i3 + 3 (Xt x r)(r.dX) i5 ]
    i5 = i3/r2
    A = 3*f*np.einsum('pqi,pqj->piqj', cr*i5[..., None], r)
    t = f*i3[..., None]*Xt[None]
    # -(t x dX)_i = -eps_ijk t_j dX_k
    A[:, 0, :, 2] -= t[..., 1]; A[:, 0, :, 1] += t[..., 2]
    A[:, 1, :, 0] -= t[..., 2]; A[:, 1, :, 2] += t[..., 0]
    A[:, 2, :, 1] -= t[..., 0]; A[:, 2, :, 0] += t[..., 1]
    u = f*i3[..., None]*r
    C = np.zeros_like(A)
    # (dXt x u)_i = eps_ijk dXt_j u_k
    C[:, 0, :, 1] += u[..., 2]; C[:, 0, :, 2] -= u[..., 1]
    C[:, 1, :, 2] += u[..., 0]; C[:, 1, :, 0] -= u[..., 2]
    C[:, 2, :, 0] += u[..., 1]; C[:, 2, :, 1] -= u[..., 0]
    return B, A, C

class Surf:
    """stellarator-symmetric Boozer surface x(phi,theta), rotating-frame Fourier"""
    def __init__(s, nfp, M, N, nph=None, nth=None, full=False):
        s.nfp, s.M, s.N = nfp, M, N
        s.mc = [(0, n) for n in range(N+1)]+[(m, n) for m in range(1, M+1) for n in range(-N, N+1)]
        s.ms = s.mc[1:]
        nph = nph or N+3; nth = nth or 2*M+3
        s.nph, s.nth = nph, nth
        if full: ph = 2*pi/nfp*np.arange(nph)/nph
        else: ph = pi/nfp*(np.arange(nph)+0.5)/nph           # half period, midpoint
        th = 2*pi*np.arange(nth)/nth
        PH, TH = np.meshgrid(ph, th, indexing='ij'); s.ph, s.th = PH.ravel(), TH.ravel()
        s.nc = len(s.mc); s.nd = 3*s.nc-2
        s.X, s.Xp, s.Xt = s.basis(s.ph, s.th)
        s.np = len(s.ph)
    def basis(s, ph, th):
        mc = np.array(s.mc); ms = np.array(s.ms)
        ac = np.outer(th, mc[:, 0])-s.nfp*np.outer(ph, mc[:, 1]); as_ = np.outer(th, ms[:, 0])-s.nfp*np.outer(ph, ms[:, 1])
        n = len(ph); nc = s.nc
        def pack(xh, yh, zh, cp, sp):
            A = np.zeros((n, 3, s.nd))
            A[:, 0, :nc] = xh*cp; A[:, 0, nc:2*nc-1] = -yh*sp
            A[:, 1, :nc] = xh*sp; A[:, 1, nc:2*nc-1] = yh*cp
            A[:, 2, 2*nc-1:] = zh
            return A
        c, S = cos(ac), sin(as_); cp, sp = cos(ph)[:, None], sin(ph)[:, None]
        nn, mm = s.nfp*mc[:, 1], mc[:, 0]; ns, mss = s.nfp*ms[:, 1], ms[:, 0]
        X = pack(c, S, S, cp, sp)
        Xp = pack(sin(ac)*nn, -cos(as_)*ns, -cos(as_)*ns, cp, sp)+pack(c, S, 0*S, -sp, cp)
        Xt = pack(-sin(ac)*mm, cos(as_)*mss, cos(as_)*mss, cp, sp)
        return X, Xp, Xt
    def fit(s, fun):
        """fit dofs to callable x(ph,th)->(n,3) by projection"""
        y = fun(s.ph, s.th)
        return np.linalg.lstsq(s.X.reshape(-1, s.nd), y.ravel(), rcond=None)[0]
