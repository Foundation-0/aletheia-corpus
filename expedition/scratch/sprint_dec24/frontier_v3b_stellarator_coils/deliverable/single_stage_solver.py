"""Single-stage vacuum quasi-axisymmetry solver (the program that produced the coil sets): unknowns = coil dofs + currents + Boozer surfaces (Fourier) + iota.
Units: G = sum of linked J = 1, J = mu0 I/(2 pi), so |B| = 1/R for an axisymmetric field.
Boozer PDE in vacuum: G B/|B|^2 = x_phi + iota x_theta.  Gauss-Newton/LM with exact Jacobians."""
from pathlib import Path
import json, os, sys, time, warnings
import numpy as np
import scipy.linalg as sla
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

warnings.filterwarnings('ignore', category=sla.LinAlgWarning)

class Problem:
    """x = [ per base coil: (J, dofs) ..., per surface: (iota, sdofs) ... ]"""
    def __init__(s, nfp, coils, surfs, opts):
        s.nfp, s.coils, s.surfs = nfp, coils, surfs     # coils: list of shape objects
        s.o = dict(wB=30., wQS=1., kmax=5., dcc=0.1, dcs=0.0, Lmax=1e9, iota=0.42, vols=None, R0=1., wk=.3, wcc=3., wcs=3., wL=1., wa=.01, wmsc=0.002,
                   well=None, wwell=30., wI=0.02, wV=10., wio=10., rot_fix_ring=False, fixiota=True, wtik=0., wpl=0., pltol=0., wJr=0.3, Rmax=2.0, Zmax=1.2)
        s.o.update(opts)
        s.ic = []; i = 0
        for c in coils: s.ic.append(i); i += 1+c.nd
        s.isf = []
        for f in surfs: s.isf.append(i); i += 1+f.nd
        s.n = i
        s.grp = [group(c.kind, nfp) for c in coils]
        # fine distance surface: outermost
    def fine(s):
        if not hasattr(s, '_fc'):
            nf = s.o.get('nfine', 144); s._fc = [Fourier(c.M, nf) if c.kind == 'mod' else Planar(c.M, nf) if c.kind == 'planar' else Ring(nf) if c.kind == 'ring' else c for c in s.coils]
        return s._fc
    def finesurf(s):
        if not hasattr(s, '_fs'):
            ph, th = np.meshgrid(pi/s.nfp*(np.arange(12)+.5)/12, 2*pi*np.arange(24)/24, indexing='ij'); s._fs = s.surfs[0].basis(ph.ravel(), th.ravel())[0]
        return s._fs
    def links(s, x):
        "tuple of Gauss linking numbers base coil vs every other coil copy (48-point, rounded)"
        cs, _ = s.split(x); L = []; ge = []
        if not hasattr(s, '_lc'): s._lc = [Fourier(c.M, 72) if c.kind == 'mod' else Planar(c.M, 72) if c.kind == 'planar' else Ring(72) if c.kind == 'ring' else None for c in s.coils]
        for c, (J, p) in zip(s._lc, cs): ge.append(c.geo(p)[:2] if c else None)
        for i, gi in enumerate(ge):
            if gi is None: continue
            for j in range(i, len(ge)):
                if ge[j] is None: continue
                for k, (S, _) in enumerate(s.grp[j]):
                    if i == j and k == 0: continue
                    Y, Yt = ge[j][0]@S.T, ge[j][1]@S.T; D = gi[0][:, None]-Y[None]; d2 = (D*D).sum(-1)
                    M = gi[1][:, None, :]; cr = np.stack([M[..., 1]*Yt[:, 2]-M[..., 2]*Yt[:, 1], M[..., 2]*Yt[:, 0]-M[..., 0]*Yt[:, 2], M[..., 0]*Yt[:, 1]-M[..., 1]*Yt[:, 0]], -1)
                    L.append(int(np.rint((cr*D).sum(-1).__mul__(d2**-1.5).sum()*(2*pi/72)**2/(4*pi))))
        return tuple(L)
    def split(s, x):
        cs = [(x[i], x[i+1:i+1+c.nd]) for i, c in zip(s.ic, s.coils)]
        sf = [(x[i], x[i+1:i+1+f.nd]) for i, f in zip(s.isf, s.surfs)]
        return cs, sf
    def field(s, P, geos, Js, jac=True):
        """B (n,3), dB/dP (n,3,3), dB/d(coil dofs) list"""
        n = len(P); B = np.zeros((n, 3)); G = np.zeros((n, 3, 3)); JB = []
        for c, g, J, gr in zip(s.coils, geos, Js, s.grp):
            w = 2*pi/c.nq
            if jac: jb = np.zeros((n, 3, 1+c.nd))
            for S, sg in gr:
                if jac:
                    b, A, C = bs(P@S, g[0], g[1], w, True)       # S^T P
                    Bb = sg*(b@S.T); B += J*Bb; jb[:, :, 0] += Bb
                    G -= J*sg*np.einsum('ia,pab,jb->pij', S, A.sum(2), S)
                    M = A.reshape(n*3, -1)@g[3].reshape(-1, c.nd)+C.reshape(n*3, -1)@g[4].reshape(-1, c.nd)
                    jb[:, :, 1:] += J*sg*np.einsum('ia,pad->pid', S, M.reshape(n, 3, c.nd))
                else: B += J*sg*(bs(P@S, g[0], g[1], w)@S.T)
            if jac: JB.append(jb)
        return (B, G, JB) if jac else B
    def residual(s, x, jac=True):
        o = s.o; cs, sf = s.split(x); R = []; JJ = []; s.info = info = {}
        geos = [c.geo(p) for c, (J, p) in zip(s.coils, cs)]; Js = [c[0] for c in cs]
        def add(r, rows):       # rows: list of (col slice, array)
            r = np.atleast_1d(r); R.append(r)
            if jac:
                M = np.zeros((len(r), s.n))
                for sl, a in rows: M[:, sl] += a
                JJ.append(M)
        # normalisation: linked current sum
        lk = [2*s.nfp if c.kind in ('mod', 'planar') else 0 for c in s.coils]
        lk = [l if getattr(c, 'link', True) else 0 for l, c in zip(lk, s.coils)]
        if any(lk): add((np.dot(lk, Js)-1)*30, [(i, np.array([[30.*l]])) for i, l in zip([slice(i, i+1) for i in s.ic], lk)])
        fqs = []; Us = []; dUs = []; bres = []
        P_outer = None
        for k, (f, (io, d)) in enumerate(zip(s.surfs, sf)):
            i0 = s.isf[k]; N = f.np
            X = (f.X@d); Xp = f.Xp@d; Xt = f.Xt@d
            if k == 0: P_outer = X
            out = s.field(X, geos, Js, jac)
            B = out[0] if jac else out
            b = np.linalg.norm(B, axis=1); bh = B/b[:, None]; T = Xp+io*Xt
            sc = o['wB']/np.sqrt(3*N)
            r = (b[:, None]*T-bh)*sc; bres.append(np.sqrt(np.mean(r**2)*3)/o['wB']*np.sqrt(N*3)/1)
            Bm = b.reshape(f.nph, f.nth); rf = (-np.arange(f.nth)) % f.nth; qs = Bm.mean(0); qs = .5*(qs+qs[rf]); nq = (Bm-qs).ravel(); b0 = 1.
            sq = o['wQS']/np.sqrt(N)/b0; fqs.append(np.sqrt(np.mean(nq**2)/np.mean(b**2)))
            U = np.mean(b**-2); Us.append(U)
            if jac:
                G, JB = out[1], out[2]
                # derivative wrt B then chain
                def chain(dB, dT=None):
                    db = np.einsum('pi,pid->pd', bh, dB)
                    dr = T[:, :, None]*db[:, None]-dB/b[:, None, None]+bh[:, :, None]*db[:, None]/b[:, None, None]
                    if dT is not None: dr = dr+b[:, None, None]*dT
                    m = db.reshape(f.nph, f.nth, -1); mm_ = m.mean(0); m = (m-.5*(mm_+mm_[rf])).reshape(N, -1)
                    return dr.reshape(3*N, -1)*sc, m*sq, -2*np.mean(db/b[:, None]**3, axis=0)
                rows1, rows2, dU = [], [], []
                for i, c, jb in zip(s.ic, s.coils, JB):
                    a1, a2, a3 = chain(jb); sl = slice(i, i+1+c.nd); rows1.append((sl, a1)); rows2.append((sl, a2)); dU.append((sl, a3))
                dBs = np.einsum('pij,pjd->pid', G, f.X)
                a1, a2, a3 = chain(dBs, f.Xp+io*f.Xt); sl = slice(i0+1, i0+1+f.nd); rows1.append((sl, a1)); rows2.append((sl, a2)); dU.append((sl, a3))
                rows1.append((slice(i0, i0+1), (b[:, None]*Xt).reshape(-1, 1)*sc)); dUs.append(dU)
            else: rows1 = rows2 = None
            add(r.ravel(), rows1); add(nq*sq, rows2)
            # volume label (V=1/3 int x.n) ; use V = -/+ int over half period * 2nfp
            nrm = np.cross(Xp, Xt); dA = (2*pi/f.nth)*(pi/s.nfp/f.nph)*2*s.nfp/3
            V = -np.sum(X*nrm)*dA; info.setdefault('V', []).append(V)
            wv = o['wV']/o['vols'][k]
            if jac:
                dV = -dA*(np.einsum('pi,pid->d', nrm, f.X)+np.einsum('pi,pid->d', np.cross(Xt, X), f.Xp)+np.einsum('pi,pid->d', np.cross(X, Xp), f.Xt))
                add((V-o['vols'][k])*wv, [(slice(i0+1, i0+1+f.nd), dV[None]*wv)])
            else: add((V-o['vols'][k])*wv, None)
            if o['fixiota'] and k == 0: add((io-o['iota'])*o['wio'], [(slice(i0, i0+1), np.array([[o['wio']]]))])
            if k == 0 and o.get('fixR0', True): add((d[0]-o['R0'])*o['wio'], [(slice(i0+1, i0+2), np.array([[o['wio']]]))])
        info['fqs'] = fqs; info['bres'] = bres; info['iota'] = [io for io, _ in sf]
        info['well'] = [1-U/Us[-1] for U in Us]
        if o['well'] is not None:
            g = Us[0]/Us[-1]-1+o['well']
            if g > 0:
                w = o['wwell']
                rows = [(sl, (w*a/Us[-1])[None]) for sl, a in dUs[0]]+[(sl, (-w*Us[0]/Us[-1]**2*a)[None]) for sl, a in dUs[-1]] if jac else None
                add(g*w, rows)
        # --- coil engineering (fine sampling)
        fc = s.fine(); geos = [c.geo(p) for c, (J, p) in zip(fc, cs)]
        ks = []; Ls = []; allX = []
        for c, g, i in zip(fc, geos, s.ic):
            if c.kind in ('mono', 'tf'): ks.append(0.); Ls.append(0.); continue
            X, X1, X2 = g[:3]; sp = np.linalg.norm(X1, axis=1); cr = np.cross(X1, X2); cn = np.linalg.norm(cr, axis=1)
            kap = cn/sp**3; L = sp.mean()*2*pi; ks.append(kap.max()); Ls.append(L); sl = slice(i+1, i+1+c.nd); q = c.nq
            if c.kind == 'ring':
                J, (Rr, Zr) = cs[len(ks)-1]; add(J*o['wJr'], [(slice(i, i+1), np.array([[o['wJr']]]))])
                for v, lim, off in ((Rr, o['Rmax'], 1), (Zr, o['Zmax'], 2), (-Zr, 0., 2)):
                    if v > lim: add((v-lim)*10, [(slice(i+off, i+off+1), np.array([[10. if v is not Zr or off == 1 or lim > 0 else 10.]])*(1 if lim > 0 else -1))])
                continue
            if o['wpl'] > 0 and c.kind == 'mod' and (o.get('plmask') is None or o['plmask'][len(ks)-1]):
                Y = X-X.mean(0); nv = np.linalg.svd(Y, full_matrices=False)[2][2]; h = Y@nv; rm = np.sqrt(np.mean(h**2)); info.setdefault('np', []).append(rm)
                if rm > o['pltol']:       # residual: excess rms out-of-plane (envelope theorem => exact gradient)
                    w = o['wpl']/np.sqrt(q)*(1-o['pltol']/rm)
                    add(h*w, [(sl, w*np.einsum('i,qid->qd', nv, g[3]-g[3].mean(0)))] if jac else None)
            if jac:
                dsp = np.einsum('qi,qid->qd', X1, g[4])/sp[:, None]
                dcr = np.cross(g[4], X2[:, :, None], axis=1)+np.cross(X1[:, :, None], g[5], axis=1)
                dk = np.einsum('qi,qid->qd', cr, dcr)/(cn*sp**3)[:, None]-3*(kap/sp)[:, None]*dsp
                dL = 2*pi*dsp.mean(0)
            h = kap-o['kmax']; m = h > 0
            if m.any():
                w = o['wk']/np.sqrt(q)*3; add(h[m]*w, [(sl, dk[m]*w)] if jac else None)
            w = o['wmsc']*np.sqrt(1/q); add(kap*w, [(sl, dk*w)] if jac else None)
            h = L-o['Lmax']
            if h > 0: add(h*o['wL'], [(sl, dL[None]*o['wL'])] if jac else None)
            w = o['wa']/np.sqrt(q); add((sp/L*2*pi-1)*w, [(sl, w*2*pi*(dsp/L-sp[:, None]*dL[None]/L**2))] if jac else None)
        # all copies
        cop = []
        for ci, (c, g, gr) in enumerate(zip(fc, geos, s.grp)):
            if c.kind in ('mono', 'tf'): continue
            for gi, (S, _) in enumerate(gr): cop.append((ci, gi, S, g[0]@S.T))
        dmin = 9.; 
        for ci, (c, g) in enumerate(zip(fc, geos)):
            if c.kind in ('mono', 'tf'): continue
            for (cj, gj, S, Y) in cop:
                if cj < ci or (cj == ci and gj == 0): continue
                D = g[0][:, None]-Y[None]; d2 = np.einsum('abi,abi->ab', D, D)
                j = d2.argmin(1); dd = np.sqrt(d2[np.arange(c.nq), j]); dmin = min(dmin, dd.min())
                # points of ci against cj, and cj against ci
                h = o['dcc']-dd; m = np.nonzero(h > 0)[0]
                if len(m):
                    w = o['wcc']/np.sqrt(c.nq)*3; u = D[m, j[m]]/dd[m, None]
                    rows = [(slice(s.ic[ci]+1, s.ic[ci]+1+c.nd), -w*np.einsum('mi,mid->md', u, g[3][m])),
                            (slice(s.ic[cj]+1, s.ic[cj]+1+s.coils[cj].nd), w*np.einsum('mi,ia,mad->md', u, S, geos[cj][3][j[m]]))] if jac else None
                    add(h[m]*w, rows)
        dcs = 9.
        if not cop: cop = [(0, 0, np.eye(3), np.full((1, 3), 99.))]
        f = s.surfs[0]; sl0 = slice(s.isf[0]+1, s.isf[0]+1+f.nd); fX = s.finesurf(); X = fX@sf[0][1]
        allY = np.concatenate([Y for *_, Y in cop]); own = np.concatenate([np.full(len(Y), k) for k, (*_, Y) in enumerate(cop)]); idx = np.concatenate([np.arange(len(Y)) for *_, Y in cop])
        d2 = ((X[:, None]-allY[None])**2).sum(-1)
        j = d2.argmin(1); dd = np.sqrt(d2[np.arange(len(X)), j]); dcs = dd.min()
        h = o['dcs']-dd; m = np.nonzero(h > 0)[0]
        if len(m):
            w = o['wcs']/np.sqrt(len(X))*3; u = (X[m]-allY[j[m]])/dd[m, None]; r = h[m]*w
            if jac:
                M = np.zeros((len(m), s.n)); M[:, sl0] = -w*np.einsum('mi,mid->md', u, fX[m])
                for a, (mm, jj) in enumerate(zip(m, j[m])):
                    ci, gi, S, _ = cop[own[jj]]; g = geos[ci]
                    M[a, s.ic[ci]+1:s.ic[ci]+1+s.coils[ci].nd] += w*(u[a]@S)@g[3][idx[jj]]
                R.append(r); JJ.append(M)
            else: R.append(r)
        info.update(kmax=ks, L=Ls, dcc=dmin, dcs=dcs, J=Js)
        # current balance
        md = [i for i, c in enumerate(s.coils) if c.kind in ('mod', 'planar')]
        for i in md:
            t = 1/(2*s.nfp*len(md)); w = o['wI']/t; add((Js[i]-t)*w, [(slice(s.ic[i], s.ic[i]+1), np.array([[w]]))])
        R = np.concatenate(R)
        return (R, np.vstack(JJ)) if jac else R
    def lm(s, x, nit=100, tol=1e-9, verbose=1, mask=None, lam=1e-3, tmax=1e9):
        free = np.ones(s.n, bool) if mask is None else mask
        lk0 = s.links(x) if s.o.get('barrier', True) and any(c.kind in ('mod', 'planar') for c in s.coils) else None
        r, J = s.residual(x); f = r@r; nu = 2.; t0 = time.time(); small = 0; info = s.info
        J = J[:, free]; A = J.T@J; g = J.T@r; D = np.maximum(A.diagonal(), 1e-8)
        for it in range(nit):
            D = np.maximum(D*.9, A.diagonal())
            try: dx = -sla.solve(A+lam*np.diag(D+1e-9), g, assume_a='pos')
            except Exception: lam *= 4; continue
            xn = x.copy(); xn[free] += dx; rn = s.residual(xn, False); fn = rn@rn
            pred = -(2*g@dx+dx@(A@dx)); rho = (f-fn)/pred if pred > 0 else -1
            if fn < f and lk0 is not None and s.links(xn) != lk0: fn = np.inf; rho = -1     # topological barrier
            if fn < f:
                rel = (f-fn)/f; x = xn; r, J = s.residual(x); info = s.info; f = r@r; J = J[:, free]; A = J.T@J; g = J.T@r
                lam *= max(1/5, 1-(2*rho-1)**3); nu = 2.; small = small+1 if rel < tol else 0
                if small > 5: break
            else:
                lam *= nu; nu *= 2
                if lam > 1e12: break
            if verbose and it % verbose == 0: print(it, 'f=%.4e lam=%.1e' % (f, lam), s.fmt(info), '%.0fs' % (time.time()-t0), flush=True)
            if time.time()-t0 > tmax: break
        s.info = info
        return x, f
    def fmt(s, i):
        return 'fqs=%s bres=%.1e io=%s kmax=%.2f L=%.2f dcc=%.3f dcs=%.3f well=%.4f' % (','.join('%.2e' % a for a in i['fqs']), max(i['bres']), ','.join('%.4f' % a for a in i['iota']),
            max([k for k, c in zip(i['kmax'], s.coils) if c.kind != 'ring'], default=0), sum(l for l, c in zip(i['L'], s.coils) if c.kind != 'ring'), i['dcc'], i['dcs'], i['well'][0])

def circ_init(nc, nfp, M, nq, R0=1., r=0.5):
    out = []
    for k in range(nc):
        a = (k+.5)*pi/(nfp*nc); c = Fourier(M, nq); p = np.zeros((3, 2*M+1)); rr = np.array([cos(a), sin(a)])
        # current direction such that B_phi>0: loop orientation e_R -> then -Z  (R=R0+r cos t, Z=-r sin t)?  sign fixed by test
        p[0, 0], p[1, 0] = R0*rr; p[0, 1], p[1, 1] = r*rr; p[2, M+1] = -r
        out.append((c, np.concatenate([[1/(2*nfp*nc)], p.ravel()])))
    return out


def problem(st):
    mk = {'mod': Fourier, 'planar': Planar}; return Problem(st['nfp'], [mk[k](M, 64) for k, M in st['shapes']], [Surf(st['nfp'], *s) for s in st['surfaces']], st['options']), np.array(st['x'])

def states(): return json.loads((Path(__file__).resolve().parent/'coils'/'solver_states.json').read_text())

def selfcheck():
    "shipped optimum: Jacobian against central differences, and distance from stationarity"
    ok = True
    for n, st in states().items():
        p, x = problem(st); r, J = p.residual(x); f = p.fmt(p.info); v = np.random.default_rng(1).normal(size=p.n); q = Problem(p.nfp, p.coils, p.surfs, dict(p.o, kmax=99., dcc=0., dcs=0., Lmax=99., well=None, wpl=0.)); _, Jq = q.residual(x)
        fd = (q.residual(x+1e-6*v, False)-q.residual(x-1e-6*v, False))/2e-6; e = abs(fd-Jq@v).max()/abs(Jq@v).max(); g = np.linalg.norm(J.T@r)/np.linalg.norm(r)/np.linalg.norm(J); ok &= e < 1e-6
        print('  %-24s objective %.3e  Jacobian error %.0e  |J^T r|/(|J||r|) %.0e  %s' % (n, r@r, e, g, f))
    return ok

def rerun(name, sec=60.):
    p, x = problem(states()[name]); x, f = p.lm(x, 4000, verbose=5, tmax=sec, tol=1e-6); print('final objective %.4e  ' % f+p.fmt(p.info)); return 0


if __name__ == '__main__': sys.exit(0 if selfcheck() else 1)
