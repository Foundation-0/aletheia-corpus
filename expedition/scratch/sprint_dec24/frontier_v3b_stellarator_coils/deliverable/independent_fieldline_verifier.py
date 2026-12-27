#!/usr/bin/env python3
"""Independent 3D Biot-Savart field-line verifier.  Input: raw coil filament points + currents (JSON) and nothing else.
ZERO code shared with the optimizer: tangents come from an FFT of the points, surfaces are never assumed, and every
physics number (iota, V'', |B| Boozer spectrum, volume, clearance) is measured on DOP853 field lines.

Boozer spectrum from a field line (vacuum): phi_B = (1/G) int B.dl, theta_B = iota phi_B, so B along the line is
quasi-periodic with frequencies m*iota - n*nfp.  A C-infinity weighted Birkhoff average (WBA) isolates each line
super-algebraically fast; f_QS^2 = (<B^2> - sum_m |B_{m,0}|^2) / <B^2> then needs no list of symmetry-breaking modes."""
from pathlib import Path
import json, sys, time
import numpy as np
from scipy.integrate import solve_ivp
MU0_4PI = 1e-7
TWOPI = 2*np.pi


class Coils:
    def __init__(self, data, npts=None):
        self.nfp = data['nfp']; self.names = [c['name'] for c in data['coils']]
        self.I = np.array([c['current_A'] for c in data['coils']], float); self.X = []; self.T = []; self.T2 = []
        for c in data['coils']:
            p = np.array(c['points_m'], float); n = len(p); h = np.fft.rfft(p, axis=0)
            m = npts or n
            H = np.zeros((m//2+1, 3), complex); k = min(len(h), len(H)); H[:k] = h[:k]*(m/n)
            w = 1j*np.arange(m//2+1)[:, None]
            self.X.append(np.fft.irfft(H, m, axis=0)); self.T.append(np.fft.irfft(w*H, m, axis=0)); self.T2.append(np.fft.irfft(w*w*H, m, axis=0))
        self.m = m; X = np.concatenate(self.X)
        t = np.concatenate([i*q for i, q in zip(self.I, self.T)])*(MU0_4PI*TWOPI/m)
        self.Xa, self.ta, self.txX, self.X2 = X, t, np.cross(t, X), np.sum(X*X, 1)

    def B(self, P):
        """B = sum t x (P-X)/|P-X|^3 = (g t) x P - g (t x X), g=|P-X|^-3"""
        r2 = np.sum(P*P, 1)[:, None]+self.X2-2*(P@self.Xa.T)
        g = 1/(r2*np.sqrt(r2))
        a = g@self.ta; b = g@self.txX
        return np.stack([a[:, 1]*P[:, 2]-a[:, 2]*P[:, 1]-b[:, 0], a[:, 2]*P[:, 0]-a[:, 0]*P[:, 2]-b[:, 1], a[:, 0]*P[:, 1]-a[:, 1]*P[:, 0]-b[:, 2]], 1)


def rhs_factory(C):
    def rhs(phi, y):
        n = len(y)//4; R, Z = y[:n], y[n:2*n]; c, s = np.cos(phi), np.sin(phi)
        B = C.B(np.stack([R*c, R*s, Z], 1)); BR = B[:, 0]*c+B[:, 1]*s; Bp = -B[:, 0]*s+B[:, 1]*c; h = R/Bp
        return np.concatenate([h*BR, h*B[:, 2], h*np.sum(B*B, 1), h])        # R', Z', (int B.dl)', (int dl/B)'
    return rhs


def trace(C, R, Z, turns, nper, rtol=1e-10, atol=1e-12, phi0=0.):
    R = np.atleast_1d(np.array(R, float)); Z = np.atleast_1d(np.array(Z, float)); n = len(R)
    t = phi0+np.arange(int(round(turns*nper))+1)*TWOPI/nper
    s = solve_ivp(rhs_factory(C), (t[0], t[-1]), np.concatenate([R, Z, np.zeros(2*n)]), method='DOP853', t_eval=t, rtol=rtol, atol=atol)
    if not s.success: raise RuntimeError(s.message)
    y = s.y.reshape(4, n, -1)
    return t, y[0], y[1], y[2], y[3], s.nfev


def find_axis(C, R, Z=0., sym=True):
    """Newton on the return map (one field period if symmetric, else a full turn)"""
    turns = 1/C.nfp if sym else 1.; x = np.array([R, Z])
    for _ in range(12):
        h = 1e-5; _, r, z, *_ = trace(C, x[0]+np.array([0, h, 0, -h, 0]), x[1]+np.array([0, 0, h, 0, -h]), turns, int(round(1/turns)), 1e-11, 1e-13)
        f = np.array([r[0, -1], z[0, -1]])-x
        M = np.array([[r[1, -1]-r[3, -1], r[2, -1]-r[4, -1]], [z[1, -1]-z[3, -1], z[2, -1]-z[4, -1]]])/(2*h)
        d = np.linalg.solve(M-np.eye(2), -f); x = x+d
        if np.abs(d).max() < 1e-12: break
    return x


def bump(n):
    t = (np.arange(n)+.5)/n; w = np.exp(-1/(t*(1-t))); return w/w.sum()


def analyse_line(t, R, Z, chi, U, Rax, Zax, G, nper, nfp, mmax=12):
    """weighted-Birkhoff diagnostics of one line"""
    n = len(t)-1; th = np.unwrap(np.arctan2(Z-Zax, R-Rax)); dt = t[1]-t[0]
    inc = -np.diff(th)/dt                            # sign: measured clockwise/anticlockwise handled by abs below
    w = bump(n); iota = w@inc
    h = n//2; i1, i2 = bump(h)@inc[:h], bump(h)@inc[-h:]
    dU = np.diff(U)/dt*TWOPI; V1 = w@dU
    return iota, abs(i1-i2), V1


def poincare_residual(r, z, alpha, K=16):
    """Cross-validated misfit of puncture points from one smooth closed curve (r,z)(alpha), alpha = iota*phi (rotation-conjugate
    angle, so no star-shape assumption).  This finite residual cannot exclude islands between the traced lines."""
    k = np.arange(1, K+1); A = np.hstack([np.ones((len(r), 1)), np.cos(np.outer(alpha, k)), np.sin(np.outer(alpha, k))]); tr = np.arange(len(r)) % 3 != 0
    y = np.stack([r, z], 1); c = np.linalg.lstsq(A[tr], y[tr], rcond=None)[0]
    return np.sqrt(np.mean(np.sum((A[~tr]@c-y[~tr])**2, 1)))


def boozer_fqs(C, t, R, Z, chi, G, iota, mmax=12, nmodes=3, nfp=2):
    """f_QS and leading B_mn from |B| sampled along one line, WBA in phi_B = chi/G"""
    P = np.stack([R*np.cos(t), R*np.sin(t), Z], 1)[:-1]; Bv = C.B(P); b = np.sqrt(np.sum(Bv**2, 1)); pB = chi[:-1]/G
    Bp = -Bv[:, 0]*np.sin(t[:-1])+Bv[:, 1]*np.cos(t[:-1]); jac = R[:-1]*b*b/Bp/G          # dphi_B/dphi
    s = pB/pB[-1]; s = np.clip(s, 1e-9, 1-1e-9); w = np.exp(-1/(s*(1-s)))*jac; w /= w.sum()
    # secular iota per phi_B equals iota per phi (both advance 2 pi per turn on average)
    m2 = w@(b*b); proj = lambda f: w@(b*np.exp(-1j*f*pB)); proj1 = lambda f: w@np.exp(-1j*f*pB)
    Bm = np.array([proj(m*iota) for m in range(mmax+1)]); qs = abs(Bm[0])**2+2*np.sum(np.abs(Bm[1:])**2)
    br = []
    for n in range(-nmodes, nmodes+1):
        if n == 0: continue
        for m in range(0, 7):
            if m == 0 and n < 0: continue
            if abs(proj1(m*iota-n*nfp)) > 1e-3: continue            # line too short to separate this mode from B_00 (near-resonant iota)
            br.append((2*abs(proj(m*iota-n*nfp)), m, n))
    br.sort(reverse=True)
    # QA part removed pointwise -> peak symmetry-breaking amplitude along the line
    qa = np.real(Bm[0])+2*np.real(sum(Bm[m]*np.exp(1j*m*iota*pB) for m in range(1, mmax+1)))
    return dict(fqs=float(np.sqrt(max(m2-qs, 0)/m2)), B00=float(abs(Bm[0])), B10=float(2*abs(Bm[1])), max_break=float(np.abs(b-qa).max()/abs(Bm[0])),
                worst=[(round(float(a/abs(Bm[0])), 7), m, n) for a, m, n in br[:3]])


def coil_metrics(C):
    k, L, npn = [], [], []
    for X, T, T2 in zip(C.X, C.T, C.T2):
        sp = np.linalg.norm(T, axis=1); k.append((np.linalg.norm(np.cross(T, T2), axis=1)/sp**3).max()); L.append(sp.mean()*TWOPI)
        Y = X-X.mean(0); npn.append(np.linalg.svd(Y, compute_uv=False)[2]/np.sqrt(len(Y)))
    nc = len(C.X); dcc = 9e9; link = 0
    for i in range(nc):
        for j in range(i+1, nc):
            D = C.X[i][:, None]-C.X[j][None]; d2 = np.sum(D*D, -1); dcc = min(dcc, np.sqrt(d2.min()))
            g = np.einsum('abi,abi->ab', np.cross(C.T[i][:, None], C.T[j][None]), D)/d2**1.5
            link = max(link, abs(round(g.sum()*(TWOPI/C.m)**2/(4*np.pi))))
    return dict(kappa_max=float(max(k)), kappa_each=[float(v) for v in k], length_total=float(sum(L)), length_max=float(max(L)), nonplanar_rms=[float(v) for v in npn], coil_coil_min=float(dcc), max_linking_number=int(link), n_coils=nc)


def coil_force(C, a=0.05):
    """max |dF/dl| (N/m), full Biot-Savart with the circular-section regularised kernel r^2 -> r^2 + a^2/sqrt(e) on the self term"""
    f = 0.; X, t = C.Xa, C.ta
    for i, (Xi, Ti) in enumerate(zip(C.X, C.T)):
        D = Xi[:, None]-X[None]; r2 = np.sum(D*D, -1); r2[:, i*C.m:(i+1)*C.m] += a*a/np.sqrt(np.e)
        B = np.einsum('abi,ab->ai', np.cross(t[None], D), r2**-1.5); u = Ti/np.linalg.norm(Ti, axis=1)[:, None]
        f = max(f, np.linalg.norm(np.cross(C.I[i]*u, B), axis=1).max())
    return float(f)


def verify(data, turns=200, scan_turns=50, nper=32, full=True):
    t0 = time.time(); C = Coils(data); nfp = C.nfp; F = Coils(data, 2*C.m); out = dict(name=data['name'])
    st = data['fieldline_start_R_m']
    ax = find_axis(C, 2*st[0]-st[1]); out['axis_R'], out['axis_Z'] = float(ax[0]), float(ax[1])
    G = MU0_4PI*2*np.sum(np.abs(C.I)*np.array([1. if c.get('links_axis', True) else 0. for c in data['coils']])); out['G_Tm'] = float(G)
    R0 = np.concatenate([[ax[0]], st]); t, R, Z, chi, U, nfev = trace(C, R0, 0*R0+ax[1], turns, nper)
    # G is measured, not assumed: secular rate of int B.dl on the axis
    Gm = bump(len(t)-1)@(np.diff(chi[0])/(t[1]-t[0])); out['G_measured'] = float(Gm)
    lines = []; pts_outer = None
    for j in range(1, len(R0)):
        io, dig, V1 = analyse_line(t, R[j], Z[j], chi[j], U[j], R[0], Z[0], Gm, nper, nfp)
        q = nper//nfp; res = max(poincare_residual(R[j, k::q], Z[j, k::q], io*t[k::q]) for k in (0, q//2, q//4))
        # volume from the puncture curves on all sampled planes of a field period
        V = 0.; Ac = 0.
        for k in range(q):
            r, z = R[j, k::q], Z[j, k::q]; o = np.argsort(np.mod(io*t[k::q], TWOPI)); r, z = r[o], z[o]; z2, r2 = np.roll(z, -1), np.roll(r, -1)
            V += abs(np.sum((r*r+r*r2+r2*r2)/6*(z2-z)))*TWOPI/q; Ac += abs(np.sum((r+r2)/2*(z2-z)))/q
        d = boozer_fqs(C, t, R[j], Z[j], chi[j], Gm, io, nfp=nfp)
        a = np.sqrt(Ac/np.pi); Rm = V/(TWOPI*Ac); d.update(R_start=float(R0[j]), iota=float(abs(io)), iota_halves_diff=float(dig), Vprime=float(V1), volume=float(V), a_eff=float(a), R_major=float(Rm), aspect=float(Rm/a), island_bound=float(res))
        lines.append(d)
    V0 = bump(len(t)-1)@(np.diff(U[0])/(t[1]-t[0])*TWOPI); out['Vprime_axis'] = float(V0); out['lines'] = lines
    out['well_percent'] = float(100*(1-lines[-1]['Vprime']/V0)); out['turns'] = turns; out['nfev'] = int(nfev)
    # outer-surface clearance and quadrature check on the traced surface itself
    Pz = np.stack([R[-1]*np.cos(t), R[-1]*np.sin(t), Z[-1]], 1)[:4000]
    d2 = np.sum(Pz**2, 1)[:, None]+F.X2-2*Pz@F.Xa.T; out['coil_plasma_min'] = float(np.sqrt(d2.min()))
    b1, b2 = C.B(Pz[:500]), F.B(Pz[:500]); out['quadrature_rel_err'] = float(np.abs(b1-b2).max()/np.abs(b2).max())
    out.update(coil_metrics(F)); out['force_max_MN_per_m'] = coil_force(F)/1e6
    if full:        # radial iota scan: plateaus = islands
        rs = ax[0]+(st[-1]-ax[0])*np.linspace(.08, 1.08, 15); tt, Rr, Zr, ch, Uu, _ = trace(C, np.append(ax[0], rs), np.zeros(16)+ax[1], scan_turns, 16, 1e-8, 1e-10)
        prof = [analyse_line(tt, Rr[j], Zr[j], ch[j], Uu[j], Rr[0], Zr[0], Gm, 16, nfp)[:2] for j in range(1, 16)]
        out['scan_r'] = [float(v) for v in rs-ax[0]]; out['scan_iota'] = [float(abs(p[0])) for p in prof]; out['scan_digits'] = [float(p[1]) for p in prof]
    out['seconds'] = round(time.time()-t0, 1)
    return out


def show(o):
    print('== %s  axis R=%.6f  G=%.6f T m  coils=%d  L_tot=%.2f  kmax=%.3f  dcc=%.4f  dcp=%.4f  link=%d  F=%.2f MN/m  quad=%.1e  well=%.3f%%  (%.0fs, nfev %d)' % (o['name'], o['axis_R'], o['G_measured'], o['n_coils'], o['length_total'], o['kappa_max'], o['coil_coil_min'], o['coil_plasma_min'], o['max_linking_number'], o['force_max_MN_per_m'], o['quadrature_rel_err'], o['well_percent'], o['seconds'], o['nfev']))
    for l in o['lines']: print('   A=%6.3f iota=%.6f (halves %.0e) fQS=%.3e maxbreak=%.2e V\'=%.6f island<%.1e  worst(B/B00,m,n)=%s' % (l['aspect'], l['iota'], l['iota_halves_diff'], l['fqs'], l['max_break'], l['Vprime'], l['island_bound'], l['worst']))


def certify(o):
    """what must hold for a coil set to count as verified; a magnetic hill is reported, not hidden"""
    L = o['lines']; e = L[-1]
    return {'ampere  |G - mu0 sum(I)/2pi|/G < 1e-4': abs(o['G_measured']/o['G_Tm']-1) < 1e-4, 'quadrature 2x < 1e-5': o['quadrature_rel_err'] < 1e-5, 'nested surfaces: misfit < 1e-3 on every line': max(l['island_bound'] for l in L) < 1e-3,
            'iota converged: halves agree < 1e-3': max(l['iota_halves_diff'] for l in L) < 1e-3, "well: V'(edge) < V'(axis)": o['well_percent'] > 0, "V' falls on every step outward": all(a > b for a, b in zip([o['Vprime_axis']]+[l['Vprime'] for l in L], [l['Vprime'] for l in L])), 'edge f_QS < 1%': e['fqs'] < .01, 'coils unlinked': o['max_linking_number'] == 0}


def _job(f): return verify(json.loads(Path(f).read_text()))


if __name__ == '__main__':
    import glob, os
    from multiprocessing import Pool
    here = os.path.dirname(os.path.abspath(__file__)); files = sys.argv[1:] or [f for f in sorted(glob.glob(os.path.join(here, 'coils', '*.json'))) if 'solver_states' not in f]; res = []
    with Pool(min(8, len(files))) as p:
        for r in p.imap(_job, files):
            show(r); c = certify(r); r['certificates'] = c; res.append(r); io = r['scan_iota']
            print('   iota scan, 15 radii out to 1.08 a: %.4f .. %.4f, worst half-to-half drift %.1e' % (min(io), max(io), max(r['scan_digits'])))
            print('   holds: %d of %d%s' % (sum(c.values()), len(c), ''.join('\n   DOES NOT HOLD: '+k for k, v in c.items() if not v)), flush=True)
    if not sys.argv[1:]: (Path(here)/'verification_results.json').write_text(json.dumps(res, indent=1, default=float))
