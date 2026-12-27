#!/usr/bin/env python3
"""Head-to-head coil evaluation from raw filament JSON: geometry, Biot-Savart quadrature convergence, clearance, and a
Monte Carlo test with random three-dimensional coil displacements.  Units: R0 = 1 m, B0 = 1 T; lengths scale with R0.

    python3 -I -B coil_optimizer_and_biot_savart.py evaluate            table for every coil set
    python3 -I -B coil_optimizer_and_biot_savart.py montecarlo          displaced-coil test (field lines re-traced)
    python3 -I -B coil_optimizer_and_biot_savart.py optimize NAME SEC   re-run the single-stage solver from a shipped set

The tracer here is a fixed-step RK4 in cylindrical angle.  It shares no code with independent_fieldline_verifier.py."""
from pathlib import Path
import glob, json, os, sys, time
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ORDER = ['new_8coil', 'new_8coil_wide', 'hybrid_4planar_4shaped', 'baseline_16coil_k5', 'baseline_16coil_k3', 'baseline_two_stage_16coil', 'baseline_two_stage_8coil']
MU = 4e-7*np.pi


def load(name): return json.loads((Path(HERE)/'coils'/(name+'.json')).read_text())


def coil_arrays(d, n=None):
    "positions, dX/dt, d2X/dt2 on n uniform nodes (trigonometric interpolation of the stored points)"
    P = np.array([c['points_m'] for c in d['coils']], float); N = P.shape[1]; n = n or N; k = np.fft.fftfreq(N, 1/N); t = 2*np.pi*np.arange(n)/n
    c = np.fft.fft(P, axis=1)/N; c[:, N//2] = 0 if N % 2 == 0 else c[:, N//2]; E = np.exp(1j*np.outer(t, k)); f = lambda w: np.real(np.einsum('tk,ckx->ctx', E, c*w[None, :, None]))
    return f(np.ones(N)), f(1j*k), f(-k*k), np.array([c_['current_A'] for c_ in d['coils']], float)


def sources(X, T, I): return X.reshape(-1, 3), (MU/4/np.pi*2*np.pi/X.shape[1]*I[:, None, None]*T).reshape(-1, 3)


def bfield(P, S, w):
    "B = sum w x (P - S)/|P - S|^3"
    dx, dy, dz = (P[:, j, None]-S[None, :, j] for j in range(3)); r2 = dx*dx+dy*dy+dz*dz; g = 1/(r2*np.sqrt(r2))
    return np.stack([((w[:, 1]*dz-w[:, 2]*dy)*g).sum(1), ((w[:, 2]*dx-w[:, 0]*dz)*g).sum(1), ((w[:, 0]*dy-w[:, 1]*dx)*g).sum(1)], 1)


def rk4(S, w, R, Z, turns, nst=48):
    "returns R, Z, |B|, chi = int B.dl on every step; phi is the independent variable"
    h = 2*np.pi/nst; y = np.stack([R, Z, 0*R]); out = []; bb = []
    def f(p, y):
        c, s = np.cos(p), np.sin(p); B = bfield(np.stack([y[0]*c, y[0]*s, y[1]], 1), S, w); Bp = B[:, 1]*c-B[:, 0]*s; g = y[0]/Bp; b2 = (B*B).sum(1)
        return np.stack([g*(B[:, 0]*c+B[:, 1]*s), g*B[:, 2], g*b2]), np.sqrt(b2)
    for j in range(turns*nst+1):
        p = j*h; k1, b = f(p, y); out.append(y); bb.append(b)
        k2, _ = f(p+h/2, y+h/2*k1); k3, _ = f(p+h/2, y+h/2*k2); k4, _ = f(p+h, y+h*k3); y = y+h/6*(k1+2*k2+2*k3+k4)
        if not np.all(np.isfinite(y)) or np.abs(y[1]).max() > 1 or y[0].min() < .4 or y[0].max() > 1.9: return None
    o = np.array(out); return o[:, 0], o[:, 1], np.array(bb), o[:, 2]


def quality(R, Z, b, chi, nst):
    """per line (column 0 is the axis): iota from the winding about the traced axis, and f_QS = rms of the part of |B| that is not a
    function of theta alone, by weighted least squares on cos/sin(m theta), theta = iota chi / <dchi/dphi>"""
    n = len(R)-1; t = np.arange(n)/n+.5/n; w = np.exp(-1/(t*(1-t))); w /= w.sum(); G = w@np.diff(chi[:, 0])*nst/2/np.pi; res = []
    for j in range(1, R.shape[1]):
        a = np.unwrap(np.arctan2(Z[:, j]-Z[:, 0], R[:, j]-R[:, 0])); io = abs(w@np.diff(a))*nst/2/np.pi
        pB = chi[:-1, j]/G; wt = w*np.diff(chi[:, j]); wt /= wt.sum(); m = np.arange(1, 9); A = np.hstack([np.ones((n, 1)), np.cos(np.outer(pB*io, m)), np.sin(np.outer(pB*io, m))]); q = np.sqrt(wt)[:, None]
        r = b[:-1, j]-A@np.linalg.lstsq(A*q, b[:-1, j]*q[:, 0], rcond=None)[0]
        # surface quality: punctures at phi = 0 against a smooth closed curve in the winding angle, cross-validated
        rr, zz = R[:-1:nst, j], Z[:-1:nst, j]; al = np.arange(len(rr))*2*np.pi*io; M = np.hstack([np.ones((len(rr), 1))]+[f(np.outer(al, np.arange(1, 9))) for f in (np.cos, np.sin)]); tr = np.arange(len(rr)) % 4 != 0; y = np.stack([rr, zz], 1)
        c = np.linalg.lstsq(M[tr], y[tr], rcond=None)[0]; res.append((io, np.sqrt(wt@r**2/(wt@b[:-1, j]**2)), np.sqrt(np.mean(np.sum((M[~tr]@c-y[~tr])**2, 1)))))
    return np.array(res)


def surface_points(d, turns=50, nst=48, X=None):
    X_, T_, _, I = coil_arrays(d); S, w = sources(X_, T_, I); st = d['fieldline_start_R_m'][-1]; o = rk4(S, w, np.array([d['axis_R_m'], st]), np.zeros(2), turns, nst); p = np.arange(turns*nst+1)*2*np.pi/nst
    return np.stack([o[0][:, 1]*np.cos(p), o[0][:, 1]*np.sin(p), o[1][:, 1]], 1), o


def evaluate(name):
    d = load(name); X, T, T2, I = coil_arrays(d, 192); sp = np.linalg.norm(T, axis=2); cr = np.linalg.norm(np.cross(T, T2), axis=2); kap = cr/sp**3; L = sp.mean(1)*2*np.pi
    kf = coil_arrays(d, 768); spf = np.linalg.norm(kf[1], axis=2); kapf = np.linalg.norm(np.cross(kf[1], kf[2]), axis=2)/spf**3
    npl = [np.linalg.svd(x-x.mean(0), compute_uv=False)[2]/np.sqrt(len(x)) for x in X]; nc = len(X)
    cc = min(np.sqrt(((X[a][:, None]-X[b][None])**2).sum(-1).min()) for a in range(nc) for b in range(a+1, nc))
    P, o = surface_points(d); S = X.reshape(-1, 3); cp = min(np.sqrt(((P[j:j+300, None]-S[None])**2).sum(-1).min()) for j in range(0, len(P), 300))
    B = [bfield(P[::7], *sources(*[v for k, v in enumerate(coil_arrays(d, n)) if k != 2])) for n in (48, 96, 192)]; nm = np.linalg.norm(B[2], axis=1).min()
    qual = quality(*o, 48)[0]; tot = np.abs(kapf*spf).mean(1)*2*np.pi
    return dict(name=name, coils=nc, types=len(set(c['type'] for c in d['coils'])), planar=int(sum(v < 1e-3 for v in npl)), kmax=float(kapf.max()), Ltot=float(L.sum()), Lmax=float(L.max()), dcc=float(cc), dcp=float(cp),
                bend2=float((kapf**2*spf).mean(1).sum()*2*np.pi), I_MA=float(np.abs(I).max()/1e6), IL=float((np.abs(I)*L).sum()/1e6), total_curvature_min=float(tot.min()), q48=float(np.abs(B[0]-B[2]).max()/nm), q96=float(np.abs(B[1]-B[2]).max()/nm), iota=float(qual[0]), fqs=float(qual[1]))


def displaced(a):
    """one Monte Carlo sample.  Every coil gets its own random displacement: harmonics 0..3 of the coil parameter with amplitude 1/(1+m),
    normalised so the expected rms 3D displacement along each coil is sigma (units of R0)."""
    name, sigma, seed = a; d = load(name); X, T, _, I = coil_arrays(d, 64); rng = np.random.default_rng([seed, 7]); nq = X.shape[1]; t = 2*np.pi*np.arange(nq)/nq; m = np.arange(4); am = 1/(1.+m); nr = np.sqrt(3*np.sum(am**2))
    c, s = rng.normal(size=(2, len(X), 4, 3))*am[None, None, :, None]*sigma/nr
    dX = np.einsum('tm,cmx->ctx', np.cos(np.outer(t, m)), c)+np.einsum('tm,cmx->ctx', np.sin(np.outer(t, m)), s); dT = np.einsum('tm,cmx->ctx', -np.sin(np.outer(t, m))*m, c)+np.einsum('tm,cmx->ctx', np.cos(np.outer(t, m))*m, s)
    S, w = sources(X+dX, T+dT, I); ax, st = d['axis_R_m'], d['fieldline_start_R_m']; y = np.array([ax, 0.])
    for _ in range(5):          # axis of the displaced field: Newton on the one-turn map
        h = 1e-4; o = rk4(S, w, y[0]+np.array([0, h, 0]), y[1]+np.array([0, 0, h]), 1, 36)
        if o is None: return name, sigma, seed, None
        e = np.stack([o[0][-1], o[1][-1]]); M = (e[:, 1:]-e[:, :1])/h; dy = np.linalg.solve(M-np.eye(2), y-e[:, 0]); y = y+dy
        if abs(dy).max() < 1e-9: break
    R = np.concatenate([[y[0]], y[0]+(np.array([st[1], st[-1]])-ax)]); o = rk4(S, w, R, np.full(3, y[1]), 80, 36)
    return name, sigma, seed, None if o is None else quality(*o, 36).tolist()


def montecarlo(names=('new_8coil', 'baseline_16coil_k3', 'baseline_16coil_k5', 'baseline_two_stage_16coil'), sigmas=(2e-3, 5e-3, 1e-2), ns=12, procs=8):
    jobs = [(n, s, k) for n in names for s in sigmas for k in range(ns)]; out = {}
    with Pool(procs) as p:
        for n, s, k, r in p.imap_unordered(displaced, jobs): out.setdefault((n, s), []).append(r)
    print('Displaced coils, %d samples per cell, 80 turns, lines at half and full radius. Pass = both lines confined, surface misfit < 5e-3 R0, edge f_QS < 1%%.' % ns); res = []
    for n in names:
        for s in sigmas:
            v = out[n, s]; g = [r for r in v if r is not None] or [[[np.nan]*3]*2]; f = np.array([r[1][1] for r in g]); mis = np.array([max(r[0][2], r[1][2]) for r in g]); io = np.array([r[1][0] for r in g]); ok = sum((f < .01) & (mis < 5e-3))
            res.append(dict(name=n, sigma=s, samples=ns, confined=sum(r is not None for r in v), passed=int(ok), fqs_median=float(np.median(f)), fqs_max=float(f.max()), misfit_median=float(np.median(mis)), misfit_max=float(mis.max()), iota_edge_range=[float(io.min()), float(io.max())]))
            print('  %-28s sigma/R0=%.1e  confined %2d/%d  pass %2d/%d  f_QS median %.2f%% max %.2f%%  misfit median %.1e max %.1e  iota_edge %.4f..%.4f' % (n, s, sum(r is not None for r in v), ns, ok, ns, 100*np.median(f), 100*f.max(), np.median(mis), mis.max(), io.min(), io.max()), flush=True)
    return res


def table(rows):
    print('%-28s %5s %5s %6s %6s %7s %6s %7s %7s %7s %7s %8s %8s %8s' % ('coil set', 'coils', 'types', 'planar', 'kmax', 'L_tot', 'L_max', 'd_cc', 'd_cp', 'int k2', 'sum IL', 'q(48)', 'q(96)', 'f_QS'))
    for r in rows: print('%-28s %5d %5d %6d %6.3f %7.2f %6.2f %7.4f %7.4f %7.1f %7.2f %8.1e %8.1e %7.3f%%' % (r['name'], r['coils'], r['types'], r['planar'], r['kmax'], r['Ltot'], r['Lmax'], r['dcc'], r['dcp'], r['bend2'], r['IL'], r['q48'], r['q96'], 100*r['fqs']))


def main():
    a = sys.argv[1:] or ['evaluate']; names = [n for n in ORDER if os.path.exists(os.path.join(HERE, 'coils', n+'.json'))]
    if a[0] == 'optimize':
        import importlib.util; sp_ = importlib.util.spec_from_file_location('single_stage_solver', os.path.join(HERE, 'single_stage_solver.py')); m = importlib.util.module_from_spec(sp_); sp_.loader.exec_module(m); return m.rerun(a[1], float(a[2]) if len(a) > 2 else 60.)
    if a[0] == 'montecarlo':
        r = montecarlo(); (Path(HERE)/'montecarlo_results.json').write_text(json.dumps(r, indent=1)); return 0
    with Pool(min(8, len(names))) as p: rows = p.map(evaluate, names)
    table(rows); bad = [r['name'] for r in rows if r['q96'] > 1e-5 or r['total_curvature_min'] < 2*np.pi-1e-9]
    print('quadrature: stored 96-point sets against 2x refinement, largest relative field error on the plasma surface %.1e' % max(r['q96'] for r in rows)); print('Fenchel check int kappa ds >= 2 pi on every coil:', 'PASS' if not bad else 'FAIL '+str(bad)); return 1 if bad else 0


if __name__ == '__main__': sys.exit(main())
