#!/usr/bin/env python3
"""White-box tests of the original implementation. Separate from audit_verifier.py.
Run with a NumPy interpreter. This file deliberately exercises the study code.
"""
import json
import math
from pathlib import Path
import runpy
import numpy as np

ROOT = Path(__file__).resolve().parent
S = runpy.run_path(str(ROOT/'coupled_ccd_solver.py'))


def periodic(grid, count, duty, reverse, se='LPSCl', j=7.5, period=.1, hard=1):
    """Newton shooting. Propagate the derivative of each step wrt the initial gap."""
    case = S['make_case'](se,25,10e-6,1e-7,5e6,harden=hard)
    op = S['ops'](grid)
    n = op.N
    gaps = slice(2*n+op.M,3*n+op.M)
    base = S['solve'](j,case,grid)
    sk = S['skin_loads'](case,op)
    z = base['z'][0].copy()
    z[:n] = np.exp(z[:n])
    first = base['w']
    on = (1-(1-duty)*reverse)/duty
    plan = [(j*on,duty*period/count)]*count+[(j*reverse,(1-duty)*period/count)]*count
    for it in range(12):
        width = first
        sensitivity = np.eye(n)
        K, dtimes, min_w, min_p = [], [], 1., 1e12
        for current,dt in plan:
            old = (width,dt)
            z, aux, residual = S['newton'](z,current,case,op,sk,old,j,signed=True)
            A = S['residual'](z,current,case,op,sk,old,j,signed=True)[1]
            rhs = np.zeros((len(z),n))
            rhs[:n] = -S['F']/(S['VLI']*j*dt)*(op.Ihat@sensitivity)
            sensitivity = np.linalg.solve(A,rhs)[gaps]*1e-8
            width = aux['w']
            min_w = min(min_w,float(min(width)))
            min_p = min(min_p,float(min(aux['p'])))
            K.append(math.sqrt(case['a'])*float(op.kvec@(aux['p']+aux['tc']))/base['K'])
            dtimes.append(dt)
        error = float(max(abs(width-first)))/case['w0']
        if error < 1e-10:
            return dict(grid=grid, steps_per_phase=count, duty=duty, off_ratio=reverse,
                        se=se, j_mA_cm2=j/10, period_s=period, harden=hard,
                        closure=error, shooting_iterations=it+1, peak=max(K),
                        mean=float(np.dot(K,dtimes))/period, min_gap_nm=min_w*1e9,
                        min_p_MPa=min_p/1e6, K_dc=base['K'])
        first = first+np.linalg.solve(np.eye(n)-sensitivity,width-first)
    raise RuntimeError("periodic shooting failed")


def inspect(rows):
    x = np.arange(0,1,1e-5)
    h = S['hbar'](np.sqrt(1-x))/2/np.sqrt(1-x)
    report = dict(mouth=float(h[0]), minimum=float(min(h)), argmin=float(x[h.argmin()]),
                  tip={str(t):float(S['hbar'](math.sqrt(t))[0]/math.sqrt(8/math.pi))
                       for t in [0,1e-6,1e-4,.01]})
    gaps = []
    for skin in rows['skins']:
        se,name = skin['se'],skin['design']
        joint = next(r for r in rows['joint'] if r['design']==name and r['se']==se and r['T']==20)
        stack = joint['sigma']*1e6
        c = S['design'](name,se,20,20e-6,stack)
        x0,x1 = skin['x'][:2]
        probes = [x0+(x1-x0)*i/100 for i in range(1,101)]
        f,a = min((S['floor_ccd'](dict(c,a=a))/10,a*1e6) for a in probes)
        op = S['ops']()
        w = c['w0']+c['a']/c['Ep']*(op.U@np.full(op.N,stack))-S['skin_loads'](c,op)[0]
        gaps.append(dict(material=se,design=name,um=a,floor=f,reported=joint['joint'],
                         min_static_free_gap_nm=float(min(w))*1e9))
    return dict(weight=report, first_interval=gaps)




def retry(c):
    """Re-use the converged coarse fields if the fine Newton start failed."""
    import types
    original = S['solve']
    def warm(j,case,grid,z0=None):
        try:
            return original(j,case,grid,z0)
        except S['CheckError']:
            r = original(j,case,S['GRID'])
            op,a = S['ops'](grid),S['ops'](S['GRID'])
            old = r['z'][0]
            y = a.grid.card(op.grid.x)
            z = np.r_[y@old[:a.N], y@old[a.N:2*a.N], np.interp(op.sf,a.sf,r['je']/j),
                      y@(r['w']/1e-8),old[-1]]
            return original(j,case,grid,(z,r['z'][1],op.N))
    f = S['ccd']
    search = types.FunctionType(f.__code__, dict(f.__globals__,solve=warm),f.__name__,f.__defaults__)
    return search(c,S['FINE'])


def jacobian_checks():
    out = []
    for signed in (False,True):
        c = S['design']("soft_interlayer","LLZO",25,10e-6,5e6)
        op = S['ops']()
        sk = S['skin_loads'](c,op)
        dc = S['solve'](25.,c)
        z = dc['z'][0].copy()
        if signed:
            z[:op.N] = np.exp(z[:op.N])
            z[:op.N:3] *= -1
        def fun(x):
            return S['residual'](x,-3. if signed else 25.,c,op,sk,
                                 (dc['w'],.01) if signed else None,25.,signed)
        A = fun(z)[1]
        indices = [0,op.N,2*op.N,2*op.N+op.M,len(z)-1,len(z)]
        err = []
        for a,b in zip(indices,indices[1:]):
            worst = 0.
            for i in range(len(z)):
                e = np.zeros_like(z)
                e[i] = 1e-5
                derivative = (fun(z+e)[0][a:b]-fun(z-e)[0][a:b])/2e-5
                worst = max(worst,float(max(abs(derivative-A[a:b,i])))/max(1.,float(max(abs(A[a:b,i])))))
            err.append(worst)
        out.append(dict(signed=signed,errors=err))
    return out


def grid_audit(rows):
    # Recompute all CCDs on the study's fine grid, including the censored cases.
    cases = [(r,r["a"],25,5.,r["harden"],r) for r in rows["flaw"]]
    cases.extend((r,20,r["T"],r["sigma"],h,r[f"coupled_x{h}"]) for r in rows["joint"] for h in (1,10))
    report, retries = [], []
    for row,um,T,mpa,h,old in cases:
        name,se = row["design"],row["se"]
        c = S["design"](name,se,T,um*1e-6,mpa*1e6)
        c.update(harden=h,A=S["creep_A"](c["T"],h))
        label = [name,se,um,T,mpa,h]
        try:
            j,r = S["ccd"](c,S["FINE"])
        except S['CheckError'] as e:
            j,r = retry(c)
            retries.append(dict(case=label,initial_error=str(e),K=float(r["K"])))
        roof = c["sigma"]+S['F']/S['VLI']*(S['eta_bv'](r['j'],c)+r['j']*(c['R_surf']+r['x']/c['kappa']))
        w = r["w"][np.argsort(r["x"])]
        report.append(dict(case=label,old=old['ccd'],fine=None if math.isinf(j) else j/10,
                           residual=float(r['residual']), farfield=abs(float(r['farfield'])),
                           ceiling=float(max(r['p']/roof)),min_nm=float(1e9*min(w)),
                           widening=float(max(w-np.minimum.accumulate(w))/max(w)),
                           was_widening=bool(old['widening']>0)))
    valid = [i for i in report if 'fine' in i]
    differences = [(abs(r['fine']/r['old']-1),r) for r in valid if r['fine'] and r['old']]
    return dict(total=len(report), retries=retries, failed=[r for r in report if 'failed' in r],
                censor_changes=[r for r in valid if (r['old'] is None)!=(r['fine'] is None)],
                largest=max(differences,key=lambda q:q[0]), above_1e_minus4=sum(d>1e-4 for d,_ in differences),
                above_1e_minus3=sum(d>1e-3 for d,_ in differences),
                widening=sum(i['widening']>0 for i in valid),
                changed=sum((r['widening']>0)!=r['was_widening'] for r in valid),
                min_nm=min(r['min_nm'] for r in valid),
                max_ceiling=max(r['ceiling'] for r in valid), max_residual=max(r['residual'] for r in valid),
                max_farfield=max(r['farfield'] for r in valid))


def main():
    rows = json.loads((ROOT/'results.json').read_text())
    result = inspect(rows)
    result['jacobians'] = jacobian_checks()
    result['grid'] = grid_audit(rows)
    print(result['grid'],flush=True)
    result['waveforms'] = []
    for grid,count in [((6,2,12),6),((6,4,16),12),((12,4,32),24)]:
        for duty,reverse in [(.1,-.5),(.1,0.),(.2,-1.)]:
            r = periodic(grid,count,duty,reverse)
            result['waveforms'].append(r)
            print(r,flush=True)
    result['original_refined'] = []
    for r in rows['pulse']:
        q = periodic((6,4,16),40,r['duty'],r['off']/r['jmean'],'LLZO',
                     10*r['jmean'],r['period'],r['harden'])
        result['original_refined'].append(q)
        print(q,flush=True)
    (ROOT/'solver_probes.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__ == '__main__':
    main()
