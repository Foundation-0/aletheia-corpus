"""Focused fault, reconnection, and boundary probes on the compiled plant."""
import sys
import math
import os
import json
from types import SimpleNamespace
from pathlib import Path
from multiprocessing import Pool
sys.path.insert(0,str(Path(__file__).resolve().parent))
import grid
import independent_verifier as independent


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def check_drift():
    # A clamped bus with a single already saturated inverter.
    g = SimpleNamespace(n=1,nb=1,S=[1.],Imax=[1.2],gb=[0],br=[],Cb=[.1],zl=[None],
                        z=lambda: ([[0j]],[[0j]]))
    ref = independent.drift_law()
    for gam,(ok,target) in ref.items():
        for plant in ('dae','emt'):
            for h in (2e-5,1e-5):
                t = dict(grid.TUNED['spro_nofilter'],gam=gam)
                rows,peak = grid.simulate(g,[1.2*complex(11,-60)/61],[0j],[(1.,(),(0,math.inf),None)],
                    t,plant,h=h,certified=dict(cset=[.75-.8j],initial=[math.sqrt(1.1)],Z=[[[0j]]]))
                require(ok and peak<=1+1e-10 and abs(rows[-1][3]-target)<1e-6,
                        f'clamped drift mismatch {plant} {gam} {h}')
                require(rows[-1][2]==0 and rows[-1][6]>.1,'clamp or normal inactive')


def weak(job):
    name,xr,plant,h = job
    base = grid.Grid(name,.7)
    g = grid.Grid(name,.7,imax=[base.S0*f for f in (.12,.28,.60)])
    g.br = [(a,b,2*x/xr,2*x,bc,t) for a,b,r,x,bc,t in g.br]
    i,v,res = grid.dispatch_prop(g.z()[0],g.Imax)
    require(res<1e-9 and all(abs(x)<I for x,I in zip(i,g.Imax)),'dispatch')
    line = 0 if name=='tri3' else 5
    require(g.connected((line,)),'islanding')
    # Fault the largest unit, trip one branch for 200 ms, then reclose it.
    fault = (g.gb[-1],math.inf)
    stages = [(.1,(),None,None),(.4,(),fault,None),(.6,(line,),None,None),(3.1,(),None,None)]
    rows,peak = grid.simulate(g,i,v,stages,'spro',plant,h=h)
    require(rows is not None and peak<=1+1e-9,'divergence or overcurrent')
    require(max(r[16] for r in rows if .101<r[0]<.399)<1e-10,'fault did not clamp')
    require(max(r[16] for r in rows if .4<r[0]<.59)>.05,'fault did not clear')
    r = grid.judge(rows,g.n,v,.6,peak)
    return [name,xr,plant,h,r['ok'],round(r['dang'],5),round(r['dv'],5),round(peak,8)]


def unfiltered(job):
    sc,h = job
    g = grid.Grid(sc['name'],sc['load'],sc['rx'],sc['imax'])
    tc=.1+sc['tc']
    rows,pk=grid.simulate(g,sc['i'],sc['v'],[(.1,(),None,None),(tc,(),sc['fault'],None),
                             (tc+2.5,sc['trip'],None,None)],'spro_nofilter','emt',h=h)
    r=grid.judge(rows,g.n,sc['v'],tc,pk)
    require(not r['diverged'] and pk<=1+1e-9,'unfiltered step test')
    return [sc['name'],h,r['ok'],round(r['dv'],5)]


def main(lib):
    grid.load_kernel(lib)
    check_drift()
    tasks = [(nm,xr,p,h) for nm in ('tri3','case9') for xr in (.25,100)
             for p in ('dae','emt') for h in ((5e-5,2.5e-5) if p=='dae' else (2e-5,1e-5))]
    with Pool(min(12,os.cpu_count() or 1),initializer=grid.load_kernel,initargs=(lib,)) as pool:
        trials = pool.map(weak,tasks)
        extra = [(grid.scenarios(9000+a,1,[nm])[0],h) for a,nm in enumerate(grid.CASES)
                 for h in (2e-5,1e-5)]
        probes = pool.map(unfiltered,extra)
    report = dict(reclose=trials,drift_tests=8,unfiltered_steps=probes)
    report['dae_failure']=[]
    for k,sc in enumerate(grid.scenarios(9000,40,['tri3'])):
        r=grid.run_scenario((sc,'spro','dae',5.))
        if not r['ok']:
            report['dae_failure'].append([k,sc['tc'],sc['trip'],sc['fault'][0],round(r['dv'],7)])
    g = grid.Grid('case9',.6)
    i,v,res = grid.dispatch_prop(g.z()[0],g.Imax)
    require(res<1e-9,'dispatch')
    # Compare a sequence of finite shunts with the exact algebraic short.
    sags=[]
    for gf in (1e2,1e4,1e6,math.inf):
        z = g.z(fault=(0,gf))[0]
        sags.append(abs(grid.matvec(z,i)[0]))
    require(sags[-1]<1e-13 and all(a>b for a,b in zip(sags,sags[1:])), 'shunt limit')
    report['instantaneous_sag']=sags
    report['load_steps']={}
    for load in (.7,.95,.96,.97,.98,.99,1.,1.5):
        rows,pk=grid.simulate(g,i,v,[(.1,(),None,None),(3.1,(),None,grid.Grid('case9',load))],'spro','dae')
        require(rows is not None and pk<=1+1e-9,'load step current')
        r=grid.judge(rows,g.n,v,.1,pk)
        report['load_steps'][load]=[r['ok'],round(r['dv'],6),round(pk,8)]
    report['global_cut_fractions']={}
    for name,load in [('case9',1.06),('case14',1.04),('case39',.94)]:
        net=grid.Grid(name,load)
        Z,X=net.z()
        ii,vv,res=grid.dispatch_prop(Z,net.Imax)
        require(res<1e-9,'dispatch')
        vb=grid.matvec(X,ii)
        demand=sum(abs(z)**2*(1/L).real for z,L in zip(vb,net.zl) if L)
        cap=sum(abs(z)*I for z,I in zip(vv,net.Imax))
        require(0<demand<cap,'global cut')
        report['global_cut_fractions'][name]=round(demand/cap,7)
    rows,pk=grid.simulate(g,i,v,[(6.,(),None,None)],'spro','dae',e0=.01)
    start=grid.judge(rows,g.n,v,0.,pk)
    require(rows is not None and pk<=1+1e-9,'seeded start')
    report['seeded_start']=[start['ok'],round(start['dv'],6),round(pk,8)]
    # Exact origin is a second equilibrium. A claimed global theorem must fail.
    require(all(x==0j for x in grid.matvec(g.z()[0],[0j]*g.n)), 'origin')
    # Deliberately desynchronise local clocks until the sampled criterion fails.
    rows,pk=grid.simulate(g,i,v,[(.1,(),None,None),(3.1,(),None,None)],'spro','dae',
                          dw=[2*math.pi,-2*math.pi,0.])
    r=grid.judge(rows,g.n,v,.1,pk)
    require(not r['ok'] and r['slip'] and pk<=1+1e-9,'clock counterexample')
    report['clock_excursion_rad']=round(r['dang'],5)
    print(json.dumps(report,allow_nan=False))


if __name__=='__main__':
    main(sys.argv[1])
