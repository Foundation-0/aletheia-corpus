
import sys
sys.argv=['x','4','8','88','36/100000','12/1000','10800']
exec(open('tune.py').read().split("if __name__")[0])
def quench(a):
    mode,vent,leak=a
    t0=time.time(); hi= mode!='air'
    st=heat(leak,14400,8,88)
    tb=OneSided(PH,Z,hi); tb.start(dict(T=25,p=Q(5),qc=2,qw=3))
    tb.run(heat(leak,3600,4,88)); tb.run(dict(st,duration=10800),lambda b:max(b.y[0])>=98*S)
    ta=tb.t; Ta=max(tb.y[0])/S
    q=dict(st,duration=3200,dt=1 if mode=='air' else 4,T_sweep=25,U_sweep=vent*Q(11,2))
    if mode=='air': q.update(pump=0,vent=vent)
    else: q.update(pump=vent)
    tb.peak=list(tb.y[0]); L0=max(tb.y[2])/S
    e=''
    try: tb.run(q,(lambda b:max(b.y[2])>S//20) if mode=='air' else None)
    except EngineError as x: e=str(x)
    return (mode,float(vent),float(leak),float(ta),Ta,'peak',max(tb.peak)/S,'end',max(tb.y[0])/S,'L',L0,max(tb.y[2])/S,float(tb.t),tb.steps,time.time()-t0,e)
if __name__=='__main__':
    with multiprocessing.get_context("fork").Pool(12) as P:
        for r in P.imap(quench,[(m,Q(v,100),Q(l,1000)) for l in (16,18,20) for v in (5,) for m in ('air','inert')]): print(r)
