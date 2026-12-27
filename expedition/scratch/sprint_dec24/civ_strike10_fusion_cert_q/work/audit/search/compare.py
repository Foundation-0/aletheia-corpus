import sys,json
sys.path.insert(0,'.')
import fusion_cert_engine as E, check_fusion_certificate as C
from fractions import Fraction as Q
def scaled(x):
    return (x*10**9).__round__()
for name in sys.argv[1:]:
    g,w,p,left,right=E.CASES[name]
    f=E.Flow(g,w,p,E.BASE_GAIN)
    T=C.Tube(g,w,Q(1),p,E.BASE_GAIN,E.LIMIT)
    d=json.loads((E.OUT/('bracket_'+name+'.json')).read_bytes())
    for k in ('safe_cover','escape_cover'):
        bad=0
        for j,t in enumerate(d['proof'][k]):
            lo,hi=Q(t['from_m']),Q(t['to_m'])
            s=T.start(lo,hi)
            for i,(m,e) in enumerate(C.schedule(t['steps'])):
                try:s,_=T.step(s,m,e)
                except C.MathReject as exc:
                    if m!='M':
                        prop=T.propagator("held" if m=="L" else "free",e) 
                        u={"L":0,"P":-C.up(E.LIMIT),"N":C.up(E.LIMIT)}[m]
                        r=T.sweep(prop,1,s.c+[u,C.ONE],s)
                        if bad<5:print(j,i,m,e,[scaled(v) for v in r],[scaled(v) for v in s.bounds(E.BASE_GAIN)],'slack',scaled(prop.rows[1][1]))
                    else:print(exc)
                    bad+=1;break
            else:
                if k=='safe_cover' and not C.corners_inside(s,E.TERMINAL[name]["shape"]):print('failed inside',j);bad+=1
                if k=='escape_cover':
                    r=C.unstable_row(g,w,Q(1))
                    if not(s.bounds(r)[0]>C.voltage_ceiling(g,w,Q(1),E.LIMIT,p) or s.bounds(r)[1]<-C.voltage_ceiling(g,w,Q(1),E.LIMIT,-p)):print('failed escape',j);bad+=1
        print(k,len(d['proof'][k]),'failed',bad)
