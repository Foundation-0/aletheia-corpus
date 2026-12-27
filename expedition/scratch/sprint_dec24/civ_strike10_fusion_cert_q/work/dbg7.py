import sys,json;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E, check_fusion_certificate as C
Q=E.Q;g,w,p,_,_=E.CASES['adverse'];d=json.load(open('../deliverable/certificates/bracket_adverse.json'))
bad=0
for t in d['proof']['safe_cover']:
    T=C.Tube(g,w,Q(1),p,E.BASE_GAIN,E.LIMIT);s=T.start(Q(t['from_m']),Q(t['to_m']))
    f=E.Flow(g,w,p,E.BASE_GAIN);es=f.begin(Q(t['from_m']),Q(t['to_m']))
    for i,(m,e) in enumerate(C.schedule(t['steps'])):
        prop=T.propagator("held" if m=="L" else "free",e) 
        if m!='M':
            u={"L":0,"P":-C.up(E.LIMIT),"N":C.up(E.LIMIT)}[m]
            r=T.sweep(prop,1,s.c+[u,C.ONE],s);er=f.excursion(es,f.gain,m=='L',e,u>>12 if u else 0)
        try:s,_=T.step(s,m,e)
        except C.MathReject as x:
            print(t['from_m'],i,m,e,[float(v) for v in r],[v/E.UNIT for v in er],[float(v) for v in s.bounds(E.BASE_GAIN)],'slack',float(prop.rows[1][1]));bad+=1;break
        es,_=f.advance(es,6)
print(bad)
