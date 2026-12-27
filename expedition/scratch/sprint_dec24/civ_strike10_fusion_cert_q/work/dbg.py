import sys;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E
f=E.Flow(E.GROWTH,E.WALL,E.Q(0),E.BASE_GAIN);st=f.begin(E.Q("173/5000"),E.Q("173/5000"))
import time;t=time.time();T=0
for i in range(200):
    st,w=f.advance(st,7,13);T+=2.0**-int(w[1:]);h=f.hull(st);
    if i%8==0 or w[0]=='M': print(i,w,round(T,4),[round(float(x),6) for x in h[0]],float(f.gauge(st,f.kfix)[0]/E.UNIT),len(st[1]),float(max(st[2])/E.UNIT))
    if h[0][0]>.3:break
print(time.time()-t)
