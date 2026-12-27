import sys,time;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from ammonia_engine import *
pt=lambda a,i,p:dict(a=(Fr(a),)*2,i=(Fr(i),)*2,phi=(Fr(p),)*2)
def run(x,ctl,par,T,h,w=0):
    F=Field(ctl,par);box=[(int((v-w)*TS),int((v+w)*TS)) for v in x];pr=([Fr(0)]*3,[Fr(0)]*3)
    t=0;n=0;t0=time.time()
    while t<T:
        box,pr=step(F,box,h,pr);t+=h;n+=1
        if n%(int(T/h)//10)==0: print(round(float(t)),[(round(a/TS,2),round(b/TS,2)) for a,b in box])
    print('steps',n,'s',round(time.time()-t0,2))
    return box
f=dict(L=Fr(1),m=Fr(1),q=Fr(1,4),b=Fr(8,100))
print('nominal');run([498,457,130],f,pt('1','.08','1'),60,Fr(1,10))
print('trap');run([460,410,140],dict(L=Fr(1),m=Fr(1),q=Fr(2,5),b=Fr(13,100)),pt('.6','.08','1'),80,Fr(1,10))
print('tic');run([460,410,140],dict(L=Fr(1),m=Fr(1),q=Fr(1,5),Tset=Fr(375),dT=Fr(0)),pt('.6','.08','1'),100,Fr(1,10))
