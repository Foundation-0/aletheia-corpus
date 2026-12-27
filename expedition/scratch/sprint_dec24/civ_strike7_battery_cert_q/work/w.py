import sys; sys.path.insert(0,'deliverable')
import battery_cert_engine as e
from fractions import Fraction as Q
import time
which,tol,hm=sys.argv[1],Q(sys.argv[2]),Q(sys.argv[3])
tr=[]
if which=='lin':
    m=e.Pack(1,Q(1,5),Q(30815,100),Q(11)); x0=[Q(30815,100),0,0,0,0]; c=0; esc=440
else:
    m=e.Pack(4,Q(11,5),Q(29315,100),Q(0),Q(8),inert=(0,)); x0=[Q(29315,100)+Q(3000000,5400)]+[Q(29315,100)]*3+[Q(0)]*12; c=1; esc=460
def done(X):
    tr.append(X); return X[c][0]>=e.down(Q(esc))
t0=time.process_time()
try:
    s,t,st=e.tube(m,x0,[],tol,hm,done=done); print("OK",len(s),float(t[-1]))
except Exception as ex: print("FAIL",ex,len(tr))
print(which,tol,hm,round(time.process_time()-t0,1),"s")
last=0
for i,X in enumerate(tr):
    if i%(max(1,len(tr)//14))==0 or i==len(tr)-1:
        print(i,"T",round(X[c][0]/e.ONE,3),"w",f"{(X[c][1]-X[c][0])/e.ONE:.2e}")
