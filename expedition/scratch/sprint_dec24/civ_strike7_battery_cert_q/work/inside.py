# float RK4 trajectories must lie inside the certified tubes (diagnostic only)
import json,sys
from scout import *
def tubechk(kind,a,s0):
    d=json.load(open(f'deliverable/certificates/{kind}.json'))['proof']['tube']
    from fractions import Fraction as Q
    s=s0;t=0;bad=0;slack=9;w=0
    for st in d:
        h=float(Q(st['h']));n=max(1,int(h/2))
        for _ in range(n): s=step(s,h/n,*a)
        for x,(lo,hi) in zip(s,st['next']):
            lo,hi=float(Q(lo)),float(Q(hi)); bad+= not(lo-1e-9<=x<=hi+1e-9)
        w=max(w,float(Q(st['next'][0][1]))-float(Q(st['next'][0][0]))); t+=h
    print(kind,"steps",len(d),"t",t,"escapes",bad,"final T",s[0],"max width",w)
tubechk("linear_blindness",(11.,.2,308.15,.002),[308.15,0,0,0,0])
tubechk("outage_bracket",(60.,.2,308.15,.002),[315.65,0,0,0,0])
