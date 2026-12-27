import sys; sys.path.insert(0,'deliverable')
from carbon_engine import *
o=Tube.run
def r(self,st,stop=None):
    st=dict(st); d=st['duration']; st["duration"]=300
    for k in range(int(d/300)):
        o(self,st)
        b=self.box(); print(k,*["%s %.2f %.2f"%(v,float(b[v][3][0]),float(b[v][3][1])) for v in ('T','p','qc','qw')])
Tube.run=r
cell_job(tuple(map(int,sys.argv[1:])))
