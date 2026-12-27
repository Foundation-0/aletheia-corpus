import sys
sys.path.insert(0,'.')
import fusion_cert_engine as E
Q=E.Q
g,w,p,left,right=E.CASES["nominal"]
f=E.Flow(g,w,p,E.BASE_GAIN)
limit,row=E.ceiling(g,w,Q(1),p)
for i in (347,348,349,350,355,360,365,370,375,380,385,390,395,400,405,410,415,420,430,440,450,460,470,480,490,500,550,600,650,700,750,760):
    lo=Q(i,10000)
    wrds=E.escape(f,lo,lo,row,(-limit,limit))
    s=f.begin(lo,lo)
    if wrds:
        for word in wrds.split():
            s,_=f.advance(s,6)
    print(i,len((wrds or '').split()),(100*Q(f.gauge(s,[E.fix(v) for v in row])[0], E.UNIT)).__round__())
