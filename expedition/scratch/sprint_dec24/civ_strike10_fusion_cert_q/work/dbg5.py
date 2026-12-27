import sys,time;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E
Q=E.Q;name,side=sys.argv[1:3];g,w,p,safe,out=E.CASES[name];f=E.Flow(g,w,p,E.BASE_GAIN);P=E.TERMINAL[name]["shape"]
lim,row=E.ceiling(g,w,E.COIL,p);edges=(-E.ceiling(g,w,E.COIL,-p)[0],lim)
for W in (Q(0),Q(1,10**6),Q(1,10**5),Q(3,10**5)):
  t=time.time();r=E.settle(f,safe-W,safe,P) if side=='s' else E.escape(f,out,out+W,row,edges)
  print(name,side,float(W),r and (len(r.split()),r.count('M')),round(time.time()-t,2),flush=True)
if name=='favorable' and side=='s':
  st=f.begin(safe,safe)
  for i in range(390):
    st,wd=f.advance(st,6);h=f.hull(st)
    if i%20==0:print(i,wd,[round(float(v),4) for v in h[0]],float(max(E.quad(P,(a,b,c)) for a in h[0] for b in h[1] for c in h[2])),len(st[1]))
