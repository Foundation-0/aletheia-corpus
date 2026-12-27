import sys,time;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E,json
Q=E.Q;name,side=sys.argv[1:3]
g,w,p,safe,out=E.CASES[name];f=E.Flow(g,w,p,E.BASE_GAIN)
P=json.loads([l for l in open('o_%s.txt'%name[:3]) if ' 0.5 0.3 0 ' in l][0].split('None ')[-1].split('[[[')[1].join(['[[[','']))[0];P=[[Q(round(v*100),100) for v in r] for r in P]
lim,row=E.ceiling(g,w,E.COIL,p);edges=(-E.ceiling(g,w,E.COIL,-p)[0],lim)
crit=Q(3458,100000)
for d in (Q(1,20000),Q(1,5000),Q(1,1000),Q(1,200)):
  for frac in (80,40,20,10,5,3):
    W=d/frac;t0=time.time()
    r=E.settle(f,crit-d-W,crit-d,P) if side=='s' else E.escape(f,crit+d,crit+d+W,row,edges)
    print(side,'dist',float(d),'w/d 1/%d'%frac,None if r is None else (len(r.split()),r.count('M')),round(time.time()-t0,2),flush=True)
    if r is None:break
