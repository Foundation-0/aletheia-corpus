import sys,time;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E
Q=E.Q;name=sys.argv[1];g,w,p,safe,out=E.CASES[name];f=E.Flow(g,w,p,E.BASE_GAIN);P=E.TERMINAL[name]["shape"]
lim,row=E.ceiling(g,w,E.COIL,p);edges=(-E.ceiling(g,w,E.COIL,-p)[0],lim)
lo,hi=Q(sys.argv[2]),Q(sys.argv[3])
for z in range(9):
  z=lo+(hi-lo)*z/8
  s=E.settle(f,z,z,P,900);e=E.escape(f,z,z,row,edges,900);print(name,float(z),'S' if s else '-', 'E' if e else '-',len((s or e or '').split()),flush=True)
