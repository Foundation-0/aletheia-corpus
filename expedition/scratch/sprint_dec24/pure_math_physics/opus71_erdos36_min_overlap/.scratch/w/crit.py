from bb3 import *
Om=float(sys.argv[1]);S=[int(z) for z in sys.argv[2].split(",")];T=float(sys.argv[3]);K=int(sys.argv[4]);a2=float(sys.argv[5]);nf,nM=int(sys.argv[6]),int(sys.argv[7])
P,lo,hi=make(Om,S,K,nf,nM);lo[:3]=[0,a2-.001,-.0006];hi[:3]=[.0006,a2+.001,.0006]
t=time.time();P.solve(lo,hi);dt=time.time()-t
r=run(P,[(lo,hi,0)],T,hi-lo,name=sys.argv[2],verbose=50)
sp={}
print(Om,S,K,a2,(nf,nM),"lp %.2f"%dt,"FAIL" if r["fail"] else "done" if not r["stack"] else "INC","ns",r["ns"],"leaves",len(r["leaves"]),"stack",len(r["stack"]),"vol %.4f"%r["vol"],round(r["time"],1),flush=True)
