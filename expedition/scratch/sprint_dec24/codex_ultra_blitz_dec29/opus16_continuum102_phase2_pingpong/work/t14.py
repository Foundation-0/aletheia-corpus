from evo import *
# second bounce: test of the closed-form map, and the peak of the constraint error near phase 1
Q,a,Ec,n,tol=[float(x) for x in sys.argv[1:6]]; n=int(n); I=Interior(n,a,Q,Ec); R=Run(I,tol,amp=.1,bmp=float(sys.argv[6]),smo=.1); R.mapk=.2; R.every=int(sys.argv[7]); pk=[0]*5; t0=time.time()
def cb(R,t,d):
    h,hs,mo,ms,_=I.constraints(d,R.Y); r=abs(h)/hs; i=r.argmax()
    if r[i]>pk[0]: pk[:]=[r[i],off+d,I.Th[i],hs[i]/hs.max(),(abs(h)/hs.max()).max()]
off=0; R.go('p',0,.99,cb=cb); off=1; R.go('p',-.01,.01,cb=cb); print(sys.argv[1:],'peak %.1e at phase %.5f th=%.3f hs/hsmax=%.1e slice-normalised %.1e'%tuple(pk),R.steps,'%.0fs'%(time.time()-t0),flush=True)
R.go('p',.01,.4); Y4=R.Y.copy(); I4=I.Th.copy(); R.remap=False; c=[]
R.go('p',.4,.5); Y5=R.Y.copy(); R.go('p',.5,.6); Y6=R.Y; s=math.sqrt(Ec)
la=lambda Y:(Y[2],Y[0]/2,Y[1]-Y[0]/2)
T=math.log(math.tan(.3*math.pi)/math.tan(.2*math.pi))
print(' pole K_i/sqrt(Ec) at 1.5:',[round(float(x),5) for x in ((-Y5[5][0])/s,Y5[4][0]/2/s,(Y5[5]-Y5[4]/2)[0]/s)],'expect .40825 .40825 -.81650; growth 1.4->1.6',[round(float(math.exp((u-w)[0])),5) for u,w in zip(la(Y6),la(Y4))],'expect',round(math.exp(T/3),5),round(math.exp(-2*T/3),5))
err=max(abs((u-w)-T*math.sqrt(2/3)*k5/s).max() for u,w,k5 in zip(la(Y6),la(Y4),(-Y5[5],Y5[4]/2,Y5[5]-Y5[4]/2))); print(' all angles: largest error of ln growth vs closed form %.2e'%err, ' sigma2max/Ec=%.5f'%(diag(I,.5,Y5)['s2']/Ec))
