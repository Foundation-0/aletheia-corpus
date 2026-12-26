from lab import *
import pickle
# nontrivial margins: trivial chi row excluded. usage n k nc threads rounds fi...
n,k,nc,T,R=map(int,sys.argv[1:6])
with threadpool_limits(T):
    t0=time.time();l=Lift(n,nc,forb(k,nc),lb=1);print('build %.1f'%(time.time()-t0),flush=True)
    chi={(b,min(c,tuple(2-x for x in c))) for b in l.types for c in [chi_rule(l,b)]};fl=lambda b,kk:(b,kk) not in chi;cuts=pickle.load(open('th_455_119.pkl','rb'))[1]
    for fi in map(float,sys.argv[6:]):
        t0=time.time();F=freecols(l,1/fi);print('free',F.shape,'%.1f'%(time.time()-t0),flush=True)
        try:r=run(l,1/fi,verb=(n>4),free=F,Rs=kerR(l,1/fi),rounds=R,cuts=cuts,filt=fl,per=5,tol=1e-8)
        except np.linalg.LinAlgError as e:print(fi,'linalg');continue
        cuts=[c for c,x in zip(r['cuts'],r['lam']) if x>1e-6]+r['allcuts'][len(r['cuts']):]
        lin=np.array([l.cutcol(b,c,2,1/fi) for b,c in r['cuts']]).T;print('RES dualUB %.3e'%(-(r['p']@lin).min()),'n%d k%d nc%d'%(n,k,nc),fi,'t=%.3e'%r['t'],'cuts',len(r['cuts']),'it',r['it'],'pi %.0e di %.0e mu %.0e'%(r['pi'],r['di'],r['mu']),'gmax %.1e'%abs(r['g']).max(),'%.1fs'%(time.time()-t0),flush=True)
        pickle.dump((fi,r['cuts'],r['lam'],r['t']),open('th_%d%d%d_%g.pkl'%(n,k,nc,fi),'wb'))
        pickle.dump((fi,r,F),open('full_%d%d%d_%g.pkl'%(n,k,nc,fi),'wb'))
