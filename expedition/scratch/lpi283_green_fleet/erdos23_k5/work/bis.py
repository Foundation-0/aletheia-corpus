from lab import *
# usage: n k nc lo hi steps ; bisect 1/f threshold where certificate exists (t>0) at F=f
if __name__=='__main__':
    n,k,nc=map(int,sys.argv[1:4]);lo,hi=map(float,sys.argv[4:6]);steps=int(sys.argv[6])
    with threadpool_limits(4):
        l=Lift(n,nc,forb(k,nc),lb=1);chi={b:chi_rule(l,b) for b in l.types};chi={(b,min(c,tuple(2-x for x in c))) for b,c in chi.items()}
        cuts=None;fl=lambda b,kk:(b,kk) not in chi
        for s in range(steps):
            fi=(lo+hi)/2;t0=time.time();F=freecols(l,1/fi);Rs=kerR(l,1/fi)
            try:r=run(l,1/fi,verb=False,free=F,Rs=Rs,rounds=12,cuts=cuts,filt=fl)
            except np.linalg.LinAlgError as e:print(fi,'linalg',e);cuts=None;hi=fi;continue
            cuts=[c for c,x in zip(r['cuts'],r['lam']) if x>1e-7] if len(r['cuts'])>150 else r['allcuts']
            if r['t']>1e-7:lo=fi
            else:hi=fi
            print('n%d k%d nc%d'%(n,k,nc),'%.4f'%fi,'t=%.3e'%r['t'],'cuts',len(r['cuts']),'free',F.shape[1],'it',r['it'],'pi %.0e mu %.0e'%(r['pi'],r['mu']),'gmax %.1e'%abs(r['g']).max(),'%.1fs'%(time.time()-t0),flush=True)
        print('threshold in',lo,hi)
