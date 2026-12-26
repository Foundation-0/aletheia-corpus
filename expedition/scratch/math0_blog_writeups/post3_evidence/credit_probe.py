import sys, multiprocessing as mp
D='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic'
sys.path.insert(0,D)
import bench_verge_bees_aco as b
V=b.V
OLD='[prm["rho"]*(0.25 if b else 1.0) for b in top["bl"]]'
src=open(V.__file__).read(); assert src.count(OLD)==1
ns=dict(V.__dict__)
seg=src[src.index('def bees_engine('):src.index('def _bees(')]
exec(compile(seg.replace(OLD,'[prm["rho"] if c else 0.0 for c in top["cl"]]'),'verified','exec'),ns)
eng=ns['bees_engine']; F=dict(pher=True,anti=True,oracle=True)
orig=V.SOLVERS[b.FULL]
def job(a):
    arm,su,seed=a
    V.SOLVERS[b.FULL]= orig if arm=='graded' else (lambda run,prm: eng(run,prm,**F))
    mk=b.BRIDGE.get(su)
    r=b.job((su,b.FULL,seed,b.BUDGET.get(su,6000),b.TUNED.get(su),mk))
    return a,(r['score'],r['hit'] is not None)
if __name__=='__main__':
    sets={'held-out 0-19':range(20),'fresh 20271222-41':range(20271222,20271242)}
    jobs=[(arm,su,s) for arm in('graded','verified') for su in('A','B','C','T(K=16,s=8)') for S in sets.values() for s in S]
    with mp.get_context('fork').Pool(8) as p: res=dict(p.imap_unordered(job,jobs))
    for su in('A','B','C','T(K=16,s=8)'):
        for n,S in sets.items():
            g=[res['graded',su,s] for s in S]; v=[res['verified',su,s] for s in S]
            m=lambda z:sorted(x[0] for x in z)
            med=lambda z:(m(z)[9]+m(z)[10])/2
            print(su,n,'graded',sum(x[1] for x in g),med(g),'verified',sum(x[1] for x in v),med(v),'p',float(b.sign_flip_p([y[0]-x[0] for x,y in zip(g,v)])))
