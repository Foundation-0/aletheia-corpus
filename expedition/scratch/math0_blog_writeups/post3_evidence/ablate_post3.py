import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/verge')
from multiprocessing import Pool
import benchmarks.confirm as c
from benchmarks import products
from verge.meta_search import OracleFeedback
orig=c.Product
class NoParts(orig):
    def __init__(s,raw): super().__init__(raw); s.parts=[]
class LocalOnly(orig):   # closed blocks kept only at the restarting site, never shared
    def evaluate(s,x):
        f=super().evaluate(x); return OracleFeedback(f.defect,f.blame,f.closed,False)
class NoClosed(orig):    # no closed-block retention at all
    def evaluate(s,x):
        f=super().evaluate(x); return OracleFeedback(f.defect,f.blame,(),False)
def job(a):
    arm,su,seed=a
    c.Product={'full':orig,'noparts':NoParts,'local':LocalOnly,'noclosed':NoClosed}[arm]
    return (arm,su),c.combinatorial(su,seed)
def main():
    jobs=[(arm,su,s) for arm,su in [('full','B'),('noparts','B'),('noclosed','B'),('full','A'),('noclosed','A'),('local','A'),('local','B'),('full','T(K=16,s=8)'),('local','T(K=16,s=8)'),('noclosed','T(K=16,s=8)')] for s in c.SEEDS]
    out={}
    with Pool(8) as p:
        for k,v in p.imap_unordered(job,jobs): out.setdefault(k,[]).append(v)
    for k,v in sorted(out.items()): print(k,'solved',sum(x[1] for x in v),'median',float(c.median(v)))
if __name__=='__main__': main()
