import sys,time,signal
sys.path.insert(0,'.')
import independent_verifier as V
from multiprocessing import get_context
C={d:V.Case(V.read_json(f'specs/domain_{d}.json'),V.read_json(f'certs/domain_{d}.cert.json')) for d in 'abc'}
def go(j):
    signal.alarm(14); t=time.time()
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h)
    try: r=C[j[0]].run(j[1])
    except V.Reject as e: r='REJECT '+' '.join(map(str,e.args))
    except TimeoutError: r='TIMEOUT'
    signal.alarm(0)
    return j,str(r)[:110],round(time.time()-t,2)
jobs=[]
for d in 'abc':
    jobs+=[(d,n) for n in [('shape',),('invariance',),('nominal',),('tube','screen','naive_tube'),('tube','cliff','safe_tube'),('tube','cliff','unsafe_tube'),('cell',0),('value','box'),('terminal','box'),('residual','box',0,0),('residual','box',5,1),('residual','nominal',9,1),('residual','nominal',3,0)]]
with get_context('fork').Pool(14) as p:
    for r in p.imap(go,jobs,chunksize=1): print(*r,flush=True)
