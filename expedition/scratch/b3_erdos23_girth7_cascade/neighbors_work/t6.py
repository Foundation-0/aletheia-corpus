from lift import *
import pickle
from threadpoolctl import threadpool_limits
n,k,rounds=map(int,sys.argv[1:4]);l=Lift(n,k,forb(k));print(n,k,l.H,[i[3] for i in l.info],flush=True)
fn='cuts_n%dk%d.pkl'%(n,k)
with threadpool_limits(8):
    for fi in map(float,sys.argv[4:]):
        c=pickle.load(open(fn,'rb')) if os.path.exists(fn) else None
        r=run(l,fi,rounds=rounds,cuts=c,tol=1e-8);pickle.dump(r[4],open(fn,'wb'))
