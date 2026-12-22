from lift import *
import pickle
from threadpoolctl import threadpool_limits
l=Lift(5,4,F4);fi=float(sys.argv[1]);t0=time.time()
cuts=None
if len(sys.argv)>3 and os.path.exists(sys.argv[3]):cuts=pickle.load(open(sys.argv[3],'rb'))
with threadpool_limits(8):
    r=run(l,fi,rounds=int(sys.argv[2]),cuts=cuts)
pickle.dump(r[4],open('cuts_%s.pkl'%sys.argv[1],'wb'))
p=r[1]
o=np.argsort(-p)[:15]
print(p[o])
