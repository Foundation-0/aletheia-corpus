"""Optional CPU refinement from the original seeds. All tests for the report are separate."""
from polish import unit, val, table, fmin_l_bfgs_b, np, time, Path, ProcessPoolExecutor, sys
import ctypes as c
lib=c.CDLL(str(Path(__file__).with_name('hinge.so').resolve()))
ptr=np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
lib.setup.argtypes=[c.c_int,c.c_int,ptr,c.c_double,c.c_double,c.c_double]
lib.hinge.argtypes=[c.c_int,c.c_int,ptr,ptr,ptr,c.c_double,c.c_double]
lib.hinge.restype=c.c_double
def improve(x,t,scale,steps):
    n,d=x.shape
    lib.setup(n,d,x,t,scale,max(1e-7,1e5*scale))
    def fun(v):
        g=np.empty_like(v)
        f=lib.hinge(n,d,x,v,g,t,scale)
        return f,g
    z,f,info=fmin_l_bfgs_b(fun,np.zeros(x.size),m=9,pgtol=2e-8,factr=10,maxiter=steps)
    return unit(x+scale*z.reshape(x.shape)),f,info['nit']
def refine(case):
    d,n,steps,delta=case
    path=Path(f'search/out/{d}-{n}.csv')
    x=unit(np.loadtxt(f'prior_art/seeds/{d}-{n}.csv',delimiter=','))
    t=table[d,n]
    start=time.monotonic()
    best=t-val(np.loadtxt(path,delimiter=',')) if path.exists() else 0.
    for k in range(6):
        u,f,it=improve(x,t-delta,delta,steps)
        gain=t-val(u)
        print(d,n,k,'goal %.4g'%delta,'gain %.7g'%gain,'f %.3g'%f, it,'%.2fs'%(time.monotonic()-start),flush=True)
        if gain>max(1.001e-12,best):
            best=gain
            np.savetxt(path,u,delimiter=',',fmt='%.18g')
        if gain<delta*.98: break
        x=u
        delta*=5
if __name__=='__main__':
    tasks=[(d,n,int(sys.argv[1]),float(sys.argv[2])) for s in sys.argv[3:] for d,lo,hi in [tuple(map(int,s.split('-')))] for n in range(lo,hi+1) if Path(f'prior_art/seeds/{d}-{n}.csv').exists()]
    with ProcessPoolExecutor(max_workers=5) as pool:
        list(pool.map(refine,tasks))
