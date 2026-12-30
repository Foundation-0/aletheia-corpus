"""Optional CPU follow-up on three promising directions and three algebraic controls."""
from refine import np, unit, table, val, improve, Path, ProcessPoolExecutor
def run(task):
    d,n,gap=task
    base=Path(f'search/restart/{d}-{n}.csv')
    path=Path(f'search/out/{d}-{n}.csv')
    source=base if base.exists() else Path(f'prior_art/families/{d}_{n}.csv')
    x=unit(np.loadtxt(source,delimiter=','))
    t=table[d,n]
    best=t-val(x)
    for stage in range(5):
        y,loss,steps=improve(x,t-gap,gap,19000)
        gain=t-val(y)
        print(d,n,stage,'goal %.12g'%gap,'gain %.12g'%gain,'loss %.4g'%loss,steps,flush=True)
        if gain>max(best,1.001e-12):
            x,best=y,gain
            np.savetxt(path,x,delimiter=',',fmt='%.18g')
        if gain<gap*.85:
            break
        gap*=2
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as pool:
        list(pool.map(run,[(22,80,1.1e-12),(23,103,1.1e-12),(23,188,4e-7),(23,189,8e-8),(23,334,4e-8)]))
