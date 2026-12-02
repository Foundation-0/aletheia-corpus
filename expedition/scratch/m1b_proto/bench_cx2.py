import math, random, time, cmath
from itertools import repeat
random.seed(3)
D,H,P,T = 19,64,32,20
sp = math.sumprod
def mk(r,c): return [tuple(random.uniform(-.25,.25) for _ in range(c)) for _ in range(r)]
# merged theta+z rows (96) on [x,h]; Wc (64) on [x,rh]
Wtz = mk(P+H, D+H); Wc = mk(H, D+H)
Wtz_x = [r[:D] for r in Wtz]; Wtz_h = [r[D:] for r in Wtz]
Wc_x = [r[:D] for r in Wc]; Wc_h = [r[D:] for r in Wc]
X = [tuple(random.uniform(-2,2) for _ in range(D)) for _ in range(T)]
wp = tuple(random.uniform(-.2,.2) for _ in range(H)); Ws = mk(4,H)
def run():
    h = (0.0,)*H
    for t in range(T):
        xt = X[t]
        if t == 0:
            tz = list(map(sp, Wtz_x, repeat(xt)))
        else:
            xh = xt + h
            tz = list(map(sp, Wtz, repeat(xh)))
        th = tz[:P]
        rot = [cmath.exp(1j*v) for v in th]
        hc = list(map(complex, h[0::2], h[1::2]))
        hr = [a*b for a,b in zip(hc,rot)]
        rh = tuple(v for z in hr for v in (z.real, z.imag))
        if t == 0:
            cr = list(map(sp, Wc_x, repeat(xt)))
        else:
            cr = list(map(sp, Wc, repeat(xt + rh)))
        z = [1.0/(1.0+math.exp(-v)) for v in tz[P:]]
        c = list(map(math.tanh, cr))
        h = tuple((1.0-zj)*rj + zj*cj for zj,rj,cj in zip(z,rh,c))
    p = 1.0/(1.0+math.exp(-sp(wp,h)))
    st = list(map(sp, Ws, repeat(h)))
    return p, st
for _ in range(200): run()
lat=[]
for _ in range(400):
    t0=time.perf_counter(); run(); lat.append((time.perf_counter()-t0)*1e3)
lat.sort()
print('optimized CX: p50 %.3f p95 %.3f p99 %.3f min %.3f ms' % (lat[len(lat)//2], lat[int(len(lat)*.95)], lat[int(len(lat)*.99)], lat[0]))
# isolate: map+repeat vs listcomp
rows = Wtz; xh = X[0]+(0.0,)*H
def a(): return [sp(r,xh) for r in rows]
def b(): return list(map(sp, rows, repeat(xh)))
for f,n in ((a,'listcomp'),(b,'map+repeat')):
    t=time.perf_counter()
    for _ in range(5000): f()
    print('%-11s 96 rows: %.1f us' % (n,(time.perf_counter()-t)/5000*1e6))
