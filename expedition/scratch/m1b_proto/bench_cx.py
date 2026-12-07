import math, random, time
random.seed(3)
D, H, P, T = 19, 64, 32, 20
sp = math.sumprod
def mk(r, c): return [tuple(random.uniform(-.25, .25) for _ in range(c)) for _ in range(r)]
Wth, Wz, Wc = mk(P, D+H), mk(H, D+H), mk(H, D+H)
bth = [0.0]*P; bz = [0.0]*H; bc = [0.0]*H
Wt = mk(H, H); bt = [0.0]*H
wp = [random.uniform(-.2,.2) for _ in range(H)]; wh = wp[:]; Ws = mk(4, H)
X = [[random.uniform(-2,2) for _ in range(D)] for _ in range(T)]
def run():
    h = [0.0]*H
    for t in range(T):
        xh = X[t] + h
        th = [sp(r, xh) for r in Wth]
        zr = [sp(r, xh) for r in Wz]
        cos = [math.cos(v) for v in th]; sin = [math.sin(v) for v in th]
        h0 = h[0::2]; h1 = h[1::2]
        rh = [0.0]*H
        rh[0::2] = [c*a - s*b for c,s,a,b in zip(cos,sin,h0,h1)]
        rh[1::2] = [s*a + c*b for c,s,a,b in zip(cos,sin,h0,h1)]
        xrh = X[t] + rh
        cr = [sp(r, xrh) for r in Wc]
        z = [1.0/(1.0+math.exp(-v)) for v in zr]
        c = [math.tanh(v) for v in cr]
        h = [(1.0-zj)*rj + zj*cj for zj,rj,cj in zip(z,rh,c)]
    tr = [math.tanh(sp(r,h)+b) for r,b in zip(Wt,bt)]
    p = 1.0/(1.0+math.exp(-sp(wp,tr)))
    hs = math.tanh(sp(wh,tr))
    st = [sp(r,tr) for r in Ws]
    return p, hs, st
for _ in range(200): run()
lat=[]
for _ in range(300):
    t0=time.perf_counter(); run(); lat.append((time.perf_counter()-t0)*1e3)
lat.sort()
print('CX pure-stdlib full T=20: p50 %.3f ms  p99 %.3f ms  min %.3f' % (lat[len(lat)//2], lat[int(len(lat)*.99)], lat[0]))
