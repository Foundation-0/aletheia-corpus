"""Exploratory: fast minimax search of slope 2c over the asymptotic machine."""
from math import exp, log, log1p

LOG2 = log(2.0)
GAMMA = 0.5772156649015329

def Ein(z):
    s, term, j = 0.0, z, 1
    while j < 60:
        s += term / j if j % 2 == 1 else -term / j
        j += 1
        term *= z / j
        if abs(term) < 1e-17:
            break
    return s

def gpdf(s):
    return exp(-s - exp(-s))

def gcdf(t):
    return exp(-exp(-t))

def gsf(t):
    return 1.0 - exp(-exp(-t))

def trim_save(a, b, N=600):
    lo, hi = a, a + b
    h = (hi - lo) / N
    s = 0.0
    for i in range(N):
        g = lo + (i + 0.5) * h
        s += gpdf(g) * Ein(exp(-(2 * a + b - g)))
    s *= h
    s += Ein(exp(-(a + b))) * gcdf(a)
    s += Ein(exp(-(a + b)))
    s += Ein(exp(-a)) * gsf(a + b)
    return s

def min_save(a, b, N=600):
    h = a / N
    s = 0.0
    for i in range(N):
        t = (i + 0.5) * h
        s += gcdf(a - t) * gsf(b + t)
    return s * h

def pole_sum(d, w, K=80):
    q = 2.0 ** (-d)
    z = 2.0 ** (-w)
    if z >= 1.0:
        return float("inf")
    s, v = 0.0, q * z * z
    for k in range(2, K):
        s += Ein(v) / k
        v *= z
    s += v / (K * (1 - z))
    return s

def blocks(d, w, c):
    x = d + w
    mu = d + c - w
    delta = c - 2 * w
    E1 = Ein(2.0 ** (-x)) / LOG2
    E2 = E1 + x - GAMMA / LOG2
    rho = exp(-(2.0 ** (-mu)))
    E3 = rho * pole_sum(d, w) / LOG2
    T5 = trim_save(x * LOG2, delta * LOG2) / LOG2
    T6 = min_save(x * LOG2, mu * LOG2) / LOG2
    return E1, E2, E3, T5, T6, x, mu, delta

def F(d, w, c):
    E1, E2, E3, T5, T6, x, mu, delta = blocks(d, w, c)
    return 3 * E1 + x + 2 * w - GAMMA / LOG2 + 3 * E3 - T5 - T6

def min_c(d, w, iters=14):
    c = 3.7
    for _ in range(iters):
        c = F(d, w, c)
    # polish with bisection
    lo, hi = c - 0.05, c + 0.05
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if mid - F(d, w, mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi

if __name__ == "__main__":
    import sys
    print("Lean point: F =", F(69/32, 9/32, 11799/3200), " min_c =", min_c(69/32, 9/32))
    best = None
    for i in range(6, 49):        # d = 0.75 .. 6.0 step 0.125
        d = i / 8
        for j in range(1, 25):    # w = 0.0625 .. 1.5 step 0.0625
            w = j / 16
            if d + w > 7.0:
                continue
            c = min_c(d, w)
            if best is None or c < best[0]:
                best = (c, d, w)
                print("new best: c=%.6f d=%.4f w=%.4f slope=%.6f" % (c, d, w, 2*c))
    print("grid best:", best)
    c0, d0, w0 = best
    sd = sw = 0.06
    for it in range(80):
        improved = False
        for dd, dw in ((sd,0),(-sd,0),(0,sw),(0,-sw),(sd,sw),(-sd,-sw),(sd,-sw),(-sd,sw)):
            d1, w1 = d0+dd, w0+dw
            if d1 <= 0 or w1 <= 0 or d1+w1 > 7.0:
                continue
            c1 = min_c(d1, w1)
            if c1 < c0 - 1e-13:
                c0, d0, w0 = c1, d1, w1
                improved = True
        if not improved:
            sd *= 0.5; sw *= 0.5
            if sd < 1e-8:
                break
    print("refined: c=%.8f d=%.6f w=%.6f slope=%.8f" % (c0, d0, w0, 2*c0))
    E1,E2,E3,T5,T6,x,mu,delta = blocks(d0,w0,c0)
    print("  x=%.5f mu=%.5f delta=%.5f" % (x,mu,delta))
    print("  E1=%.6f E2=%.6f E3=%.6f T5=%.6f T6=%.6f" % (E1,E2,E3,T5,T6))
    print("  lhs=%.6f rhs=%.6f margin=%.6f" % (E2+3*E3+2*E1, delta+T5+T6, delta+T5+T6-(E2+3*E3+2*E1)))
