"""Exploratory float prototype: validate the asymptotic Gumbel-limit machine
against the certified Lean block constants. NOT the deliverable."""
from math import exp, log, log1p

LOG2 = log(2.0)
GAMMA = 0.5772156649015329

def Ein(z, N=200):
    # Ein(z) = sum_{j>=1} (-1)^{j+1} z^j / (j * j!)
    s = 0.0
    term = z
    j = 1
    while j <= N:
        s += term / j if j % 2 == 1 else -term / j
        j += 1
        term *= z / j
        if abs(term) < 1e-18:
            break
    return s

def E1(y, N=300):
    # E_1(y) = -gamma - ln y + Ein(y)
    return -GAMMA - log(y) + Ein(y)

def LT(r, N=400):
    # logTail2(r) = sum_{k>=2} r^k/k = -ln(1-r) - r
    return -log1p(-r) - r

def gumbel_sf(t):
    # P(G > t) = 1 - exp(-e^{-t})
    return 1.0 - exp(-exp(-t))

def gumbel_cdf(t):
    return exp(-exp(-t))

def gumbel_pdf(s):
    return exp(-s - exp(-s))

def trim_save(a, b, N=3000):
    # E[((G0-a)_+ + (G1-a)_+ - b)_+]
    # = int_a^{a+b} f(g) Ein(e^{-(2a+b-g)}) dg
    # + E[(G-(a+b))_+] + Ein(e^{-a}) * P(G > a+b)
    lo, hi = a, a + b
    h = (hi - lo) / N
    s = 0.0
    for i in range(N):
        g = lo + (i + 0.5) * h
        s += gumbel_pdf(g) * Ein(exp(-(2 * a + b - g)))
    s *= h
    s += Ein(exp(-(a + b))) * gumbel_cdf(a)   # g < a branch
    s += Ein(exp(-(a + b)))            # E[(G-(a+b))_+]
    s += Ein(exp(-a)) * gumbel_sf(a + b)
    return s

def min_save(a, b, N=3000):
    # E[min((a-G0)_+, (G1-b)_+)] = int_0^a P(G0 < a-t) P(G1 > b+t) dt
    h = a / N
    s = 0.0
    for i in range(N):
        t = (i + 0.5) * h
        s += gumbel_cdf(a - t) * gumbel_sf(b + t)
    return s * h

def pole_sum(d, w, K=200):
    # sum_{k>=2} Ein(2^{-d} 2^{-kw}) / k
    q = 2.0 ** (-d)
    z = 2.0 ** (-w)
    if z >= 1.0:
        return float("inf")
    s = 0.0
    v = q * z * z
    for k in range(2, K):
        s += Ein(v) / k
        v *= z
    # tail bound (upper): sum_{k>=K} v_k/k <= v_K/(K*(1-z))
    s += v / (K * (1 - z))
    return s

def machine(d, w, c):
    x = d + w
    mu = d + c - w
    delta = c - 2 * w
    E1x = Ein(2.0 ** (-x)) / LOG2          # excess / B
    E2x = E1x + x - GAMMA / LOG2            # deficit / B
    rho = exp(-(2.0 ** (-mu)))              # retention
    E3x = rho * pole_sum(d, w) / LOG2       # pole / B (per puncture)
    T5 = trim_save(x * LOG2, delta * LOG2) / LOG2
    T6 = min_save(x * LOG2, mu * LOG2) / LOG2
    lhs = E2x + 3 * E3x + 2 * E1x
    rhs = delta + T5 + T6
    return dict(x=x, mu=mu, delta=delta, E1=E1x, E2=E2x, E3=E3x,
                T5=T5, T6=T6, lhs=lhs, rhs=rhs, margin=rhs - lhs)

if __name__ == "__main__":
    d = 69 / 32
    w = 9 / 32
    c = 11799 / 3200
    r = machine(d, w, c)
    print("Lean point (d,w,c) =", d, w, c)
    for k in ("x", "mu", "delta", "E1", "E2", "E3", "T5", "T6", "lhs", "rhs", "margin"):
        print(f"  {k:7s} = {r[k]:.6f}")
    print()
    print("certified Lean constants for comparison:")
    print("  block1 excess upper   1019/4000      =", 1019 / 4000)
    print("  block2 deficit upper  185985/100000  =", 185985 / 100000)
    print("  block3 pole upper      28011/100000  =", 28011 / 100000)
    print("  block4 excessML lower  607/20000     =", 607 / 20000)
    print("  block5 trim lower      2*607/20000+997/100000 =", 2 * 607 / 20000 + 997 / 100000)
    print("  block6 min lower       1543/100000   =", 1543 / 100000)
    print("  Delta/B                9999/3200     =", 9999 / 3200)
    print("  certified LHS coeff    40121/12500    =", 40121 / 12500)
    print("  certified RHS coeff    (9999/3200+2*607/20000+997/100000+1543/100000) =",
          9999 / 3200 + 2 * 607 / 20000 + 997 / 100000 + 1543 / 100000)
