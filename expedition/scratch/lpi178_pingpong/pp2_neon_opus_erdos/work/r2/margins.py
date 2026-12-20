"""Round 2 (Opus): exact-rational audit of the Fourier margins in Lemma 3 (and Lemma 2 counting).
No floats, no bare assert: every check returns a bool that is collected and reported; exit code 1 on failure.
pi is enclosed in [PI_LO, PI_HI]; sin/cos are enclosed by alternating Taylor partial sums (valid for 0 <= x <= 2)."""
from fractions import Fraction as F
import sys

PI_LO = F(3141592653589793, 10**15)
PI_HI = F(3141592653589794, 10**15)
FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)
    return cond

def sin_bounds(x):
    # 0 <= x <= 2 : alternating series with decreasing terms -> partial sums bracket sin x
    lo = hi = None
    term, s, k = x, F(0), 1
    sums = []
    for n in range(14):
        s += term
        sums.append(s)
        term = -term * x * x / ((2 * n + 2) * (2 * n + 3))
    return sums[-2], sums[-1]

def sin_lohi(x):
    a, b = sin_bounds(x)
    return min(a, b), max(a, b)

def cos_lohi(x):
    term, s, sums = F(1), F(0), []
    for n in range(14):
        s += term
        sums.append(s)
        term = -term * x * x / ((2 * n + 1) * (2 * n + 2))
    return min(sums[-1], sums[-2]), max(sums[-1], sums[-2])

def c0_interval(M):
    """c0 = (2/M) cot(pi/(2M)), M >= 2.  cot decreasing on (0, pi/2]."""
    if M == 2:
        return F(1), F(1)
    xlo, xhi = PI_LO / (2 * M), PI_HI / (2 * M)
    # cot(x) in [cos(xhi)/sin(xhi), cos(xlo)/sin(xlo)] bounded crudely by interval ops
    clo, _ = cos_lohi(xhi); _, shi = sin_lohi(xhi)
    _, chi = cos_lohi(xlo); slo, _ = sin_lohi(xlo)
    return F(2, M) * clo / shi, F(2, M) * chi / slo

def margin_ok(q, M):
    """Exact check of the Lemma-3 contradiction for rainbow K_q in C_{m,s1}, gcd(s1,m)=m/M.
    Returns (ok, list of (eps, Llo, RHS2hi))."""
    m = q * (q - 1) // 2
    c0lo, c0hi = c0_interval(M)
    out, ok = [], True
    for eps in (0, 1):
        s = q - eps
        L = (2 - c0hi) * s - F(2 * s * s, m)
        R2 = (4 - 2 * c0lo - F(4, m)) * (s + 4 * (1 - eps) - F(s * s, m))
        good = L > 0 and L * L > R2
        ok = ok and good
        out.append((eps, L, R2))
    return ok, out

def dec(x, k=3):
    """exact Fraction -> fixed-point decimal string (truncated), no floats"""
    sgn = '-' if x < 0 else '+'
    x = abs(x)
    n = (x.numerator * 10**k) // x.denominator
    return f"{sgn}{n // 10**k}.{n % 10**k:0{k}d}"

def dec_sqrt(x, k=3):
    from math import isqrt
    if x <= 0:
        return "0"
    n = isqrt((x.numerator * 10**(2 * k)) // x.denominator)
    return f"{n // 10**k}.{n % 10**k:0{k}d}"

def v2(n):
    v = 0
    while n % 2 == 0:
        n //= 2; v += 1
    return v

if __name__ == "__main__":
    # sanity on the enclosures
    check(F(12071, 10000) < c0_interval(4)[0] and c0_interval(4)[1] < F(12072, 10000), "c0(4) = (1+sqrt2)/2 enclosure")
    for M in (8, 28, 36, 120, 1000):
        lo, hi = c0_interval(M)
        check(hi < 4 / PI_LO, f"c0({M}) < 4/pi")
        check(lo > 4 / PI_HI - F(2, M), f"c0({M}) > 4/pi - 2/M")
    print("q   m    v2  M=2^v:ok  margin(eps=0)  |  M=m (s1=1):ok margin(eps=0)")
    for q in range(4, 41):
        if q % 4 not in (0, 1):
            continue
        m = q * (q - 1) // 2
        v = v2(m)
        ok1, o1 = margin_ok(q, 2 ** v)
        ok2, o2 = margin_ok(q, m)
        def mg(o):
            e = o[0]
            return f"L={dec(e[1])} R~{dec_sqrt(e[2])}"
        print(f"{q:<3} {m:<4} {v:<3} {str(ok1):<6} {mg(o1):<26} | {str(ok2):<6} {mg(o2)}")
    # claimed coverage: q=12,13 via M=2 and all 16<=q<=3000 via s1=1
    for q in (12, 13):
        check(margin_ok(q, 2)[0], f"3a q={q}")
    for q in range(16, 3001):
        if q % 4 in (0, 1):
            check(margin_ok(q, q * (q - 1) // 2)[0], f"3b q={q}")
    # Lemma 2 counting: q^2-5q+2>0 for q>=5 and (q-2)(q-3)>0 for q>=4
    for q in range(4, 200):
        check((q - 2) * (q - 3) > 0, f"L2 inf-case q={q}")
        if q >= 5:
            check(q * q - 5 * q + 2 > 0, f"L2 a=q case q={q}")
    print("FAILURES:", FAIL if FAIL else "none")
    sys.exit(1 if FAIL else 0)
