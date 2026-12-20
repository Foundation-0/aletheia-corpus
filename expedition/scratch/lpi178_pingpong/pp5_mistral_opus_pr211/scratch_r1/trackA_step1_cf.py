#!/usr/bin/env python3
"""Track A step 1: exact CF of sqrt(D), convergents, principal cycle of forms.

Clean indexing:
  P[0]=0, Q[0]=1;  a[n] = floor((P[n]+sqrt(D))/Q[n]) for n=0..L  (a[0]=a0, a[L]=2*a0)
  P[n+1] = a[n]*Q[n] - P[n];  Q[n+1] = (D - P[n+1]^2)/Q[n]
  convergents: p[-1]=1, q[-1]=0; p[0]=a0, q[0]=1; p[n]=a[n]*p[n-1]+p[n-2]
  classical identity: p[n-1]^2 - D*q[n-1]^2 = (-1)^n * Q[n]
  cycle forms: F[n] = (Q[n], 2*P[n], (P[n]^2-D)/Q[n]) for n=0..L-1, disc = 4D.
"""
import math

def cf_sqrt(D):
    a0 = math.isqrt(D)
    assert a0 * a0 < D, "D must be nonsquare"
    P = [0]
    Q = [1]
    a = [a0]
    # step to n=1
    P.append(a0 * Q[0] - P[0])
    Q.append((D - P[1] * P[1]) // Q[0])
    n = 1
    L = None
    while True:
        an = (P[n] + a0) // Q[n]
        a.append(an)          # a[n] = an
        if an == 2 * a0:
            L = n
            break
        P.append(an * Q[n] - P[n])
        Q.append((D - P[n + 1] * P[n + 1]) // Q[n])
        n += 1
        if n > 50_000_000:
            raise RuntimeError("period too long")
    # extend partial quotients periodically up to index 2L (for odd L fundamental unit)
    while len(a) <= 2 * L:
        a.append(a[len(a) - L])
    # convergents p[-1..2L], q[-1..2L]; p[i] = p_{i-1}
    p = [1, a0]  # p[-1], p[0]
    q = [0, 1]   # q[-1], q[0]
    for k in range(1, 2 * L + 1):
        p.append(a[k] * p[k] + p[k - 1])
        q.append(a[k] * q[k] + q[k - 1])
    return dict(a0=a0, a=a, P=P, Q=Q, p=p, q=q, L=L)

def pell_fundamental(D, d):
    """Fundamental solution of x^2 - D y^2 = +1 (and -1 if solvable)."""
    L = d["L"]
    p, q = d["p"], d["q"]
    def conv(n):  # n >= -1
        return p[n + 1], q[n + 1]
    if L % 2 == 0:
        x1, y1 = conv(L - 1)
        assert x1 * x1 - D * y1 * y1 == 1
        return (x1, y1, 1), None
    else:
        xn, yn = conv(L - 1)
        assert xn * xn - D * yn * yn == -1
        x1, y1 = conv(2 * L - 1)
        assert x1 * x1 - D * y1 * y1 == 1
        return (x1, y1, 1), (xn, yn, -1)

def check(D, verbose=False):
    d = cf_sqrt(D)
    L = d["L"]
    P, Q, p, q, a = d["P"], d["Q"], d["p"], d["q"], d["a"]
    # identity p[n-1]^2 - D q[n-1]^2 = (-1)^n Q[n] for n=1..L
    ok_norm = True
    for n in range(1, L + 1):
        pn, qn = p[n], q[n]  # p_{n-1}, q_{n-1}
        if pn * pn - D * qn * qn != ((-1) ** n) * Q[n]:
            ok_norm = False
            if verbose:
                print(f"  D={D} n={n}: norm identity FAIL")
    # cycle forms F[n] = (Q[n], 2P[n], (P[n]^2-D)/Q[n]), n = 0..L-1
    maxc = 0
    ok_disc = True
    ok_ac = True
    for n in range(L):
        Pn, Qn = P[n], Q[n]
        assert (Pn * Pn - D) % Qn == 0
        c = (Pn * Pn - D) // Qn
        aa, bb = Qn, 2 * Pn
        if bb * bb - 4 * aa * c != 4 * D:
            ok_disc = False
        maxc = max(maxc, abs(aa), abs(bb), abs(c))
        if abs(aa) * abs(c) >= D + 1 and n > 0:
            ok_ac = False
    sD = math.isqrt(D)
    # poly-bit claim: every cycle coefficient < D+1, i.e. <= log2(D)+1 bits
    ok_bound = maxc <= D
    fu, neg = pell_fundamental(D, d)
    if verbose:
        print(f"D={D}: L={L} maxcyclecoeff={maxc} (D={D}) bound_ok={ok_bound} ac_ok={ok_ac} "
              f"disc_ok={ok_disc} normid_ok={ok_norm}")
        print(f"   fund.unit +1: {fu[0].bit_length()}b/{fu[1].bit_length()}b"
              + (f"  negPell: {neg[0].bit_length()}b/{neg[1].bit_length()}b" if neg else "  negPell: none"))
    return dict(D=D, L=L, maxc=maxc, ok=(ok_bound and ok_disc and ok_norm and ok_ac),
                fu=fu, neg=neg, d=d)

if __name__ == "__main__":
    print("=== A1: principal cycle of disc 4D: length = CF period, coeffs < 2*sqrt(D) ===")
    test_Ds = [2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 31,
               61, 94, 97, 103, 109, 125, 151, 173, 181, 277, 349, 421, 661, 1021, 3125]
    allok = True
    for D in test_Ds:
        r = check(D, verbose=True)
        allok = allok and r["ok"]
    print("ALL OK" if allok else "FAILURES")