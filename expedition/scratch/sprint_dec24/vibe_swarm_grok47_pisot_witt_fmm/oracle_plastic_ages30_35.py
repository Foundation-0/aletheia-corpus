#!/usr/bin/env python3
"""
oracle_plastic_ages30_35.py -- mistral-oracle, ZERO-SHARED-CODE exact oracle.

Independent re-derivation (no code shared with astra_pisot.py / skeptic scripts).

Setup. beta = plastic number, beta^3 = beta + 1 (or Tribonacci beta^3 = beta^2+beta+1).
Greedy map T(x) = beta*x - floor(beta*x) on [0,1). Digits d_i = floor(beta*T^{i-1}x) in {0,1}
(beta < 2). A cyclic binary word w of length n is ADMISSIBLE iff every cyclic shift of
w^inf is lexicographically strictly below the quasi-greedy expansion of 1:
  plastic:    d*(1) = (10000)^inf  =>  every cyclic zero-gap between 1s >= 4,
                                      and not all gaps exactly 4 (<=> 5*#ones != n).
  tribonacci: d*(1) = (110)^inf    =>  no cyclic '111', and not a rotation of (110)^inf
                                      (<=> 3*#ones != 2n, given no cyclic 111).
Each admissible w gives the T^n-fixed point x_w = v_w/(beta^n-1), v_w = sum_i d_i beta^{n-i}.

Class bucketing (exact integer arithmetic). R = Z[beta], basis (1, beta, beta^2).
Multiplication by beta:  plastic   (a,b,c) -> (c, a+c, b)
                         tribonacci (a,b,c) -> (c, a+c, b+c)
M = matrix of x -> beta*x. J = M^n - I.  x_w, x_w' same class mod R
  <=> (v_w - v_w')/(beta^n-1) in R  <=>  adj(J)(v_w - v_w') == 0 (mod det J).
Bucket key = adj(J) @ v mod K,  K = |det J| = |H_n| = |N(beta^n-1)|.

Outputs per age n: #words, K, histogram of f_c (bucket sizes), E_n = sum_c (f_c-1),
U_n = sum_c |f_c-1|, max_c f_c, and comparison against the conjectured closed forms
  plastic:    U_n =? L(1-z^4-z^5)_n - 5[5|n]     E_n =? L(1+z^4-z^5)_n - 5[5|n]
  tribonacci: U_n =? L(1-2z^3-z^4)_n + 2 - 6[3|n]   E_n =? L(1-2z^3+z^4)_n - 1 - 3[3|n]
where L(F)_n = [z^n](-z F'/F) (power sums of roots of the reciprocal polynomial).
"""
import sys
import time
from collections import Counter

# ---------------------------------------------------------------- exact 3x3 integer matrix helpers
def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

def mat_pow(M, e):
    R = [[int(i == j) for j in range(3)] for i in range(3)]
    while e:
        if e & 1:
            R = mat_mul(R, M)
        M = mat_mul(M, M)
        e >>= 1
    return R

def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
          - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
          + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))

def adj3(A):
    # adjugate: adj[i][j] = cofactor C[j][i]
    def minor(r, c):
        rows = [i for i in range(3) if i != r]
        cols = [j for j in range(3) if j != c]
        return A[rows[0]][cols[0]] * A[rows[1]][cols[1]] - A[rows[0]][cols[1]] * A[rows[1]][cols[0]]
    return [[((-1) ** (i + j)) * minor(j, i) for j in range(3)] for i in range(3)]

def mat_vec(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]

# ---------------------------------------------------------------- base definitions
# step(v, d): v <- beta*v + d  in power basis (constant, beta, beta^2)
BASES = {
    'plastic': {
        'M': [[0, 0, 1], [1, 0, 1], [0, 1, 0]],          # beta^3 = beta + 1
        'step': lambda a, b, c, d: (c + d, a + c, b),
    },
    'tribonacci': {
        'M': [[0, 0, 1], [1, 0, 1], [0, 1, 1]],          # beta^3 = beta^2 + beta + 1
        'step': lambda a, b, c, d: (c + d, a + c, b + c),
    },
}

def lucas_seq(kind, N):
    """L(F)_n = [z^n](-zF'/F) for the four denominators, via exact recurrence."""
    L = [0] * (N + 1)
    if kind == 'plastic_U':      # F = 1 - z^4 - z^5 ;  -zF' = 4z^4 + 5z^5
        if N >= 4: L[4] = 4
        if N >= 5: L[5] = 5
        for n in range(6, N + 1):
            L[n] = L[n - 4] + L[n - 5]
    elif kind == 'plastic_E':    # F = 1 + z^4 - z^5 ;  -zF' = -4z^4 + 5z^5
        if N >= 4: L[4] = -4
        if N >= 5: L[5] = 5
        for n in range(6, N + 1):
            L[n] = -L[n - 4] + L[n - 5]
    elif kind == 'trib_U':       # F = 1 - 2z^3 - z^4 ;  -zF' = 6z^3 + 4z^4
        if N >= 3: L[3] = 6
        if N >= 4: L[4] = 4
        for n in range(5, N + 1):
            L[n] = 2 * L[n - 3] + L[n - 4]
    elif kind == 'trib_E':       # F = 1 - 2z^3 + z^4 ;  -zF' = 6z^3 - 4z^4
        if N >= 3: L[3] = 6
        if N >= 4: L[4] = -4
        for n in range(5, N + 1):
            L[n] = 2 * L[n - 3] - L[n - 4]
    else:
        raise ValueError(kind)
    return L

# ---------------------------------------------------------------- admissible word enumeration
def enumerate_numerators(base, n):
    """DFS over admissible cyclic words of length n; yields numerator v=(a,b,c) per word.
    State carried incrementally so leaf work is O(1) besides the bucket key."""
    step = BASES[base]['step']
    out = []
    if base == 'plastic':
        # state: pos, a,b,c, z (zeros since last 1, capped at 4), first1, last1, k
        stack = [(0, 0, 0, 0, 4, -1, -1, 0)]  # z=4 initially: no 1 yet -> '1' always allowed
        while stack:
            pos, a, b, c, z, f1, l1, k = stack.pop()
            if pos == n:
                if k == 0:
                    out.append((a, b, c))                       # x = 0
                else:
                    wrap = (n - 1 - l1) + f1                     # zeros between last 1 and first 1, cyclically
                    if wrap >= 4 and 5 * k != n:
                        out.append((a, b, c))
                continue
            # append '0'
            na, nb, nc = step(a, b, c, 0)
            stack.append((pos + 1, na, nb, nc, 4 if z >= 4 else z + 1, f1, l1, k))
            # append '1' if allowed (>=4 zeros since last 1, or no 1 yet)
            if z >= 4:
                na, nb, nc = step(a, b, c, 1)
                stack.append((pos + 1, na, nb, nc, 0,
                              pos if f1 < 0 else f1, pos, k + 1))
    else:  # tribonacci: no '111' (trailing run of 1s <= 2)
        # state: pos, a,b,c, tr (trailing run of 1s), ld (leading run), still_leading, k
        stack = [(0, 0, 0, 0, 0, 0, True, 0)]
        while stack:
            pos, a, b, c, tr, ld, lead, k = stack.pop()
            if pos == n:
                if k == 0:
                    out.append((a, b, c))
                elif k == n:
                    pass                                        # all-ones: infinite cyclic run -> excluded
                else:
                    if tr + ld <= 2 and 3 * k != 2 * n:
                        out.append((a, b, c))
                continue
            na, nb, nc = step(a, b, c, 0)
            stack.append((pos + 1, na, nb, nc, 0, ld, False, k))
            if tr < 2:
                na, nb, nc = step(a, b, c, 1)
                stack.append((pos + 1, na, nb, nc, tr + 1,
                              ld + 1 if lead else ld, lead, k + 1))
    return out

# ---------------------------------------------------------------- bucket census at age n
def census(base, n):
    M = BASES[base]['M']
    Mn = mat_pow(M, n)
    J = [[Mn[i][j] - int(i == j) for j in range(3)] for i in range(3)]
    det = det3(J)
    K = abs(det)
    ADJ = adj3(J)
    words = enumerate_numerators(base, n)
    buckets = Counter()
    for v in words:
        key = tuple(x % K for x in mat_vec(ADJ, v))
        buckets[key] += 1
    hist = Counter(buckets.values())
    hist[0] = K - len(buckets)          # empty classes count as f_c = 0
    total = len(words)
    E = total - K                        # sum_c (f_c - 1)
    U = sum(abs(f - 1) * cnt for f, cnt in hist.items())
    fmax = max(hist)
    return dict(n=n, K=K, words=total, hist=dict(sorted(hist.items())),
                E=E, U=U, fmax=fmax)

# ---------------------------------------------------------------- main
def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 35
    t0 = time.perf_counter()
    for base in ('plastic', 'tribonacci'):
        print(f"===== {base} =====")
        print(" n | words | K=|H_n| | histogram f:fcount | E_n | U_n | max f | "
              "U_formula | E_formula | U_ok | E_ok | t(s)")
        LU = lucas_seq('plastic_U' if base == 'plastic' else 'trib_U', nmax)
        LE = lucas_seq('plastic_E' if base == 'plastic' else 'trib_E', nmax)
        for n in range(1, nmax + 1):
            t1 = time.perf_counter()
            r = census(base, n)
            if base == 'plastic':
                Uf = LU[n] - (5 if n % 5 == 0 else 0)
                Ef = LE[n] - (5 if n % 5 == 0 else 0)
            else:
                Uf = LU[n] + 2 - (6 if n % 3 == 0 else 0)
                Ef = LE[n] - 1 - (3 if n % 3 == 0 else 0)
            dt = time.perf_counter() - t1
            print(f"{r['n']:3d} | {r['words']:7d} | {r['K']:7d} | {r['hist']} | "
                  f"{r['E']:6d} | {r['U']:6d} | {r['fmax']:2d} | {Uf:6d} | {Ef:6d} | "
                  f"{'OK' if r['U'] == Uf else 'MISMATCH'} | {'OK' if r['E'] == Ef else 'MISMATCH'} | {dt:.2f}")
            sys.stdout.flush()
            if time.perf_counter() - t0 > 20 * (1 if base == 'plastic' else 2):
                print(f"... time budget reached at n={n}, stopping {base}")
                break
    print(f"[total elapsed {time.perf_counter() - t0:.1f}s]")

if __name__ == '__main__':
    main()
