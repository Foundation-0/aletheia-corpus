from math import gcd
def delta(m, n):
    best = None
    for i in range(1, 2*m):
        for j in range(1, 2*n):
            if gcd(i, m) == 1 and gcd(j, n) == 1 and gcd(2*m-i, 2*n-j) == 1:
                if best is None or i*j < best[0]:
                    best = (i*j, i, j)
    return best
def D3(m, n): return 4*m*n - delta(m, n)[0]
