"""Independent check: M_n(k) = n / gcd(n, C(n,k)) computed from Legendre factorial valuations (no Lucas code)."""
import sys
from codom import factorint
def vfact(m, p):
    s = 0
    while m: m //= p; s += m
    return s
def gcd_n_binom(n, k):
    g = 1
    for p, a in factorint(n).items():
        v = vfact(n, p) - vfact(k, p) - vfact(n-k, p)
        g *= p ** min(a, v)
    return g
if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2])
    g = gcd_n_binom(n, k)
    print(n, k, "k<=n/2:", k <= n//2, "gcd=", g, "n/gcd=", n//g)
