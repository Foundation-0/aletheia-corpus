"""Exact finite-order transfer of Heilman-Jones-Malavolta (arXiv:2609.25462) Theorem 7.1.
CITED, not reproved here: sup_{n>=1} ||P_{1,0}-(37/50)P_{2,1}||_{inf->1} < 2857/4000 on Gaussian C^n.
Field F=Z/|Z| in C^n, rho=|Z|^2 ~ Gamma(n).  Z_k L_l^{(n)}(rho) has bidegree (l+1,l), so
 |P10 F|^2 = m^2/n,  |P21 F|^2 = (E rho^{1/2}(n+1-rho))^2/E rho(n+1-rho)^2 = (m/2)^2/(n(n+1)),
 m = E rho^{1/2} = Gamma(n+1/2)/Gamma(n) = sqrt(pi) (2n)!/(4^n n! (n-1)!)."""
from fractions import Fraction as F
from math import factorial as f
PI_LO = F(314159265358979, 10**14)
CLAIM = {2: "1.175443971182049", 3: "1.219319986792389", 4: "1.251721606631756",
         5: "1.271720640068918", 6: "1.285285111635076"}
CAP = {3: "1.219320120", 4: "1.251721780", 5: "1.271720860", 6: "1.285285390"}
def rising(n, k):
    # E rho^k
    v = 1
    for i in range(k): v *= n+i
    return v
for n in range(2, 7):
    m2 = PI_LO*F(f(2*n), 4**n*f(n)*f(n-1))**2
    # E rho^{3/2} = (n+1/2) m
    c1 = (n+1)-(n+F(1, 2))
    norm = (n+1)**2*rising(n, 1)-2*(n+1)*rising(n, 2)+rising(n, 3)
    if c1 != F(1, 2) or norm != n*(n+1): raise SystemExit("moment")
    score = m2/n-F(37, 50)*m2*c1**2/norm
    r = score*F(4000, 2857)
    v = r.numerator*10**12//r.denominator
    msg = "BEATS package bound" if r > F(CLAIM[n]) else "below package bound"
    if n in CAP: msg += ", above package radial ceiling" if r > F(CAP[n]) else ", not above ceiling"
    print("K_G^C(%d) > %d.%012d   package %s   %s" % (n, v//10**12, v % 10**12, CLAIM[n], msg))
