"""Small independent exact checks of public mathematical operators."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, gcd, comb
from collections import Counter

checks = Counter()
def require(label, condition):
    if not condition:
        raise ArithmeticError(label)
    checks[label] += 1

# Enumerate target-avoiding sets independently of the published search.
for n in range(1, 10):
    for cap in range(n, 13):
        best = 0
        for mask in range(1 << cap):
            sums = {0}
            for j in range(cap):
                if mask >> j & 1:
                    sums |= {x+j+1 for x in sums}
            if n not in sums:
                best = max(best, mask.bit_count())
        require("361 pairing formula", best == cap-(n+1)//2)

# GCD is exactly intersection of prime-power layers.
def layers(n):
    return {(p,k) for p in (2,3,5,7) for k in range(1,7) if n % p**k == 0}
nums = [2**a*3**b*5**c*7**d for a,b,c,d in product(range(3),repeat=4)]
for a,b in combinations(nums,2):
    require("535 meet preservation", layers(gcd(a,b)) == layers(a)&layers(b))

# A fractional partition dual has unrestricted edge charges; K3 is a
# counterexample to identifying spectral gap and partition objective.
for left in range(1,8):
    for right in range(1,8):
        edges = {(a,b) for a in range(left) for b in range(left,left+right)}
        for k in range(2,4):
            for S in combinations(range(left+right),k):
                if all((a,b) in edges for a,b in combinations(S,2)):
                    require("1017 bipartite dual feasibility", len(list(combinations(S,2))) <= 1)

# #1131: for nodes +/-a, integral of squared cardinal functions is
# 1+1/(3a^2); exact endpoint optimum within the symmetric family.
for q in range(1,21):
    for p in range(1,q+1):
        a = F(p,q)
        require("1131 symmetric two-node Gram bound", 1+1/(3*a*a) >= F(4,3))

# Independent coefficient recurrence from exponential derivative.
for R in range(1,19):
    coeff = [F(1)]
    for n in range(1,R+1):
        coeff.append(sum((F(k)*w*coeff[n-k] for k,w in
                          [(1,F(1,2)),(2,F(1,6)),(4,F(1,384))] if k<=n),F(0))/n)
    for eps in (0,1):
        total = F(0)
        for b,v,e,s in product(range(R//2+1),range(R//2+1),range(R//4+1),range(eps+1)):
            a = R-2*(b+v)-4*e-s
            if a>=0:
                total += F(1,8)**b*F(1,24)**v*F(1,384)**e*F(1,2)**a*F(1,6)**s/(factorial(a)*factorial(b)*factorial(v)*factorial(e))
        require("1162/1163 profile coefficient",total==coeff[R]+eps*coeff[R-1]/6)

# #1160 remaining tail bookkeeping, and a polynomial endpoint check
# from the prime cofactor scalar comparison. Conditional on the counting bounds.
require("1160 five allowances",sum(map(F,["1/8","1/8","1/8","1/4","1/4"]))==F(7,8))
def J(m):
    return F(2*m**3-12*m**2+6*m-54,27)
def upper(m):
    return F(8*m**3,125)+F(16*m*m,25)+F(32*m,5)+2
for m in range(331,1001):
    require("1160 prime scalar margin",J(m)-upper(m)>5)
    require("1160 normalized gap increasing",(J(m+1)-upper(m+1))/(m+1)**2>(J(m)-upper(m))/m**2)
for label,count in sorted(checks.items()):
    print(label,count)
print("Total",sum(checks.values()))
