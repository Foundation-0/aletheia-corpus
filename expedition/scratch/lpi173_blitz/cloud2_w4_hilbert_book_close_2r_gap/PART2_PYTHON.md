```python
from math import isqrt
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ArithmeticError("failed check")

def params(r):
    u, L = isqrt(10**6*r)+2, r**6
    return u*L*L, 1000*L*L, u*L

def certificate(r):
    D, C, d = params(r)
    return (C >= 2*d*r*r and r*(C+d*r*r)**2 <= D*D
            and D > 4000*r**6 and d*d >= 8*D
            and C*C > 8000*D
            and F(2999,1000)*(F(1999,1000)*r+3)
            > (2*F(D,C)+3)**2)

def build(r):
    D, C, d = params(r)
    J = range(r)
    A = [[D*int(i == j) for j in J] for i in J]
    A += [[(D+1)*int(i == j)+2*(i-j)**2-2
           for j in J] for i in J]
    A += [[C+d*j for j in J], [C+d*j*j for j in J],
          [C-d*j*(j+1) for j in J]]
    return D, A

def valid(D, A):
    n, r = len(A), len(A[0])
    if D <= 0 or any(len(v) != r or min(v) < 0 or
                     sum(a*a for a in v) > D*D for v in A):
        return False
    B = list(zip(*A))
    s = list(map(sum, B))
    H = [[n*(sum(x*y for x,y in zip(v,w))
             -2*D*D*int(i == j))
          -s[i]*s[j] for j,w in enumerate(B)]
         for i,v in enumerate(B)]
    prev = 1
    for k in range(r):
        p = H[k][k]
        if p <= 0:
            return False
        for i in range(k+1,r):
            for j in range(i,r):
                q, rem = divmod(
                    p*H[i][j]-H[k][i]*H[k][j], prev)
                check(rem == 0)
                H[i][j] = q
        prev = p
    return True

def audit(D, A, k):
    n, r = len(A), len(A[0])
    gaps = [sum((k*a-D)**2 for a in v)-2*k*k*D*D
            for v in zip(*A)]
    loss = k*(k-2)*sum(
        D*D-sum(a*a for a in v) for v in A)
    loss += 2*k*sum(a*(D-a) for v in A for a in v)
    check(loss >= 0)
    check(sum(gaps)+loss ==
          (n*(k*(k-2)+r)-2*r*k*k)*D*D)
    if min(gaps) > 0:
        check(sum(gaps) >= r and n >= 2*r+3 and n >= 9)
    return min(gaps)

def main():
    for r in range(1,13):
        A = [[int(i == j) for j in range(r)]
             for i in range(r)]*4
        A += [[0]*r]*(4*r+1)
        check(valid(1,A) and not valid(1,A[:-1]))
        check(audit(1,A,max(2,r)) > 0)
        check(audit(1,A[:2*r+2],max(2,r)) <= 0)

    check(not certificate(36))

    for r in [*range(37,4097),10**12,10**50]:
        check(certificate(r))

    for r in (37,38,40,49,64):
        D,A = build(r)
        check(valid(D,A) and audit(D,A,r) > 0)
        check(audit(D,A[:-1],r) <= 0
              and not valid(D,A[:-1]))
        check(not valid(D,A[:-3]+[A[-3]]*3))

    print("PASS: 22 matrix rejections, 17 accepts, "
          "4062 parameter checks")

if __name__ == "__main__":
    main()
```

```json
{
  "title": "Optimal additive constant three for Hilbert-Book matrices",
  "tex": "n_{\\min}(r)\\ge 2r+3,\\qquad n_{\\min}(r)=2r+3\\quad(r\\ge37)",
  "text": "Coordinate coercivity and nonnegative row geometry force n(r-1)>2r^2 for r>=2. A rescaled three-moment construction attains the resulting integer lower bound from rank 37.",
  "evidence": {
    "lower_bound": "Lean 4.36.0, import Init only, compiled, zero axiom dependencies",
    "upper_bound": "Analytic proof and independent exact arithmetic checks. Lean formalization outstanding.",
    "oracle": "12/12 executions passed across three rounds of four Python modes, with 22 negative matrix controls, 17 positive matrices and 4062 parameter checks per execution. Zero bare asserts and zero floating-point arithmetic.",
    "priority": "Independent literature priority unverified"
  },
  "problem": "Determine the minimum arm count under the stated nonnegative integer matrix and strict coercivity conditions for rational Hilbert-Book signed-inertia realizations."
}
```