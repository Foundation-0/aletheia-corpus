"""Finite checks in the cyclic shift representation of the augmentation ideal."""
from math import comb

def require(condition):
    if not condition:
        raise ArithmeticError("cyclic norm check failed")

def step(row, modulus):
    return [(x-y) % modulus for x,y in zip(row[-1:]+row[:-1], row)]

def audit(p,a,e):
    q, modulus = p**a,p**e
    phi = q-q//p
    index = q-1+(e-1)*phi
    # T-1 embeds the norm quotient into the cyclic group algebra.
    row = step([1]+[0]*(q-1),modulus)
    base = [(-1)**(q-1-i)*comb(q-1,i) for i in range(q)]
    for _ in range(index-1):
        row = step(row,modulus)
    require(any(row))
    require(row == [(-p)**(e-1)*x % modulus for x in base])
    require(not any(step(row,modulus)))
    return index

count=0
for p,a in [(2,1),(3,1),(2,2),(5,1),(2,3),(3,2),(2,4),(5,2),(3,3)]:
    for e in range(1,6):
        audit(p,a,e)
        count+=1
require(audit(2,2,2)==5)
require(step([1,2],3)==[1,2])
print("C PASS prime power cases",count,"q=4 e=2 index 5 and prime-to-characteristic control")

# Solve N_q(1+D) y = 1 mod D^n. Minimal denominator is the additive order of 1.
from fractions import Fraction
from math import lcm
tested = 0
for p,a in [(2,1),(3,1),(2,2),(5,1),(2,3),(3,2),(2,4),(5,2),(3,3)]:
    q = p**a
    y = []
    for k in range(32):
        y.append((Fraction(k==0)-sum(comb(q,j+1)*y[k-j] for j in range(1,min(k+1,q))))/q)
        require(lcm(*(s.denominator for s in y))==p**(a+k//(p-1)))
        tested += 1
print("C reverse denominator checks",tested)

# Reverse residue on p-primary components. Test in the full universal ring
# over the p-local integers by dividing by F modulo D^n.
def residue(q,p,a,n):
    h,s=divmod(n-1,p-1)
    m=n-1-s
    # Compare A(D)^h p^(a+h-1) against (-1)^h p^(a-1) D^m.
    A=[(-1)**i*pow(i+1,-1,p)%p for i in range(s+1)]
    poly=[p**(a+h-1)]+[0]*(n-1)
    for _ in range(h):
        poly=[sum(v*poly[k-i] for i,v in enumerate(A) if i<=k) for k in range(n)]
    poly[m]-=(-1)**h*p**(a-1)
    co=[]
    for k in range(n):
        y=Fraction(poly[k]-sum(comb(q,i+1)*co[k-i] for i in range(1,min(q,k+1))),q)
        require(y.denominator%p != 0)
        co.append(y)

cases=0
for q in range(2,37):
    for p in range(2,q+1):
        if q%p or any(p%i==0 for i in range(2,p)):
            continue
        u,a=q,0
        while u%p==0:
            u//=p
            a+=1
        for n in range(1,18):
            residue(q,p,a,n)
            cases+=1
row=step([1,0,0],9)
rows=[row]
for _ in range(4):
    rows.append(step(rows[-1],9))
require(not any(rows[4]) and any(rows[3]))
require(all((3*x+y-z)%9==0 for x,y,z in zip(row,rows[2],rows[3])))
require(any((3*x+y)%9 for x,y in zip(row,rows[2])))
print('C reverse residue p-local division tests',cases,'q=3 n=4 correction essential')
