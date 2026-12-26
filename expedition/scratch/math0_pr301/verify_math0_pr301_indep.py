"""Partial independent arithmetic audit. Does not verify the asymptotic theorem."""
from pathlib import Path
import re

K = 211815584 * 4000
checks = 0

def check(value, name):
    global checks
    checks += 1
    if not value:
        raise ValueError(name)

def clog(x):
    return (x - 1).bit_length()

def room(d, u):
    if 63 * u < 5136 * d + 126:
        return False
    for a in range(512, 575):
        if (48*d+2)*a+2+64*(33*d*a//63+1) > u*a:
            return False
    return True

def min_u(d):
    u = (5136*d+126+62)//63
    while not room(d, u):
        u += 1
    return u

def data(t,d,u,b,l):
    D = 16*d*(l+3)
    j = u+8*d+1
    r = b*D
    m = 1 << l
    n = clog(64*(r+m+D+j))
    P = n*(2*m+7)*K*r*(m+1)
    return D,j,r,m,n,P

source = Path('snapshot/studies/abc-improved/lean/AbcImproved/Tuned.lean').read_text()
rows = [tuple(map(int,x)) for x in re.findall(r'sharp_rat_of_certificate (\d+) \(d := (\d+)\) \(u := (\d+)\) \(b := (\d+)\) \(l := (\d+)\) \(n := (\d+)\) \(e := (\d+)\)',source)]
check(len(rows)==13 and [r[0] for r in rows]==list(range(13)), 'row extraction')
for t,d,u,b,l,n,e in rows:
    D,j,r,m,nn,P = data(t,d,u,b,l)
    check(d>0 and r>=512,'positive and size')
    check(room(d,u),'room')
    check((r*j+48*(D+j)+2)*(t+2)<=r*D,'slope')
    check(64*(r+m+D+j)<=2**n and n==nn,'bound')
    check(P<=2**e and P>2**(e-1),'threshold')

# For t=0 room forces j >= (5640d+189)/63. Slope forces
# 2*j < D, hence l >= 9. Outside d<=96, b<=256, r>=192*97.
# The threshold product is increasing in r and m; the bound on n also
# increases with r. Thus the following excludes all outside tuples.
r0 = 192*97
p0 = clog(64*r0)*(2*512+7)*K*r0*513
check(2*5640 > 63*16*11,'l lower bound')
check(p0>2**74,'outside lower bound')
# Inside, for fixed d,l the least u and least feasible b minimize the
# product. Once a lower bound exceeds 2**74, larger l are excluded.
candidates=0
for d in range(1,97):
    u=min_u(d)
    j=u+8*d+1
    l=9
    while True:
        D=16*d*(l+3)
        m=1<<l
        lower=clog(64*D)*(2*m+7)*K*D*(m+1)
        if lower>2**74:
            break
        den=D*(D-2*j)
        if den>0:
            num=2*(48*(D+j)+2)
            b=max(1,(512+D-1)//D,(num+den-1)//den)
            if b<=256:
                candidates+=1
                *_,P=data(0,d,u,b,l)
                check(P>2**74,'floor candidate')
        l+=1
print('PASS: 13 certificate rows, exact four conditions and least exponents')
print('PASS: global e(0) >= 75, attained by row 0')
print('Floor candidates checked:',candidates)
print('Explicit checks:',checks)
print('NOT CHECKED: global optimality for rows 1..12, asymptotic proof, counterfactuals')
