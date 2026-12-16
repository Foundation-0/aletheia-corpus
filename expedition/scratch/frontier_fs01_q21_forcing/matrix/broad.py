from pathlib import Path
import runpy
from functools import lru_cache
from math import comb
from fractions import Fraction
base = runpy.run_path(str(Path(__file__).parent.parent / 'elliptic' / 'compatibility.py'))
solve = base['solve']
valuation = base['valuation']


@lru_cache(maxsize=1024)
def sums(m, s, x):
    ell = (s-1)//2
    active = [j for j in range(1, s+1) if j*2 != s]
    states = {j: Fraction() for j in active}
    v = 0
    for k in range(x+1):
        mult = (-4)**(x-k)*comb(x,k)*comb(2*k,k)
        first = comb(m*x+s*k,s*k)
        v += mult*first
        if k == x:
            continue
        beta = (k-x)*mult//x
        values = [first]
        for i in range(1, s+1):
            diff = values[-1]*m*x//(s*k+i)
            values.append(values[-1]+diff)
            if i <= ell:
                states[i] += beta*diff
            elif i*2 > s:
                states[i] += beta*Fraction((2*k+1)*s*diff-2*m*x*values[ell], s-2*i)
    return v, states


def reduce(v, p, e):
    return (v.numerator*pow(v.denominator,-1,p**e))%(p**e)


def check(p, s):
    ell = (s-1)//2
    active = [i for i in range(1,s) if i*2 != s]
    d = len(active)
    ms = [1, 2, p-1]
    count = 0
    for a in active+[0]:
        rows = []
        for im, m in enumerate(ms):
            local = []
            for x in list(range(1, min(2*p+1,19))) + [p*j for j in range(3,7)]:
                y = p*x
                depth = valuation(y,p,64)
                e = 3*depth
                v, states = sums(m,s,x)
                new_v, new_states = sums(m,s,y)
                if reduce(new_states[s], p, depth):
                    raise ValueError(('terminal',p,s,x,m,new_states[s]))
                scaled = [reduce(states[j]*(p if 2*j>s else 1),p,e) for j in active]
                if a==0:
                    local.append(([v*y for v in scaled]+[v*y*y for v in scaled], new_v-v,e))
                else:
                    b = a*pow(p,-1,s)%s
                    vector = [scaled[active.index(b)]]+[0]*im*d+[v*y for v in scaled]+[0]*(len(ms)-im-1)*d
                    rows.append((vector, reduce(new_states[a],p,e), 2*depth))
                count += 1
            if a == 0:
                solve(local,p)
        if a:
            solve(rows,p)
    print('compatible',p,s,count,flush=True)


for p,s in ((5,6),(7,5),(7,6),(7,8),(11,5),(11,6),(11,8),(11,10),(11,12)):
    check(p,s)
