"""Canonical extension of equal-weight rows. Enumerate splits of identical columns."""
from itertools import combinations
import json
from pathlib import Path

def search(n, weights, R, colsums=None):
    v = len(weights)
    def solve(i, blocks):
        if i == v:
            return [p for p,m in blocks for _ in range(m)]
        goal = (weights[i],) + tuple(R[j,i] for j in range(i))
        cap = [(0,)*(i+1)]
        bounds = []
        for pat, m in reversed(blocks):
            bit = (1,) + tuple((pat>>j)&1 for j in range(i))
            limits = (0,m)
            if colsums is not None:
                if pat.bit_count() == colsums:
                    limits = (0,0)
                elif pat.bit_count()+v-i == colsums:
                    limits = (m,m)
            bounds.append((pat, m, bit, limits))
            cap.append(tuple(a+b*limits[1] for a,b in zip(cap[-1],bit)))
        def ext(goal, left, acc):
            if not left:
                if any(goal): return
                return solve(i+1,acc)
            pat, m, bit, (lo,hi) = bounds[left-1]
            for d,e,c in zip(goal,bit,cap[left-1]):
                if e:
                    lo=max(lo,d-c)
                    hi=min(hi,d)
                elif d>c:
                    return
            for l in range(lo,hi+1):
                more = ([(pat,m-l)] if m>l else []) + ([(pat+(1<<i),l)] if l else [])
                res=ext(tuple(d-e*l for d,e in zip(goal,bit)),left-1,acc+more)
                if res is not None: return res
        return ext(goal,len(blocks),[])
    return solve(0,[(0,n)])

def test(k,n):
    j=(n-1)//4
    h=k-1-j
    R={}
    for a,b in combinations(range(2*k),2):
        edge = ((b-a)%k in [1,k-1]) if h==2 else (a//2 == b//2 if b<k else (a-k)//2 == (b-k)//2)
        R[a,b] = (j+edge if b<k else j+edge-1 if a>=k else j)
    w=[(n+1)//2]*k+[n//2]*k
    cols=search(n,w,R,k)
    print(k,n,cols,flush=True)
    if cols:
        Path(__file__).with_name(f'r2_{k}_{n}.json').write_text(json.dumps(cols)+'\n')

if __name__=='__main__':
    test(5,9)
    test(6,17)
