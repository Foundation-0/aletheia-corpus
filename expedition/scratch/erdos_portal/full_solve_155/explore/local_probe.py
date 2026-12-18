# quick exploration of Local(m,h): P,Q subsets of [0,h], 0 in both, Sidon, D+(P) ∩ D+(Q) = {}, and
# for all i in 0..h+1: |P ∩ [0,i-1]| + |Q ∩ [0,h-i]| >= m+1
import sys
def sidon_sets(h, maxsize):
    out=[]
    def rec(cur, diffs, nxt):
        out.append((tuple(cur), frozenset(diffs)))
        if len(cur)==maxsize: return
        for x in range(nxt, h+1):
            nd=[x-c for c in cur]
            if any(d in diffs for d in nd): continue
            rec(cur+[x], diffs|set(nd), x+1)
    rec([0], set(), 1)
    return out
def feasible(m,h):
    S=sidon_sets(h, m+3)
    # cumulative counts
    def cum(s):
        c=[0]*(h+2)  # c[x+1]=|s∩[0,x]|
        for x in s: c[x+1]+=1
        for i in range(1,h+2): c[i]+=c[i-1]
        return c
    C=[(s,d,cum(s)) for s,d in S]
    big=[x for x in C if x[2][h+1]>=m+1]
    for p,dp,cp in big:
        for q,dq,cq in big:
            if dp & dq: continue
            if all(cp[i]+cq[h-i+1]>=m+1 for i in range(h+2)):
                return (p,q)
    return None
m=int(sys.argv[1])
for h in range(1,200):
    r=feasible(m,h)
    if r: print("m",m,"c_m",h,"witness",r); break
