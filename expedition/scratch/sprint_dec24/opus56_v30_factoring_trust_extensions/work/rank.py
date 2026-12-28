from itertools import combinations, product
L=range(3); subs=range(8)
# rank<=2 test: rows=family, cols = 8 subsets
def rows(fam): return [sum(1<<S for S in subs if T&S) for T in fam]
def rank(fam):
    R=[r for r in set(rows(fam)) if r]
    if not R: return 0
    # schein rank: choose B's; maximal rect: B = AND of subset of rows
    cand=set()
    n=len(R)
    for m in range(1,1<<n):
        b=255
        for i in range(n):
            if m>>i&1: b&=R[i]
        if b: cand.add(b)
    cand=list(cand)
    for k in range(1,4):
        for c in combinations(cand,k):
            if all(__import__('functools').reduce(lambda x,y:x|y,[b for b in c if b&~r==0],0)==r for r in R): return k
def singles(f): return all((1<<k) in f for k in L)
def weak(f):
    for T in product(f,repeat=3):
        if all(T[i]>>i&1 for i in L) and all(not(T[i]>>j&1 and T[j]>>i&1) for i in L for j in L if i<j): return True
    return False
def distinct3(f): return len({t for t in f if t})
bad=[];from collections import Counter
c=Counter()
for m in range(256):
    f=[t for t in subs if m>>t&1]
    r=rank(f); c[r]+=1
    if (r==3)!=weak(f): bad.append((f,r,weak(f)))
print(c,len(bad),bad[:12])
print("rank3 without singles:",sum(1 for m in range(256) if rank(f:=[t for t in subs if m>>t&1])==3 and not singles(f)))
