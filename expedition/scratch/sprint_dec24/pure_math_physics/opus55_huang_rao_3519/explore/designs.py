from itertools import combinations
def cyclic(v, base):
    return [frozenset((b+i)%v for b in base) for i in range(v)]
def fano(): return cyclic(7,[0,1,3])
def biplane7(): return [frozenset(range(7))-L for L in fano()]
def pg23(): return cyclic(13,[0,1,3,9])
def pg24(): return cyclic(21,[3,6,7,12,14])
def pg25(): return cyclic(31,[1,5,11,24,25,27])
def qr(p):  # Paley difference set QR mod p, p=3 mod 4 -> 2-(p,(p-1)/2,(p-3)/4)
    Q=sorted({(x*x)%p for x in range(1,p)}); return cyclic(p,Q)
def qr_compl(p):
    return [frozenset(range(p))-B for B in qr(p)]
def d632():
    # intersecting 2-(6,3,2): 10 triples, one from each complementary pair; standard: points Z5 u {inf}
    # blocks: {inf, i, i+1} and {i, i+2, i+4}? use known: {i,i+1,i+3} type check by search
    best=None
    trip=[frozenset(c) for c in combinations(range(6),3)]
    pairs={}
    for t in trip:
        key=min(t,frozenset(range(6))-t,key=sorted); pairs.setdefault(key,[]).append(t)
    import itertools
    keys=list(pairs)
    for choice in itertools.product(*[pairs[k_][:] for k_ in keys]):
        # each pair of points in exactly 2 blocks
        ok=True
        for a,b in combinations(range(6),2):
            if sum(1 for B in choice if a in B and b in B)!=2: ok=False;break
        if ok: return list(choice)
def pg32_planes():  # 2-(15,7,3): planes of PG(3,2): points nonzero vectors of F2^4
    pts=list(range(1,16)); idx={p:i for i,p in enumerate(pts)}
    blocks=[]
    for h in range(1,16):
        blocks.append(frozenset(idx[p] for p in pts if bin(p&h).count('1')%2==0))
    return blocks
def biplane16():
    # 2-(16,6,2): difference set in Z4xZ4: {(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)}? check
    D=[(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)]
    pts=[(a,b) for a in range(4) for b in range(4)]; idx={p:i for i,p in enumerate(pts)}
    return [frozenset(idx[((d[0]+g[0])%4,(d[1]+g[1])%4)] for d in D) for g in pts]
def check_design(B):
    pts=set().union(*B); from collections import Counter
    lam=Counter()
    for a,b in combinations(sorted(pts),2):
        lam[sum(1 for X in B if a in X and b in X)]+=1
    inter=all(X&Y for X in B for Y in B)
    return len(pts),len(B),{len(X) for X in B},dict(lam),inter
DESIGNS={'fano':fano,'biplane7':biplane7,'d632':d632,'pg23':pg23,'pg24':pg24,'qr11':lambda:qr(11),'qr11c':lambda:qr_compl(11),
 'pg32':pg32_planes,'biplane16':biplane16,'qr19':lambda:qr(19),'qr23':lambda:qr(23),'qr19c':lambda:qr_compl(19),'qr23c':lambda:qr_compl(23),'pg25':pg25}
if __name__=='__main__':
    for k,f in DESIGNS.items(): print(k,check_design(f()))
