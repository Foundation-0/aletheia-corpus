from sfprob import *
def base(R1,Rs): return s1(R1)+son(Rs)
def tri_(R2,shape): # 3 distinct sites, sorted squared distances == shape
    return three_in(R2,lambda a,b,c:sorted((e2(a,b),e2(b,c),e2(a,c)))==shape)
def paths(P,k): # connected k-site clusters inside P (sorted tuples)
    cur={(p,) for p in P};S=set(P)
    for _ in range(k-1):
        cur={tuple(sorted(c+(q,))) for c in cur for p in c for q in ((p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1)) if q in S and q not in c}
    return sorted(cur)
def five(C,flt=None): # all E(D)c_r with two pairs on a site set C
    out=[]
    for ss in it.combinations_with_replacement(C,2):
        for ts in it.product(C,repeat=2):
            for r in C:
                s=(tuple(zip(ss,ts)),r)
                if flt is None or flt(s): out.append(s)
    return out
nsites=lambda s:len({x for ab in s[0] for x in ab}|{s[1]})
def spin(C): # operators with occupied-site structure: permutation strings: {i1,i2}->{j1,j2} permutes, spectators
    return [s for s in five(C) if nsites(s)==len(C) and sorted(a for a,b in s[0])==sorted(b for a,b in s[0])]

def zz(R1,R2): # neutral operators c+_i c_j with i,j in disk(R1), |i-j|^2<=R2, plus the unit
    W=disk(R1);return [(((a,b),),O) for a in W for b in W if e2(a,b)<=R2]
UNIT=[((),O)]
def zz2(C): return [(((a,b),(c,d)),O) for a in C for b in C for c in C for d in C]
def permz(C): # singly occupied site strings: all permutations on C, first pair marked
    out=[]
    for m in range(len(C)):
        src=[C[m]]+[c for i,c in enumerate(C) if i!=m]
        for t in it.permutations(C): out.append((tuple(zip(src,t)),O))
    return out
def pairs2(R,ds): W=disk(R);return [(a,b) for a,b in it.combinations(W,2) if e2(a,b) in ds]
def fl(L_): return [z for l in L_ for z in l]
def sect(tag): return S__(tag)
def S2(t,k): return pickle.load(open(TMP+'/'+t+'.seeds2','rb'))[k]
def spc(R,ds): # S_x.sigma c_y type strings, x,y in disk(R), |x-y|^2 in ds
    W=disk(R);return [s for x in W for y in W if x!=y and e2(x,y) in ds for s in ((((x,x),),y),(((x,y),),x))]
