# exact BH(n,12) check: sum zeta^(a) over a multiset vanishes iff reduced poly mod Phi_12 = x^4-x^2+1 is 0
def red12(counts):
    p=list(counts)+[0]*0
    p=p[:]  # length 12
    for k in range(11,3,-1):
        f=p[k]
        if f:
            p[k]-=f; p[k-2]+=f; p[k-4]-=f   # x^k = x^(k-2) - x^(k-4)
    return p[:4]
def is_bh(A,q=12):
    n=len(A)
    for j in range(n):
        for l in range(j+1,n):
            c=[0]*q
            for k in range(n): c[(A[j][k]-A[l][k])%q]+=1
            if any(red12(c)): return False
    return True
def bordered(e,o,K,kappa_add,gmul):
    pass
