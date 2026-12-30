from math import comb
def ok(k,Np):
    for u0 in range(2,k+1):
        rhs=sum(comb(3*k-1,u-1)*comb(Np,k-u) for u in range(u0+1,k+1))
        if not comb(Np,k-u0)>rhs: return False
    return True
for k in range(3,9):
    Np=2*k
    while not ok(k,Np): Np+=1
    # monotone: verify a window beyond
    assert all(ok(k,x) for x in range(Np,Np+2000))
    print(k,'N1=',Np,'n1=',Np+3*k+1)
