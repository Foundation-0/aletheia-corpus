exec(open('work/explore.py').read().split("K=int")[0])
def dbl(a,n): 
    return sum(3<<(2*i) for i in range(n) if a>>i&1)
def Ms(m):
    R=comp(m); return R,{a for a in range(1<<m) if len(R[a])==1<<(m-bin(a).count('1'))}
for n in range(1,7):
    R1,M1=Ms(n);R2,M2=Ms(2*n)
    hom=all(R2[dbl(a,n)][dbl(b,n)%len(R2[dbl(a,n)])]==dbl(R1[a][b%len(R1[a])],n) for a in range(1<<n) for b in range(1<<n))
    pres=all((dbl(a,n) in M2)==(a in M1) for a in range(1<<n))
    P=[a for a in M1 if (1<<n)-1-a in M1]
    print(n,'hom',hom,'pres',pres)
    for ext in range(1,3):
        R3,M3=Ms(2*n+ext)
        for e in range(1<<ext):
            print('   ext',format(e,'0%db'%ext),'all M1:',all(dbl(a,n)|e<<(2*n) in M3 for a in M1), 'pairs:',all(dbl(a,n)|e<<(2*n) in M3 for a in P), 'of all masks w/ period: ',)
# full lattice: a in A_n arbitrary ; periods
for n in range(1,6):
    R1,_=Ms(n);R2,_=Ms(2*n)
    print(n,[ (len(R1[a]),len(R2[dbl(a,n)])) for a in range(1<<n)][:16])
