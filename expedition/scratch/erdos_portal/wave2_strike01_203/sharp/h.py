from d import *
def analyze(D):
    P=family(D)
    core=[r for r in P if r[1]<=19]
    rem=[r for r in P if r[1]>19]
    H=[(1,0,1)]
    for pr in core:
        H.append(hnf(H[-1],pr))
    moduli=[pr[0]*(a*c)//(u*w) for pr,(a,b,c),(u,v,w) in zip(core,H,H[1:])]
    a,b,c=K=H[-1]
    N=a*c
    print('H',K,'N',N,'mods',moduli)
    def data(pr,d):
        _,_,x,y=pr
        G=[bytearray((N+7)//8) for j in range(d)]
        for l in range(c):
            for k in range(a):
                i=l*a+k
                G[(x*k+y*l)%d][i//8]|=1<<(i%8)
        return [int.from_bytes(J,'little') for J in G]
    M=[data(pr,pr[0]) for pr in core]
    Q=[]
    scale=D*48*120*168
    for pr in rem:
        d,p,x,y=pr
        h=gcd(d,a*x,b*x+c*y)
        s=scale//d*h
        for r in [7,11,13]:
            if d%r==0:s=s//(r*r-1)*r*r
        Q.append((s,data(pr,h)))
    powers=[translate(K,r) for r in [3,4,5]]
    Q.append((scale//5,powers[-1][1]))
    def score(T):
        return T.bit_count()*scale-sum(s*max((T&w).bit_count() for w in B) for s,B in Q)
    hit=0
    best=N*scale
    for I in product(*(range(v) for v in moduli)):
        U=(1<<N)-1
        for B,i in zip(M,I):
            U^=U&B[i]
        unhit=score(U)
        for i,m in enumerate(powers[0][1]):
            T=U&~m
            if unhit-(U.bit_count()-T.bit_count()+max((T&w).bit_count() for w in powers[1][1]))*scale>=best:continue
            miss=score(T)
            hit+=1
            for j,n in enumerate(powers[1][1]):
                R=T&~n
                if miss-(T.bit_count()-R.bit_count())*scale>=best:continue
                C=score(R)
                hit+=1
                if C<best:
                    best=C
                    arg=(I,i,j)
    print(hit,best,arg,F(best,N*scale),1-F(best,N*scale)*F(949,1000))
if __name__=='__main__':
    analyze(5040)
    analyze(720720)
    analyze(1441440)
