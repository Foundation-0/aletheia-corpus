from b import *
def translate(K,r):
    a,b,c=K
    t={((a*i+b*j)%r,(c*j)%r) for i in range(r) for j in range(r)}
    G={}
    for l in range(c):
        for k in range(a):
            i=l*a+k
            j=min(((k+u)%r,(l+v)%r) for u,v in t)
            if j not in G:
                G[j]=bytearray((a*c+7)//8)
            G[j][i//8]|=1<<(i%8)
    return len(t),[int.from_bytes(J,"little") for J in G.values()]

def find(D):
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
    Q=[[],[]]
    for pr in rem:
        d,p,x,y=pr
        h=gcd(d,a*x,b*x+c*y)
        Q[int(d%7==0 or d%11==0 or d%13==0)].append((D//d*h,data(pr,h)))
    powers=[translate(K,r) for r in [4,3,5]]
    best=None
    W=F(53,1000)
    V=F(72,1000)
    def score(T,G):
        return sum(s*max((T&w).bit_count() for w in B) for s,B in G)
    for I in product(*(range(v) for v in moduli)):
        U=(1<<N)-1
        for B,i in zip(M,I):
            U^=U&B[i]
        for i,m in enumerate([0]):
            T=U&~m
            for j,n in enumerate(powers[1][1]):
                R=T&~n
                miss=R.bit_count()*D-score(R,Q[0])-score(R,Q[1])
                extra=D*max((R&w).bit_count() for w in powers[2][1])//5
                extra+=D*max((R&w).bit_count() for w in powers[0][1])
                answer=1-(miss-extra-W*R.bit_count()*D)/(N*D)
                if best is None or answer>best[0]:
                    best=(answer,I,i,j,F(miss,N*D),F(extra,N*D),int(answer*1000000))
    print(best)
if __name__=='__main__':
    find(720720)
