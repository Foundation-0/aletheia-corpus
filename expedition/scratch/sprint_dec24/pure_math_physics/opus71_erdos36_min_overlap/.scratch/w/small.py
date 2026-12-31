import numpy as np,sys,itertools,time
from scipy.optimize import linprog
import scipy.sparse as sp
def lp(n,level):
    N=2*n
    if level=="mix":
        subs=[s for s in itertools.combinations(range(N),n)]
        A=np.zeros((2*N-1,len(subs)))
        for c,s in enumerate(subs):
            S=set(s)
            for a in s:
                for b in range(N):
                    if b not in S:A[b-a+N-1,c]+=1
        true=A.max(0).min()
        r=linprog(np.r_[np.zeros(len(subs)),1],A_ub=np.c_[A,-np.ones(2*N-1)],b_ub=np.zeros(2*N-1),A_eq=np.r_[np.ones(len(subs)),0][None],b_eq=[1],method="highs")
        return r.fun,true
    ix={}
    def v(*t):
        t=tuple(sorted(set(t)));return ix.setdefault(t,len(ix))
    v();[v(i) for i in range(N)];[v(i,j) for i in range(N) for j in range(i)]
    if level>=3:[v(*t) for t in itertools.combinations(range(N),3)]
    if level>=4:[v(*t) for t in itertools.combinations(range(N),4)]
    n0=len(ix);R=[];b=[];E=[];eb=[]
    k={2:2,2.5:3,3:3,4:4}[level]
    if level!=2.5:
        for T in itertools.combinations(range(N),k):
            for m in range(k+1):
                for U in itertools.combinations(T,m):
                    # P(U in, T\U out)>=0
                    row=np.zeros(n0+1);rest=[t for t in T if t not in U]
                    for q in range(len(rest)+1):
                        for W in itertools.combinations(rest,q):row[v(*U,*W)]-=(-1)**q
                    R.append(row);b.append(0)
    else:
        for T in itertools.combinations(range(N),2):
            for U in((),(T[0],),(T[1],),T):
                row=np.zeros(n0+1);rest=[t for t in T if t not in U]
                for q in range(len(rest)+1):
                    for W in itertools.combinations(rest,q):row[v(*U,*W)]-=(-1)**q
                R.append(row);b.append(0)
        for (i,j,l) in itertools.combinations(range(N),3):
            row=np.zeros(n0+1);  # fi+fj+fl - pairs <=1
            for t in((i,),(j,),(l,)):row[v(*t)]+=1
            for t in((i,j),(i,l),(j,l)):row[v(*t)]-=1
            R.append(row);b.append(1)
            for a,c,d in((i,j,l),(j,i,l),(l,i,j)): # x_ac+x_ad-x_cd<=x_a
                row=np.zeros(n0+1);row[v(a,c)]+=1;row[v(a,d)]+=1;row[v(c,d)]-=1;row[v(a)]-=1;R.append(row);b.append(0)
    for s in range(-(N-1),N):
        row=np.zeros(n0+1)
        for i in range(N):
            if 0<=i+s<N and s!=0:row[v(i)]+=1;row[v(i,i+s)]-=1
        row[-1]=-1;R.append(row);b.append(0)
    # mass: sum_i y_{T+i}=n y_T for |T|<level
    row=np.zeros(n0+1);row[v()]=1;E.append(row);eb.append(1)
    for q in range({2:2,2.5:2,3:3,4:4}[level]):
        for T in itertools.combinations(range(N),q):
            row=np.zeros(n0+1)
            for i in range(N):row[v(*T,i)]+=1
            row[v(*T)]-=n;E.append(row);eb.append(0)
    c=np.zeros(n0+1);c[-1]=1
    r=linprog(c,A_ub=sp.csr_matrix(np.array(R)),b_ub=b,A_eq=sp.csr_matrix(np.array(E)),b_eq=eb,bounds=[(0,None)]*(n0+1),method="highs")
    return r.fun
if __name__=="__main__":
    for n in map(int,sys.argv[1].split(",")):
        t=time.time();o=[lp(n,2),lp(n,2.5),lp(n,3)]
        if n<=4:o.append(lp(n,4))
        m=lp(n,"mix");print(n,"pair %.6f tri %.6f SA3 %.6f"%tuple(o[:3]),"SA4 %.6f"%o[3] if len(o)>3 else "","mix %.6f true %d"%m,"| /n:",[round(z/n,4) for z in o+list(m)],round(time.time()-t,1),flush=True)
