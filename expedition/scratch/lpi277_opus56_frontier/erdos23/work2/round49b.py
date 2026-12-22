import sharp,sys,pickle
from sharp import *
from eig import K
from jac import eigh
os=__import__('os');os.environ['OMP_NUM_THREADS']='12'
NULL={(0,2,0):[0]*13+[1,0,-1,0,0],(1,2,1):[1,2,0,0,0,0,0,1,-1],'one':[0,1,0,0,-4,0,0,2,0,-1,0,0,0]}
base=sharp.setup
def setup2(*a):
    S=base(*a);bl=[]
    for t,n,B in S[8]:
        u=NULL.get(t)
        if u:
            k=len(B) # solve B^T v = u
            R=[[Q(B[a][i]) for a in range(k)]+[Q(u[i])] for i in range(n)];r=0
            for c in range(k):
                p=next(i for i in range(r,n) if R[i][c]!=0);R[r],R[p]=R[p],R[r];pv=R[r][c];R[r]=[x/pv for x in R[r]]
                for i in range(n):
                    if i!=r and R[i][c]!=0: f=R[i][c];R[i]=[x-f*y for x,y in zip(R[i],R[r])]
                r+=1
            if any(x[-1]!=0 for x in R[k:]): raise RuntimeError('bad null')
            v=[R[i][-1] for i in range(k)]
            Nn=nullspace([v],k);B=[[sum(a*B[q][i] for q,a in enumerate(w)) for i in range(n)] for w in Nn]
        bl.append((t,n,B))
    return S[:8]+(bl,)
sharp.setup=setup2
def main(cl,bs,N,fn):
    t=list(TL.values())
    S,RM,drop,con,sid,st,lp,Xs=run(cl,t,True,'1e-7',bs)
    H,pats,pid,one,rows,tight,pt,cuts,blocks=S;nc=len(cuts);print(st,'minslack',min(lp[nc:]))
    for b,X in zip(blocks,Xs):
        n=len(b[2]);print(b[0],n,['%.1e'%x for x in eigh([X[i*n:i*n+n] for i in range(n)])[0][:4]])
    var=[('l',c) for c in range(nc)]+[(k,i,j) for k,b in enumerate(blocks) for i in range(len(b[2])) for j in range(i+1)]
    val=[lp[c]/392 for c in range(nc)]
    for k,b in enumerate(blocks):
        n=len(b[2]);val+=[Xs[k][i*n+j]/40 for i in range(n) for j in range(i+1)]
    def col(v,h): return cuts[v[1]][2][h] if v[0]=='l' else RM[v[0]][h][v[1]][v[2]]*(1 if v[1]==v[2] else 2)
    z=[round(x*N) for x in val]
    T=[h for h in sorted(tight) if h!=drop];A=[[col(v,h) for v in var] for h in T]
    res=[-sum(a*x for a,x in zip(r,z)) for r in A]
    R=[[Q(x) for x in r]+[Q(b)] for r,b in zip(A,res)];piv=[];r=0
    for c in range(len(var)):
        cand=[i for i in range(r,len(R)) if R[i][c]!=0]
        if not cand: continue
        k=min(cand,key=lambda i:abs(R[i][c].numerator)+R[i][c].denominator)
        R[r],R[k]=R[k],R[r];pv=R[r][c];R[r]=[x/pv for x in R[r]]
        for i in range(len(R)):
            if i!=r and R[i][c]!=0: f=R[i][c];R[i]=[x-f*y for x,y in zip(R[i],R[r])]
        piv.append(c);r+=1
        if r==len(R):break
    print('res',max(map(abs,res)),'rank',r,len(R),'consistent',all(x[-1]==0 for x in R[r:]))
    d=[Q(0)]*len(var)
    for i,c in enumerate(piv): d[c]=R[i][-1]
    z=[a+b for a,b in zip(z,d)];l=math.lcm(*[x.denominator for x in z]);z=[int(x*l) for x in z]
    sl=[-sum(col(v,h)*x for v,x in zip(var,z)) for h in range(len(H))]
    ok=all(x>=0 for x in sl) and all(sl[h]==0 for h in tight) and min(z[:nc])>0
    print('corr',float(max(map(abs,d))),'den',l,'digits',len(str(max(map(abs,z)))),'lp ok',ok);p=nc;out=[]
    for k,b in enumerate(blocks):
        n=len(b[2]);M=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1): M[i][j]=M[j][i]=z[p];p+=1
        a=[[Q(x) for x in r] for r in M];good=True
        while a:
            if a[0][0]<=0: good=False;break
            a=[[r[j]-r[0]*a[0][j]/a[0][0] for j in range(1,len(a))] for r in a[1:]]
        print(b[0],n,good);ok&=good;out.append((b[0],b[2],M))
    print('ALL OK',ok)
    if ok: pickle.dump(dict(cuts=[(c[0],c[1],x) for c,x in zip(cuts,z)],blocks=out,nH=len(H),sl=sl),open(fn,'wb'))
if __name__=='__main__':
    t=list(TL.values());nb=[b for b in t if b!=(2,2,2)]+['one']
    if sys.argv[1]=='small': main(K[:int(sys.argv[3])],nb,int(sys.argv[2]),'c_small.pkl')
    else: main(parse('cuts49.txt'),t+['one'],int(sys.argv[2]),'c_full.pkl')
