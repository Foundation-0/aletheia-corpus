from sharp import *
import pickle,os,sys
os.environ['OMP_NUM_THREADS']='12'
def ldl_ok(M):
    a=[[Q(x) for x in r] for r in M];pm=None
    while a:
        if a[0][0]<=0: return None
        pm=min(pm or a[0][0],a[0][0])
        a=[[r[j]-r[0]*a[0][j]/a[0][0] for j in range(1,len(a))] for r in a[1:]]
    return pm
def go(cl,types,bs,N):
    S,RM,drop,con,sid,st,lp,Xs=run(cl,types,'one' in bs,'1e-6',bs)
    H,pats,pid,one,rows,tight,pt,cuts,blocks=S;nc=len(cuts)
    print('H',len(H),st,flush=True)
    pickle.dump((lp,Xs),open('num49.pkl','wb'))
    var=[('l',c) for c in range(nc)]+[(k,i,j) for k,b in enumerate(blocks) for i in range(len(b[2])) for j in range(i+1)]
    val=[lp[c]/392 for c in range(nc)]
    for k,b in enumerate(blocks):
        n=len(b[2]);val+=[Xs[k][i*n+j]/40 for i in range(n) for j in range(i+1)]
    def col(v,h): return cuts[v[1]][2][h] if v[0]=='l' else RM[v[0]][h][v[1]][v[2]]*(1 if v[1]==v[2] else 2)
    z=[round(x*N*392) for x in val]
    T=[h for h in sorted(tight) if h!=drop]
    A=[[col(v,h) for v in var] for h in T]
    res=[-sum(a*x for a,x in zip(r,z)) for r in A];print('res max',max(map(abs,res)))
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
    print('rank',r,len(R),'consistent',all(x[-1]==0 for x in R[r:]))
    d=[Q(0)]*len(var)
    for i,c in enumerate(piv): d[c]=R[i][-1]
    print('max corr',float(max(map(abs,d))),'typical',sorted(map(abs,z))[len(z)//2])
    z=[a+b for a,b in zip(z,d)];l=math.lcm(*[x.denominator for x in z]);z=[int(x*l) for x in z];print('den',l,'maxdigits',len(str(max(map(abs,z)))))
    sl=[-sum(col(v,h)*x for v,x in zip(var,z)) for h in range(len(H))]
    print('slack min',min(sl[h] for h in range(len(H)) if h not in tight)/l,'tight zero',all(sl[h]==0 for h in tight),'lam',min(z[:nc])/l)
    p=nc;ok=True
    for k,b in enumerate(blocks):
        n=len(b[2]);M=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1): M[i][j]=M[j][i]=z[p];p+=1
        pm=ldl_ok(M);print(b[0],n,'min pivot',float(pm/l) if pm else None);ok&=pm is not None
    print('OK',ok)
    pickle.dump(dict(H=H,cuts=[(c[0],c[1]) for c in cuts],blocks=blocks,z=z,sl=sl,tight=sorted(tight),pats=pats,one=dict(one),ok=ok),open('cert49.pkl','wb'))
cl=parse('cuts49.txt');t=list(TL.values());go(cl,t,t+['one'],int(sys.argv[1]))
