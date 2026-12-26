from lift import *
import pickle,flint,sys
def rnd(l,cnt,kap,T,lam,Q,keep,R,D=10**8,ncol=260,seed=0,scale=1,n122=None,al=(1,4)):
    H=l.H;supp=np.nonzero(cnt)[0]
    NM=[np.rint((M.toarray()*l.fact)).astype(np.int64) for M in l.M];NE=[None if E is None else np.rint(E.toarray()*l.fact).astype(np.int64) for E in l.E];NI=[np.rint(i*l.fact).astype(np.int64) for i in l.I]
    # merge complement cuts
    mer={}
    for (b,k,q),x in zip(T,lam):
        assert q==2
        kk=max(tuple(int(v) for v in k),tuple(2-int(v) for v in k));mer[(b,kk)]=mer.get((b,kk),0)+x
    T2=list(mer);nrm=1.0
    def rc(b,k):
        x=np.array(k);C=(np.outer(x,x)+np.outer(2-x,2-x)).ravel();return kap*(NE[b]@C)-8*NI[b]
    RC=np.array([rc(*c) for c in T2]);LI=[int(round(D*mer[c])) for c in T2]
    PI=[];cols=[];lab=[]
    for j,b in enumerate(keep):
        q=(Q[j]+Q[j].T)/2*8*kap*D;r=len(q);P=np.rint(q).astype(object);P=np.array([[int(P[min(i,k),max(i,k)]) for k in range(r)] for i in range(r)],dtype=object);PI.append(P)
        F=NM[b].reshape(H,l.info[b][3],-1);G=np.einsum('ai,hab,bj->hij',R[b],F,R[b],optimize=True);G=G+G.transpose(0,2,1)
        PI[-1]=P;cols.append(G)
    tot=np.array([0]*H,dtype=object)
    for x,r in zip(LI,RC):tot=tot+x*r.astype(object)
    for P,G in zip(PI,cols):
        r=len(P);iu=np.triu_indices(r)
        Gu=G[:,iu[0],iu[1]].copy();Gu[:,iu[0]==iu[1]]//=2
        tot=tot+(Gu.astype(object)@P[iu])
    print('resid supp',max(abs(int(x)) for x in tot[supp]),'max off',max(int(x) for x in tot[cnt==0]))
    # integer correction
    rng=np.random.default_rng(seed);allc=[];
    for j,G in enumerate(cols):
        r=G.shape[1]
        for a in range(r):
            for c in range(a,r):
                v=G[supp,a,c]//(2 if a==c else 1)
                if v.any():allc.append((int(abs(v).sum()),j,a,c))
    lam_idx=sorted(range(len(LI)),key=lambda i:-LI[i])[:20]
    pick=[allc[i] for i in rng.permutation(len(allc))[:ncol]]
    A=[[int(x) for x in RC[i][supp]] for i in lam_idx]+[[int(x)//(2 if a==c else 1) for x in cols[j][supp,a,c]] for _,j,a,c in pick]
    n=len(A);K=10**6;t0=time.time()
    B=flint.fmpz_mat([[int(i==j) for j in range(n)]+[K*x for x in A[i]] for i in range(n)]).lll();B=[[int(B[i,j]) for j in range(n+len(supp))] for i in range(n)]
    good=[r for r in B if any(r[n:])];print('lll %.1fs'%(time.time()-t0),'rank',len(good),'of',len(supp),'maxcoef',max(abs(x) for r in good for x in r[:n]))
    Lm=flint.fmpq_mat(len(supp),len(good),[flint.fmpq(good[j][n+i],K) for i in range(len(supp)) for j in range(len(good))])
    aug=flint.fmpq_mat(len(supp),len(good)+1,[Lm[i,j] if j<len(good) else flint.fmpq(-int(tot[supp[i]])) for i in range(len(supp)) for j in range(len(good)+1)]);E,rk=aug.rref()
    if rk!=len(good):print('INCONSISTENT',rk,len(good));return None
    sol=[E[i,len(good)] for i in range(rk)];den=1
    for s in sol:den=den*int(s.q)//np.gcd(den,int(s.q)) if den<2**40 else den*int(s.q)
    den=int(den);print('den',den,'max sol',float(max(abs(s) for s in sol)))
    x=[sum(int(s.p)*(den//int(s.q))*g[i] for s,g in zip(sol,good)) for i in range(n)]
    LI=[v*den for v in LI];PI=[P*den for P in PI]
    for i,k in enumerate(lam_idx):LI[k]+=x[i]
    for (_,j,a,c),v in zip(pick,x[20:]):
        PI[j][a,c]+=v
        if a!=c:PI[j][c,a]+=v
    print('corr',max(map(abs,x))/den,'min lam',min(LI)/den)
    # exact recheck
    tot=np.array([0]*H,dtype=object)
    for v,r in zip(LI,RC):tot=tot+v*r.astype(object)
    ok=min(LI)>0
    for j,b in enumerate(keep):
        P=R[b].astype(object)@PI[j]@R[b].T.astype(object);tot=tot+NM[b].astype(object)@P.ravel()
        A=flint.fmpz_mat([[int(v) for v in r] for r in PI[j]]);ok&=all(flint.fmpz_mat([[A[a,c] for c in range(k)] for a in range(k)]).det()>0 for k in range(1,A.nrows()+1))
    print('supp zero',all(int(v)==0 for v in tot[supp]),'max off',max(int(v) for v in tot[cnt==0]),'psd+lam',ok)
    if n122 is not None:
        from math import floor;import itertools as I;orb=lambda b:len({tuple(int(l.typ(b)[p[i]][p[j]]) for i,j in ((0,1),(0,2),(1,2))) for p in I.permutations(range(3))});l0=min(sum(v for v,c in zip(LI,T2) if c[0]==b)//orb(b) for b in l.types);tot=al[1]*tot-1568*al[0]*l0*n122.astype(object);print('l0',l0,'trade max off',max(int(v) for v in tot[cnt==0]));ok=ok and max(int(v) for v in tot[cnt==0])<=0
        if not ok:return None
    if any(int(v) for v in tot[supp]) or max(int(v) for v in tot[cnt==0])>0 or not ok:return None
    return dict(kap=kap,cuts=[(v,b,k) for v,(b,k) in zip(LI,T2)],P=[P.tolist() for P in PI],keep=keep,R=[R[b].tolist() for b in keep])
if __name__=='__main__':
    T,lam,Q,keep,R,cnt,supp,res=pickle.load(open('face.pkl','rb'));l=Lift(5,4,F4)
    c=rnd(l,cnt,81,T,lam,Q,keep,R)
    if c:
        c['types']=[l.typ(b).tolist() for b in range(l.nb)];c['flags']=[[int(f) for f in F] for F in l.flags];c['info']=l.info;pickle.dump(c,open('cert81.pkl','wb'));print('SAVED')
