import re
from export import *
import face121b as FB
from math import lcm
def bareiss_solve(A,b):
    n=len(A);M=[A[i][:]+[b[i]] for i in range(n)];prev=1
    for k in range(n):
        p=min((i for i in range(k,n) if M[i][k]!=0),key=lambda i:abs(M[i][k]))
        M[k],M[p]=M[p],M[k];a=M[k][k];Rk=M[k]
        for i in range(k+1,n):
            Ri=M[i];f=Ri[k]
            M[i]=[0]*(k+1)+[(a*Ri[j]-f*Rk[j])//prev for j in range(k+1,n+1)]
        prev=a
    D=M[n-1][n-1];x=[0]*n
    for i in range(n-1,-1,-1):x[i]=(M[i][n]*D-sum(M[i][j]*x[j] for j in range(i+1,n)))//M[i][i]
    return x,D
def main(tolmu):
    l,cnt,ps,bases=FB.setup();f=1/121;cuts,r=pickle.load(open('face121b.pkl','rb'));N=np.where(cnt==0)[0];T=np.where(cnt>0)[0]
    print('loaded t',r['t'],'cuts',len(cuts),flush=True)
    RI=[]
    for B in bases:
        C=[]
        for v in B:
            q=1
            for x in v:q=lcm(q,x.denominator)
            C.append([int(x*q) for x in v])
        RI.append(np.array(C,dtype=object).T)
    RF=[x.astype(float) for x in RI];sc_=[np.linalg.norm(x,axis=0) for x in RF]
    Rs=[np.linalg.qr(x)[0] for x in RF];F=freecols(l,f);free=freeidx(l,f)
    lin=np.array([l.cutcol(b,k,2,f) for b,k in cuts]).T
    keep=[i for i in np.argsort(-r['lam'])[:260]];cuts=[cuts[i] for i in keep];lin=lin[:,keep]
    s=FB.solve2(N,lin,l.M,[x.shape[1] for x in Rs],l.H,free=F,Rs=Rs,tol=tolmu)
    print('central t %.3e mu %.1e pi %.1e lam min %.1e s min %.1e'%(s['t'],s['mu'],s['pi'],s['lam'].min(),s['s'].min()),'eig',['%.0e'%np.linalg.eigvalsh(q)[0] for q in s['Q']],flush=True)
    # exact integer tight equations: value = 8*121*24*avg
    ti={h:i for i,h in enumerate(T)};nT=len(T);cols=[]
    st=np.zeros((L.nstat(),4),np.int32)
    l.stat(3,f);st=np.zeros((L.nstat(),4),np.int32);kk=np.zeros(5000,np.uint64);L.gstat(ip(st),ip(kk));keys=[int(x) for x in kk]
    def cutI(b,k):
        m=l.info[b][3];x=np.array(k,dtype=np.int64);C=np.outer(x,x)+np.outer(2-x,2-x);Ec=np.rint(l.E[b].toarray()*24).astype(np.int64) if b not in EC else EC[b];EC[b]=Ec
        return (121*(Ec@C.ravel())-8*np.rint(l.I[b]*24).astype(np.int64))[T]
    EC={}
    A1=[cutI(b,k) for b,k in cuts]
    tk={tkey(l,b):b for b in l.types};A2=[]
    for w,k in free:
        if w=='mincut':A2.append(cutI(tk[k],chi_rule(l,tk[k])))
        else:
            v=np.zeros(l.H,np.int64);z=k[0]*25+k[1]*5+k[2];q=st[np.array([keys[i]==z for i in st[:,0]])];v[q[:,1]]=8*(121*q[:,3].astype(np.int64)-2*q[:,2]);A2.append(v[T])
    A3=[];ix=[];U=[]
    for b in range(l.nb):
        h,i,j,v=l.M[b];R=RI[b].astype(np.int64);n=R.shape[1];v=np.rint(v*24).astype(np.int64);sel=np.array([x in ti for x in h]);hh=np.array([ti[x] for x in h[sel]]);i=i[sel];j=j[sel];v=v[sel]
        X=np.zeros((nT,n,n),np.int64);np.add.at(X,hh,v[:,None,None]*R[i][:,:,None]*R[j][:,None,:]);X=968*(X+X.transpose(0,2,1))
        W=np.linalg.pinv(RF[b])@(Rs[b]@s['Q'][b]@Rs[b].T)@np.linalg.pinv(RF[b]).T
        for a in range(n):
            for c in range(a+1):A3.append(X[:,a,c]//(2 if a==c else 1));ix.append((b,a,c));U.append(W[a,c])
    A=np.array(A1+A2+A3).T;u=np.concatenate([s['lam'],s['g'],U]);nl,nf=len(A1),len(A2)
    wt=np.concatenate([s['lam'],np.ones(nf),[np.sqrt(max(1e-30,U[z]*0+1))/(sc_[b][a]*sc_[b][c]) for z,(b,a,c) in enumerate(ix)]])
    # scale P-steps by the smallest eigenvalue of each block so the correction stays inside the cone
    em=[np.linalg.eigvalsh(q)[0] for q in s['Q']]
    for z,(b,a,c) in enumerate(ix):wt[nl+nf+z]*=em[b]/max(em)
    AF=A.astype(float)*wt;rowsc=np.abs(AF).max(1);AF=AF/rowsc[:,None]
    print('residual before',abs(A@u).max(),end=' ')
    for _ in range(3):u=u-wt*np.linalg.lstsq(AF,(A@u)/rowsc,rcond=1e-11)[0]
    print('after',abs(A@u).max(),flush=True)
    sv=np.linalg.svd(AF,compute_uv=False);rk=int((sv>1e-10*sv[0]).sum());print('rank',rk,'of',nT,'sv',sv[rk-1],sv[min(rk,nT-1)])
    _,_,pr=qr(AF.T,pivoting=True,mode='economic');rows=sorted(pr[:rk]);_,_,pc=qr(AF[rows],pivoting=True,mode='economic');S=list(pc[:rk])
    den=10**13;ui=[int(round(x*den)) for x in u];
    for z in S:ui[z]=0
    AI=A.astype(object);rhs=[-sum(int(a)*x for a,x in zip(A[h],ui) if a) for h in rows]
    x,D=bareiss_solve([[int(A[h][z]) for z in S] for h in rows],rhs)
    if D<0:D=-D;x=[-y for y in x]
    print('det bits',D.bit_length(),flush=True)
    full=[y*D for y in ui]
    for z,y in zip(S,x):full[z]=y
    from math import gcd
    dd=den*D;g=dd
    for y in full:g=gcd(g,y)
    full=[y//g for y in full];dd//=g
    print('exact residual zero on all tight rows:',all(sum(int(a)*y for a,y in zip(A[h],full) if a)==0 for h in range(nT)),'min lam',float(min(Q(y,dd) for y in full[:nl])),'den bits',dd.bit_length(),flush=True)
    Ps=[[[0]*(a+1) for a in range(x.shape[1])] for x in RI]
    for (b,a,c),y in zip(ix,full[nl+nf:]):Ps[b][a][c]=y
    c=build(l,'1/121',cuts,full[:nl],free,full[nl:nl+nf],RI,Ps,dd)
    json.dump(c,open('cert121.json','w'),separators=(',',':'))
    tb,*x=V.verify(c);print('*** 121 OK',x,tb['dims'],tb['cuts'],flush=True)
if __name__=='__main__':
    with threadpool_limits(8):main(float(sys.argv[1]))
