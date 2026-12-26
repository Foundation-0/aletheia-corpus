import sys,subprocess,re,math
from build import *
TL={0:(0,0,0),4:(0,1,0),8:(0,2,0),10:(0,2,2),25:(1,2,1),42:(2,2,2)}
def c7col(d):
    d%=7;d=min(d,7-d);return {0:2,1:1,2:2,3:0}[d]
def solve_lin(rows,rhs):  # returns pivots etc
    pass
def nullspace(vecs,n):
    """rational basis of the orthogonal complement of vecs in Q^n"""
    A=[[Q(x) for x in v] for v in vecs];piv=[];r=0
    for c in range(n):
        k=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r];pv=A[r][c];A[r]=[x/pv for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0: f=A[i][c];A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        piv.append(c);r+=1
        if r==len(A):break
    out=[]
    for f in range(n):
        if f in piv: continue
        v=[Q(0)]*n;v[f]=Q(1)
        for i,p in enumerate(piv): v[p]=-A[i][f]
        l=math.lcm(*[x.denominator for x in v]);out.append([int(x*l) for x in v])
    return out
def setup(cutlist,types,oneblock=True):
    H,pats,pid,one,rows=data(True,types)
    idx={g:i for i,g in enumerate(H)}
    tight=set();pt=defaultdict(int)
    for v in product(range(7),repeat=4):
        w=(0,)+v;g=canon(tuple(c7col(w[i]-w[j]) for j in range(5) for i in range(j)),5);tight.add(idx[g]);pt[idx[g]]+=1
    # cut rows
    def cutrow(t,s):
        r=[]
        for d in rows:
            W=d['W'][t];x=0
            for (i,j),w in W.items():
                a,b=s[i],s[j];x+=w*(a*b+(2-a)*(2-b))   # 4*mono prob, states 0,1,2 
            r.append(49*x-8*d['ind'][t])      # 8*(49*cost - ind)
        return r
    cuts=[]
    for t,s in cutlist:
        r=cutrow(t,s);v=sum(pt[i]*r[i] for i in tight)
        if v!=0: print('not tight',t,s,v);continue
        cuts.append((t,s,r))
    # blocks
    blocks=[]
    for t in types:
        n=len(pats[t]);ker=[]
        for r0 in product(range(7),repeat=3):
            if tuple(c7col(r0[i]-r0[j]) for i,j in ((0,1),(0,2),(1,2)))!=t: continue
            v=[0]*n
            for x in range(7): v[pid[t][tuple(c7col(x-y) for y in r0)]]+=1
            ker.append(v)
        B=nullspace(ker,n) if ker else [[int(i==j) for j in range(n)] for i in range(n)]
        blocks.append((t,n,B))
    if oneblock:
        v=[0]*len(one)
        for x in range(7):
            for y in range(7): v[one[(min(c7col(x),c7col(y)),max(c7col(x),c7col(y)),c7col(x-y))]]+=1
        blocks.append(('one',len(one),nullspace([v],len(one))))
    return H,pats,pid,one,rows,tight,pt,cuts,blocks
def redmat(M,B):
    """B M B^T symmetric part, exact ints (times 2)"""
    k=len(B);n=len(B[0]);S=defaultdict(int)
    for (i,j),w in M.items(): S[i,j]+=w;S[j,i]+=w
    R=[[0]*k for _ in range(k)]
    # sparse
    col=[[(a,B[a][i]) for a in range(k) if B[a][i]] for i in range(n)]
    for (i,j),w in S.items():
        for a,x in col[i]:
            for b,y in col[j]: R[a][b]+=w*x*y
    return R
def run(cutlist,types,oneblock=True,mustop='1e-6',blocksel=None,verbose=True,scale=True):
    H,pats,pid,one,rows,tight,pt,cuts,blocks=S=setup(cutlist,types,oneblock)
    if blocksel is not None: blocks=[b for b in blocks if b[0] in blocksel];S=S[:-1]+(blocks,)
    if verbose: print('tight',len(tight),'cuts',len(cuts),'blocks',[(b[1],len(b[2])) for b in blocks])
    drop=max(tight,key=lambda i:pt[i])
    RM=[[redmat(d['M1'] if b[0]=='one' else d['M'][b[0]],b[2]) for d in rows] for b in blocks]
    nz=[i for i in range(len(H)) if i not in tight]
    con=[i for i in range(len(H)) if i!=drop];m=len(con)+1
    nl=len(cuts)+len(nz);ent=[]
    sid={h:len(cuts)+k for k,h in enumerate(nz)}
    for r,h in enumerate(con):
        for c,(t,s,row) in enumerate(cuts):
            if row[h]: ent.append((r,-1,c,0,row[h]/8/49))
        if h in sid: ent.append((r,-1,sid[h],0,1.0))
        for k,b in enumerate(blocks):
            R=RM[k][h]
            for i in range(len(R)):
                for j in range(i+1):
                    if R[i][j]: ent.append((r,k,i,j,R[i][j]*(1 if i==j else 2)/2/20))
    for c in range(len(cuts)): ent.append((m-1,-1,c,0,1.0))
    txt=f"{m} {nl} {len(blocks)}\n{' '.join(str(len(b[2])) for b in blocks)}\n"+' '.join(['0']*(m-1)+['1'])+"\n"+' '.join(['0']*nl)+f"\n{len(ent)}\n"+'\n'.join(' '.join(map(repr,e)) for e in ent)
    o=subprocess.run(['./sdp',mustop,'60'],input=txt,capture_output=True,text=True)
    if verbose: print(o.stderr.strip()[-300:],o.stdout.split('\n')[0])
    L=o.stdout.split('\n');lp=[float(x) for x in L[1].split()];Xs=[[float(x) for x in l.split()] for l in L[2:2+len(blocks)]]
    st=[float(x) for x in L[0].split()]
    return S,RM,drop,con,sid,st,lp,Xs
def parse(fn):
    out=[]
    for l in open(fn):
        m=re.match(r'\s+([\d.]+) cut (\d+) 1 (\w+)',l)
        if m and 'd' not in m[3]: out.append((TL[int(m[2])],tuple('abc'.index(x) for x in m[3])))
    return out
if __name__=='__main__':
    cl=parse('cuts49.txt')
    S,RM,drop,con,sid,st,lp,Xs=run(cl,list(TL.values()))
    nc=len(S[7]);print(['%.4f'%x for x in lp[:nc]]);print('min slack',min(lp[nc:]))
    print(sorted(lp[nc:])[:10])
