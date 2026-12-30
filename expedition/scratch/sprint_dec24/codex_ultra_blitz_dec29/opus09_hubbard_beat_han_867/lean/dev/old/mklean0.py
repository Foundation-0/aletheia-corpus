"""integer certificate -> Lean data module (not trusted: the kernel checks everything).  mklean.py cert.json.gz out.lean [max orbits for a benchmark]"""
import json,gzip,sys,time
from collections import Counter
G4=[(1,0,0,1),(0,-1,1,0),(-1,0,0,-1),(0,1,-1,0),(-1,0,0,1),(1,0,0,-1),(0,1,1,0),(0,-1,-1,0)]
f=lambda g,a:(g[0]*a[0]+g[1]*a[1],g[2]*a[0]+g[3]*a[1])
M=lambda g,h:(g[0]*h[0]+g[1]*h[2],g[0]*h[1]+g[1]*h[3],g[2]*h[0]+g[3]*h[2],g[2]*h[1]+g[3]*h[3])
MT=[[G4.index(M(g,h)) for h in G4] for g in G4]
cd=lambda a:(a[0]+8)+64*(a[1]+8)
def mul(a,b):
    if not a: return [b]
    (i,j),r=a[0],a[1:];o=[[(i,j)]+d for d in mul(r,b)]
    for q,(k,l) in enumerate(b):
        if k==j: o+=[[(i,l)]+d for d in mul(r,b[:q]+b[q+1:])]
    return o
# mirror of the Lean control flow: the diagrams in evaluation order
def mrg(acc,D): return sorted(acc+D)
def contr(j,D): return [(D[:q]+D[q+1:],D[q][1]) for q in range(len(D)) if D[q][0]==j]
def mulF(D,D2,acc):
    if not D: return [mrg(acc,D2)]
    p,t=D[0],D[1:];o=mulF(t,D2,[p]+acc)
    for r,l in contr(p[1],D2): o+=mulF(t,r,[(p[0],l)]+acc)
    return o
rv=lambda D:[(b,a) for a,b in D]
def prodF(sec,x,y):
    if not sec: return [(1,d) for d in mulF(rv(x[0]),y[0],[(x[1],y[1])])]
    o=[(2,d) for d in mulF(x[0],rv(y[0]),[])] if x[1]==y[1] else []
    return o+[(-1,d) for z in mulF(x[0],[(y[1],x[1])],[]) for d in mulF(z,rv(y[0]),[])]
xy=lambda n:(n%64,n//64)
def norm(d):
    if not d: return (),0
    s=[xy(n) for p in d for n in p];t=min(a for a,_ in s)+64*min(b for _,b in s);return tuple((i-t,j-t) for i,j in d),t
CAN={}
def canon(nd):
    r=CAN.get(nd)
    if r is None:
        im=[]
        for g in G4:
            for h in (0,1):
                q=[(f(g,xy(i)),f(g,xy(j))) for i,j in nd];q=[(b,a) for a,b in q] if h else q
                mx=min([a[0] for p in q for a in p],default=0);my=min([a[1] for p in q for a in p],default=0)
                im.append(tuple(sorted((a[0]-mx+64*(a[1]-my),b[0]-mx+64*(b[1]-my)) for a,b in q)))
        r=min(im)
        for z in im: CAN[z]=r
    return r
def main(path,out,lim=None):
    t0=time.time();c=json.loads(gzip.open(path).read());orb=[([(tuple(z[:2]),tuple(z[2:])) for z in D],tuple(r)) for D,r in c['orbits']]
    if lim: orb=orb[:lim]
    img=[[(sorted((cd(f(g,a)),cd(f(g,b))) for a,b in D),cd(f(g,r))) for g in G4] for D,r in orb];n=len(orb)
    cnt=Counter();use=[[],[]];alias=Counter()
    for sec in (0,1):
        for x in range(n):
            row=[]
            for y in range(x,n):
                ks=[]
                for k in range(8):
                    best=None
                    for sw in (0,1):
                        for g in range(8):
                            a,b=img[x][g],img[y][MT[g][k]];
                            if sw: a,b=b,a
                            ds=[(w,norm(d)) for w,d in prodF(sec,a,b)];bad=sum(canon(q)!=q for _,(q,_) in ds)
                            if best is None or bad<best[0]: best=(bad,g,sw,ds)
                            if not bad: break
                        if not best[0]: break
                    ks.append(best)
                    for _,(q,_) in best[3]:
                        cnt[q]+=1
                        if canon(q)!=q: alias[q]+=1
                row.append(ks)
            use[sec].append(row)
    print('orbits',n,'distinct classes',len(cnt),'terms',sum(cnt.values()),'alias classes',len(alias),'alias terms',sum(alias.values()),'t %.1f'%(time.time()-t0),flush=True)
    pr0=lambda T:tuple((T(i),T(j)) for i,j in ())
    # Ward rows: choose the orientation that needs the fewest new aliases
    wr=[]
    if not lim:
        for cl,tr,w in c['ward']:
            d=[((cl[4*i],cl[4*i+1]),(cl[4*i+2],cl[4*i+3])) for i in range(len(cl)//4)];best=None
            for g in range(8):
                for h in (0,1):
                    q=[(f(G4[g],a),f(G4[g],b)) for a,b in d];q=[(b,a) for a,b in q] if h else q
                    mx=min(a[0] for p in q for a in p);my=min(a[1] for p in q for a in p);q=[(a[0]-mx+64*(a[1]-my),b[0]-mx+64*(b[1]-my)) for a,b in q]
                    I=[q[t][0] for t in tr];X=[q[t][1] for t in tr];D=[q[t] for t in range(len(q)) if t not in tr]
                    ds=[norm(sorted([(I[0],X[p[0]]),(I[1],X[p[1]]),(I[2],X[p[2]])]+D)) for p in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0))]
                    bad=sum(canon(e)!=e and e not in alias for e,_ in ds)
                    if best is None or bad<best[0]: best=(bad,I,X,sorted(D),ds)
            for e,_ in best[4]:
                cnt[e]+=1
                if canon(e)!=e: alias[e]+=1
            wr.append((8*int(w),)+best[1:])
        for e in list(alias): cnt[canon(e)]+=1;cnt[e]+=1
        print('after Ward rows: classes',len(cnt),'alias',len(alias),'rows',len(wr),flush=True)
    sp=[(),((0,0),),canon(((0,1),)),((0,0),(0,0))];ids={q:i for i,q in enumerate(sp)}
    for q,_ in cnt.most_common(): ids.setdefault(q,len(ids))
    nc=len(ids)
    if nc>=16384: raise SystemExit('too many classes')
    tab=0;F=[]
    for q in ids: F.append(len(q)|sum((i|j<<12)<<(8+24*k) for k,(i,j) in enumerate(q)))
    tab=int.from_bytes(b''.join(z.to_bytes(16,'little') for z in F),'little')
    S=1<<(2*c['bits']);lam=32*S
    # moments of the total, exact
    names=['A1','A2','B1','B2','E'];PH=dict(A1=[1]*8,A2=[1,1,1,1,-1,-1,-1,-1],B1=[1,-1,1,-1,1,1,-1,-1],B2=[1,-1,1,-1,-1,-1,1,1],E=[g[0] for g in G4])
    blk=[[],[]];rows=[[[] for _ in names] for _ in orb]
    G=[[],[]]
    for sec in (0,1):
        for bi,b in enumerate(c['sectors'][sec]):
            if b['irrep']!=names[bi]: raise SystemExit('order')
            k=len(b['L']);L=[[int(z,16) for z in r] for r in b['L']];keep=[i for i in range(k) if b['cols'][i][0]<n]
            if lim: L=[L[i] for i in keep]
            colsB=[b['cols'][i] for i in keep];k=len(keep);w=b['L'] and max(len(r) for r in L)
            blk[sec].append((k,PH[names[bi]],2 if names[bi]=='E' else 1,[sum(((L[i][j] if j<len(L[i]) else 0)+(1<<46))<<(112*i) for i in range(k)) for j in range(w)]))
            G[sec].append([[sum(p*q for p,q in zip(L[i],L[j])) for j in range(k)] for i in range(k)])
            if sec==0:
                for i,(a,g) in enumerate(colsB): rows[a][bi].append((i,g))
            elif colsB!=[c['sectors'][0][bi]['cols'][i] for i in keep]: raise SystemExit('sector columns differ')
    inv=[MT[g].index(0) for g in range(8)]
    psi=lambda ph,g,g2,k:sum(ph[a]*ph[MT[MT[MT[a][g]][k]][inv[g2]]] for a in range(8))
    Z=[0]*nc;tot=0;hint=[[],[]]
    for sec in (0,1):
        for x in range(n):
            hx=[]
            for y in range(x,n):
                Wv=[sum((1 if x==y else 2)*blk[sec][b][2]*G[sec][b][p][q]*psi(blk[sec][b][1],gp,gq,k) for b in range(5) for p,gp in rows[x][b] for q,gq in rows[y][b]) for k in range(8)]
                H=0;sh=0
                for k,(bad,g,sw,ds) in enumerate(use[sec][x][y-x]):
                    H|=(g+8*sw)<<sh;sh+=4
                    for w,(q,t) in ds:
                        i=ids[q];H|=(i|t<<14)<<sh;sh+=24;Z[i]+=w*Wv[k];tot+=abs(w*Wv[k])
                hx.append(H)
            hint[sec].append(hx)
    ward=[]
    for m,I,X,D,ds in wr:
        H=0
        for k,(e,t) in enumerate(ds): i=ids[e];H|=(i|t<<14)<<(24*k);Z[i]+=m;tot+=abs(m)
        ward.append((m,I,X,D,H))
    sym=[]
    for e in alias:
        m=-Z[ids[e]];cn=canon(e);found=None
        for g in range(8):
            for h in (0,1):
                q=[(f(G4[g],(xy(i)[0]-8,xy(i)[1]-8)),f(G4[g],(xy(j)[0]-8,xy(j)[1]-8))) for i,j in e];q=[(b,a) for a,b in q] if h else q
                mx=min(a[0] for p in q for a in p);my=min(a[1] for p in q for a in p)
                if tuple(sorted((a[0]-mx+64*(a[1]-my),b[0]-mx+64*(b[1]-my)) for a,b in q))==cn: found=(g,h,q)
        g,h,q=found
        # translate e so that its image has nonnegative codes: work in coordinates centred at 0 with offset 8
        for dx in range(0,17):
            for dy in range(0,17):
                src=[((xy(i)[0]-8+dx-8,xy(i)[1]-8+dy-8),(xy(j)[0]-8+dx-8,xy(j)[1]-8+dy-8)) for i,j in e]
                im=[(f(G4[g],a),f(G4[g],b)) for a,b in src];im=[(b,a) for a,b in im] if h else im
                if all(-8<=z for p in src+im for a in p for z in a): break
            else: continue
            break
        else: raise SystemExit('no frame')
        Dc=[(cd(a),cd(b)) for a,b in src];Di=[(cd(a),cd(b)) for a,b in im];n1,t1=norm(sorted(Dc));n2,t2=norm(sorted(Di))
        if n1!=e or n2!=cn: raise SystemExit('sym')
        sym.append((m,g,h,Dc,Di,ids[e]|t1<<14|(ids[cn]|t2<<14)<<24));Z[ids[e]]+=m;Z[ids[cn]]-=m;tot+=2*abs(m)
    a=abs(Z[2]+lam)+abs(Z[3]-lam)+sum(abs(z) for z in Z[4:]);from_=8*Z[0]+7*Z[1]+1024*a
    from fractions import Fraction as Fr
    print('classes',nc,'sym rows',len(sym),'bound',-float(Fr(from_,2*lam)),'residual charge',float(Fr(1024*a,2*lam)),'total weight bits',tot.bit_length(),'t %.1f'%(time.time()-t0),flush=True)
    H=lambda z:('-' if z<0 else '')+hex(abs(z));I_=lambda z:'(%s)'%H(z)
    PLs=lambda D:'['+', '.join('(%d, %d)'%p for p in D)+']'
    o=['import Hubbard.Check\n\n/-! Generated by `search/mklean.py`; nothing in this file is trusted, the kernel checks it. -/\n\nset_option maxRecDepth 1000000\nnamespace Hubbard.Data\nnoncomputable section\n']
    o.append('def tab : Nat := %s\n'%hex(tab))
    for i in range(n): o.append('def o%d : Orb := ⟨[%s], [%s]⟩'%(i,', '.join('(%s, %d)'%(PLs(D),r) for D,r in img[i]),', '.join(PLs(q) for q in rows[i])))
    o.append('def orbs : List Orb := [%s]\n'%', '.join('o%d'%i for i in range(n)))
    for sec in (0,1):
        for bi,(k,ph,wt,cols) in enumerate(blk[sec]): o.append('def b%d_%d : Blk := ⟨%d, [%s], %d, [%s]⟩'%(sec,bi,k,', '.join(map(str,ph)),wt,',\n '.join(hex(z) for z in cols)))
        o.append('def blk%d : List Blk := [%s]\n'%(sec,', '.join('b%d_%d'%(sec,b) for b in range(5))))
        for x in range(n): o.append('def h%d_%d : List Nat := [%s]'%(sec,x,', '.join(hex(z) for z in hint[sec][x])))
        o.append('def hint%d : List (List Nat) := [%s]\n'%(sec,', '.join('h%d_%d'%(sec,x) for x in range(n))))
    ch=lambda name,ty,items:(o.extend('def %s%d : List %s := [%s]'%(name,i//50,ty,',\n '.join(items[i:i+50])) for i in range(0,len(items),50)),o.append('def %s : List %s := %s\n'%(name,ty,' ++ '.join('%s%d'%(name,i//50) for i in range(0,len(items),50)) or '[]')))
    ch('ward','Ward',['⟨%s, %d, %d, %d, %d, %d, %d, %s, %s⟩'%(I_(m),*I,*X,PLs(D),hex(h)) for m,I,X,D,h in ward])
    ch('sym','Sym',['⟨%s, %d, %s, %s, %s, %s⟩'%(I_(m),g,'true' if h else 'false',PLs(D),PLs(E),hex(z)) for m,g,h,D,E,z in sym])
    o.append('def cert : Cert := ⟨%d, tab, orbs, blk0, blk1, hint0, hint1, ward, sym, %s⟩\n'%(nc,hex(lam)))
    o.append('end\nend Hubbard.Data\n');txt='\n'.join(o);open(out,'w').write(txt);print('wrote',out,len(txt),'bytes t %.1f'%(time.time()-t0));return Fr(from_,2*lam)
if __name__=='__main__': main(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else None)
