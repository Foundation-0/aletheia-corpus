import math, numpy as np, subprocess, io
S3=math.sqrt(3.0)
def tri_points(l,W,H,rot=False,pad=2):
    pts={}
    n=int(max(W,H)/l*2)+6
    for j in range(-n,n+1):
        for i in range(-2*n,2*n+1):
            x=(i+0.5*j)*l; y=j*l*S3/2
            if rot: x,y=y,x
            if -1e-6<=x<=W+1e-6 and -1e-6<=y<=H+1e-6: pts[(i,j)]=(x,y)
    return pts
def finish(P,E,W,H,meta):
    """P list of xy, E list (a,b,t). prune dangling struts (free ends off the grips)"""
    P=np.array(P); E=list(E)
    while True:
        deg=np.zeros(len(P),int)
        for a,b,t in E: deg[a]+=1; deg[b]+=1
        bad={i for i in range(len(P)) if deg[i]==1 and 1e-6<P[i,1]<H-1e-6}
        if not bad: break
        E=[e for e in E if e[0] not in bad and e[1] not in bad]
    keep=np.where(deg>0)[0]; mp={k:i for i,k in enumerate(keep)}
    P=P[keep]; E=[(mp[a],mp[b],t) for a,b,t in E]
    order=np.lexsort((P[:,0],np.round(P[:,1],6))); inv=np.argsort(order)
    P=P[order]; E=sorted((min(inv[a],inv[b]),max(inv[a],inv[b]),t) for a,b,t in E)
    return dict(nodes=P,struts=E,W=W,H=H,**meta)
def triangular(l,W,H,t,rot=False,color=None):
    pts=tri_points(l,W,H,rot); idx={k:n for n,k in enumerate(pts)}; P=list(pts.values()); E=[]
    for (i,j) in pts:
        for d in ((1,0),(0,1),(-1,1)):
            q=(i+d[0],j+d[1])
            if q in idx:
                tt=t if color is None else color((i,j),q)
                if tt: E.append((idx[(i,j)],idx[q],tt))
    return finish(P,E,W,H,{})
def spoked(l,W,H,ts,th,rot=False,shift=0):
    c=lambda k:(k[0]-k[1]+shift)%3
    return triangular(l,W,H,None,rot,lambda a,b: ts if (c(a)==0 or c(b)==0) else th)
def hexagonal(l,W,H,t,rot=False,shift=0): return spoked(l,W,H,0,t,rot,shift)
def kagome(l,W,H,t,rot=False):
    pts=tri_points(l,W,H,rot); 
    sel={k:v for k,v in pts.items() if not (k[0]%2==1 and k[1]%2==1)}
    idx={k:n for n,k in enumerate(sel)}; P=list(sel.values()); E=[]
    for (i,j) in sel:
        for d in ((1,0),(0,1),(-1,1)):
            q=(i+d[0],j+d[1])
            if q in idx: E.append((idx[(i,j)],idx[q],t))
    return finish(P,E,W,H,{})
def reentrant(l,W,H,t,hr=2.0,th=30.0,rot=False):
    """vertical struts hr*l, inclined struts l at -th (re-entrant)."""
    c,s=math.cos(math.radians(th)),math.sin(math.radians(th)); a=2*l*c; b=2*l*(hr-s)
    if rot: W0,H0=H,W
    else: W0,H0=W,H
    P=[];E=[];idx={}
    def node(x,y):
        k=(round(x/l*1e5),round(y/l*1e5))
        if k not in idx: idx[k]=len(P); P.append((x,y))
        return idx[k]
    ins=lambda x,y:-1e-6<=x<=W0+1e-6 and -1e-6<=y<=H0+1e-6
    y0=0.0 if rot else -hr*l/2   # grips cut vertical struts at mid-length
    for j in range(-1,int(H0/b)+2):
        for i in range(-1,int(W0/a)+2):
            x=i*a;y=j*b+y0
            # nodes: A(0,0) B(0,h) ; C(a/2,h-s l) D(a/2, 2h-s l ... )
            A=(x,y);B=(x,y+hr*l);C=(x+a/2,y+hr*l-s*l);D=(x+a/2,y+2*hr*l-s*l); 
            C2=(x-a/2,C[1]);A2=(x,y+b);
            D1=(x+a/2,D[1]);Aup=(x,y+b);Aup2=(x+a,y+b)
            for p,q in ((A,B),(C,D),(B,C),(B,C2),(D,Aup),(D,Aup2)):
                if not rot and abs(p[0]-q[0])<1e-9: # clip verticals at the grips
                    lo,hi=min(p[1],q[1]),max(p[1],q[1]); lo2,hi2=max(lo,0.0),min(hi,H0)
                    if hi2-lo2<1e-6: continue
                    p,q=(p[0],lo2),(q[0],hi2)
                if ins(*p) and ins(*q):
                    n1,n2=node(*p),node(*q); E.append((min(n1,n2),max(n1,n2),t))
    E=sorted(set(E)); 
    if rot: P=[(y,x) for x,y in P]
    return finish(P,E,W,H,{})
def density(g):
    P=g['nodes']; return sum(t*np.hypot(*(P[a]-P[b])) for a,b,t in g['struts'])/(g['W']*g['H'])
def crack(g,x0,x1,yc):
    P=g['nodes'];E=[];cut=0
    for a,b,t in g['struts']:
        ya,yb=P[a][1]-yc,P[b][1]-yc
        if ya*yb<0:
            x=P[a][0]+(P[b][0]-P[a][0])*ya/(ya-yb)
            if x0<=x<=x1: cut+=1; continue
        E.append((a,b,t))
    return dict(g,struts=E,ncut=cut)
def solver_input(g,mode,mat,ctl,ne,chk=()):
    P=np.asarray(g['nodes']);H=g['H'];st=g['struts']; tol=1e-6
    nodes=[(x,y,-1) for x,y in P]; els=[]
    for s,(a,b,t) in enumerate(st):
        L=math.hypot(*(P[b]-P[a])); m=ne(L,t) if callable(ne) else ne; prev=a
        for k in range(1,m+1):
            if k<m: nodes.append((*(P[a]+(P[b]-P[a])*(k/m)),s)); cur=len(nodes)-1
            else: cur=b
            els.append((prev,cur,s,k-1,m,t)); prev=cur
    o=io.StringIO()
    E,sy,Hh,ef,kc,co=mat; o.write(f"{E!r} {sy!r} {Hh!r} {ef!r} {kc!r} {int(co)}\n"); o.write("%r %r %r %r %r %r %d\n"%ctl)
    o.write(f"{len(nodes)} {len(els)} {len(st)} {len(P)}\n"); pin=True
    for n,(x,y,s) in enumerate(nodes):
        f=[0,0,0];c=[0.,0.,0.]
        if s<0 and (y<tol or y>H-tol):
            top=y>H-tol
            f[1]=1;f[2]=1
            if mode in('tension','compression'):
                c[1]=(H if mode=='tension' else -H) if top else 0.
            else: f[0]=1; c[0]=H if top else 0.
        if s>=0 and (y<tol or y>H-tol):  # struts lying in the grip line are part of the grip
            f[1]=1; c[1]=((H if mode=='tension' else -H) if (y>H-tol and mode!='shear') else 0.)
            if mode=='shear': f[0]=1; c[0]=H if y>H-tol else 0.; f[2]=1
        nodes[n]=(x,y,s,f,c)
    if mode!='shear':
        for yy in (0,1): # pin lateral motion of the node nearest to the grip centre
            r=[(abs(nodes[i][0]-g['W']/2),i) for i in range(len(P)) if abs(P[i][1]-yy*H)<tol]
            i=min(r)[1]; nodes[i][3][0]=1
    for x,y,s,f,c in nodes: o.write(f"{float(x)!r} {float(y)!r} {f[0]} {f[1]} {f[2]} {c[0]!r} {c[1]!r} {c[2]!r} {s}\n")
    for a,b,s,p,m,t in els: o.write(f"{a} {b} {s} {p} {m} {float(t)!r}\n")
    o.write(f"{len(chk)} "+" ".join(map(repr,chk))+"\n")
    return o.getvalue()
def run(txt,exe='./solver',timeout=1000):
    r=subprocess.run(['nice','-n','10',exe],input=txt,capture_output=True,text=True,timeout=timeout)
    if r.returncode: raise RuntimeError("solver exit %d %s"%(r.returncode,r.stderr[-200:]))
    h=[];br=[];fail=0
    for L in r.stdout.splitlines():
        if L.startswith('H '): h.append([float(v) for v in L.split()[1:]])
        elif L.startswith('B '): br.append([float(v) for v in L.split()[1:]])
        elif L.startswith('FAIL'): fail=1; print(L)
    return dict(h=np.array(h),br=np.array(br),fail=fail,err=r.stderr.strip(),out=r.stdout)
def norm(g,rho):
    f=rho/density(g); return dict(g,struts=[(a,b,t*f) for a,b,t in g['struts']])
def suite(rho=0.15,nx=8,ny=10,rot=False):
    lt=2*S3/rho; lk=S3/rho; lh=2/S3/rho; 
    if not rot: W=nx*lt; H=ny*lt*S3/2
    else: W=nx*lt; H=round(ny*S3/2)*lt
    # hexagon cell chosen so grips fall on node rows
    D={}
    D['tri']=triangular(lt,W,H,1.0,rot); D['kag']=kagome(lk,W,H,1.0,rot)
    if not rot: m=round(H/(lh*S3/2)); lhx=H/(m*S3/2); 
    else: m=round(H/(1.5*lh)); lhx=H/(1.5*m)
    D['hex']=hexagonal(lhx,W,H,1.0,rot,1 if rot else 0)
    lr=4/(2*S3/2*1.5)/rho; 
    if not rot: m=max(1,round(H/(3*lr))); lr=H/(3*m)
    else: m=round(H/(S3*lr)); lr=H/(m*S3)
    D['reent']=reentrant(lr,W,H,1.0,rot=rot)
    return D,W,H,lt
def lineweighted(l,W,H,wt,rot=False):
    """triangular point set; strut thickness set by the index of the straight line it lies on: wt(family,index)"""
    def col(a,b):
        d=(b[0]-a[0],b[1]-a[1])
        if d==(1,0): return wt(0,a[1])
        if d==(0,1): return wt(1,a[0])
        return wt(2,a[0]+a[1])
    return triangular(l,W,H,None,rot,col)
def braced_kagome(l,W,H,w,rot=False,o=(0,0,1)):
    return lineweighted(l,W,H,lambda f,k:1.0 if (k-o[f])%2==0 else w,rot)
def braced_tri(l,W,H,w,m=3,rot=False,o=(0,0,0)):
    return lineweighted(l,W,H,lambda f,k:1.0 if (k-o[f])%m==0 else w,rot)
def lens(g,th,a,tie,tf=1.0):
    """replace every strut (a,b,t) by a lenticular link: axial fuse (2 halves) + two kinked rails (4 bars) + cross tie (2 halves).
    th: rail angle deg; a = 2 A_rail/A_fuse ; tie = A_tie/A_fuse. thickness later normalised to the target density.
    Struts lying on a grip line, or whose lens would leave the specimen, stay plain."""
    P=[tuple(p) for p in g['nodes']];E=[];W,H=g['W'],g['H'];T=math.tan(math.radians(th))/2; c=math.cos(math.radians(th))
    kind=[]
    for p,q,t in g['struts']:
        x0,y0=P[p];x1,y1=P[q];dx,dy=x1-x0,y1-y0;cx,cy=(x0+x1)/2,(y0+y1)/2
        m=[(cx-dy*T*s,cy+dx*T*s) for s in (1,-1)]
        if min(m[0][1],m[1][1])<-1e-6 or max(m[0][1],m[1][1])>H+1e-6:
            E.append((p,q,t*(1+a/c+2*tie*T))); kind.append('plain'); continue
        k=len(P);P+= [(cx,cy),m[0],m[1]]
        for u,v,w,s in ((p,k,1,'fuse'),(k,q,1,'fuse'),(p,k+1,a/2,'rail'),(k+1,q,a/2,'rail'),(p,k+2,a/2,'rail'),(k+2,q,a/2,'rail'),(k,k+1,tie,'tie'),(k,k+2,tie,'tie')):
            E.append((u,v,t*w)); kind.append(s)
    P=np.array(P); return dict(g,nodes=P,struts=E,kind=kind)
