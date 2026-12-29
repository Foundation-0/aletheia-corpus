from lib import *
import sys,random
D=5; mode=sys.argv[1]; seed=int(sys.argv[2]); random.seed(seed)
R=2
# edges: XL s (i,j), XR t (i,j), ZL t (h), ZR s (h)
def edges():
    for i in range(-R,R+1):
        for j in range(-R,R+1):
            for s in (0,1):
                yield ('XL',s,i,j); yield('XR',s,i,j); yield('ZL',s,i,j); yield('ZR',s,i,j)
E=list(edges());ix={e:i for i,e in enumerate(E)}
def vert(e):
    k,s,i,j=e
    return {'XL':(('X',i,j),('L',i+s,j)),'XR':(('X',i,j),('R',i,j+s)),'ZL':(('Z',i,j),('L',i,j-s)),'ZR':(('Z',i,j),('R',i-s,j))}[k]
sol=Cadical153();nv=len(E)*D
v=lambda e,t:ix[e]*D+t+1
for e in E:
    sol.add_clause([v(e,t) for t in range(D)])
    for a in range(D):
        for b in range(a): sol.add_clause([-v(e,a),-v(e,b)])
sel={}
def new():
    global nv; nv+=1; return nv
inc=collections.defaultdict(list)
for e in E:
    for w in vert(e): inc[w].append(e)
for w,L in inc.items():
    for a,b in itertools.combinations(L,2):
        s=new(); sel[s]=('ne',a,b)
        for t in range(D): sol.add_clause([-s,-v(a,t),-v(b,t)])
bef={}
def B(e,f):
    if (e,f) not in bef:
        o=new(); bef[e,f]=o
        for a in range(D):
            for c in range(D): sol.add_clause([-v(e,a),-v(f,c), o if a<c else -o])
    return bef[e,f]
for i in range(-R,R+1):
    for j in range(-R,R+1):
        for s in (0,1):
            for t in (0,1):
                h=(i+s,j+t)
                if ('ZL',t)+h not in ix: continue
                x=B(('XL',s,i,j),('ZL',t)+h);y=B(('XR',t,i,j),('ZR',s)+h)
                q=new();sel[q]=('sq',(i,j),s,t); sol.add_clause([-q,-x,y]);sol.add_clause([-q,x,-y])
o=('XL','XR') if mode=='L' else ('XR','XL')
for s in(0,1):
    for t in (0,1): sol.add_clause([B((o[0],s,0,0),(o[1],t,0,0))])
A=list(sel)
assert not sol.solve(assumptions=A)
core=list(sol.get_core());print('core0',len(core))
def cost(core): 
    es=set()
    for c in core:
        r=sel[c]
        if r[0]=='ne': es|={r[1],r[2]}
        else:
            (i,j),s,t=r[1:];h=(i+s,j+t);es|={('XL',s,i,j),('ZL',t)+h,('XR',t,i,j),('ZR',s)+h}
    return es
best=None
for rep in range(12):
    c=A[:] ;random.shuffle(c)
    # prefer near origin: sort by distance with noise, drop far first
    def far(x):
        r=sel[x]
        ps=[r[1][2:],r[2][2:]] if r[0]=='ne' else [r[1]]
        return max(abs(p[0])+abs(p[1]) for p in ps)
    c.sort(key=lambda x:-far(x)-random.random()*1.5)
    k=c[:]
    for x in c:
        if x not in k: continue
        t=[y for y in k if y!=x]
        if not sol.solve(assumptions=t): k=list(sol.get_core())if True else t
    es=cost(k)
    if best is None or (len(es),len(k))<best[0]: best=((len(es),len(k)),k,es)
print('best',best[0]);
for x in sorted(best[1]): print('  ',sel[x])
print(sorted(best[2]))
