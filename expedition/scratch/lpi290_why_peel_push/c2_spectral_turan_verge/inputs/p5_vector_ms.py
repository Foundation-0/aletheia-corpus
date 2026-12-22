"""Vector Motzkin-Straus test (d=2): sup over x in (R^2)^n and K_{w+1}-free G of
 R = sum_{i~j}(<xi,xj>_+)^2 / sum_{i,j}<xi,xj>^2  (ordered pairs, diagonal in denominator); claim R <= 1-1/w."""
import random, math
random.seed(7)
def ratio(x,adj):
    n=len(x);num=den=0.
    for i in range(n):
        for j in range(n):
            p=x[i][0]*x[j][0]+x[i][1]*x[j][1]; den+=p*p
            if adj[i][j] and p>0: num+=p*p
    return num/den
def step_grad(x,adj):
    n=len(x);num=den=0.;gn=[[0,0] for _ in x];gd=[[0,0] for _ in x]
    for i in range(n):
        for j in range(n):
            p=x[i][0]*x[j][0]+x[i][1]*x[j][1]; den+=p*p
            for c in (0,1): gd[i][c]+=4*p*x[j][c]
            if adj[i][j] and p>0:
                num+=p*p
                for c in (0,1): gn[i][c]+=4*p*x[j][c]
    R=num/den
    return R,[[(gn[i][c]-R*gd[i][c])/den for c in (0,1)] for i in range(n)]
def has_clique(adj,verts,s):
    if s==0: return True
    return any(has_clique(adj,[u for u in verts if u>v and adj[v][u]],s-1) for v in verts)
def rand_maximal(n,w):
    adj=[[0]*n for _ in range(n)];pairs=[(i,j) for i in range(n) for j in range(i)];random.shuffle(pairs)
    for i,j in pairs:
        common=[u for u in range(n) if adj[i][u] and adj[j][u]]
        if not has_clique(adj,common,w-1): adj[i][j]=adj[j][i]=1
    return adj
for w in (2,3,4):
    best=0
    for trial in range(400):
        n=random.randint(w+2,9);adj=rand_maximal(n,w)
        x=[[random.gauss(0,1),random.gauss(0,1)] for _ in range(n)];h=.5
        R,g=step_grad(x,adj)
        for it in range(250):
            y=[[x[i][c]+h*g[i][c] for c in (0,1)] for i in range(n)]
            R2,g2=step_grad(y,adj)
            if R2>R: x,R,g=y,R2,g2;h*=1.3
            else: h*=.5
            if h<1e-9: break
        if R>best: best=R
    print("omega",w,"best ratio",best,"claimed sup",1-1/w,"VIOLATED" if best>1-1/w+1e-9 else "ok")
