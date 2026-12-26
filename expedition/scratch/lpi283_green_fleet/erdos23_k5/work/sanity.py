# Soundness test on real graphs: exact E[phi_F] at F = D_2/N^2 must be >= 0; equality rows must average to 0.
import sys,itertools,json;sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5')
import verify_erdos23_k5_4col as V;from fractions import Fraction as Q
def run(name,n,E):
    E=[tuple(e) for e in E];adj=[[0]*n for _ in range(n)]
    for a,b in E:adj[a][b]=adj[b][a]=1
    W=[r[:] for r in adj];col=[[0]*n for _ in range(n)]
    for k in range(1,5):
        for i in range(n):
            for j in range(n):
                if W[i][j] and not col[i][j]:col[i][j]=k
        W=[[int(any(W[i][k2] and adj[k2][j] for k2 in range(n))) for j in range(n)] for i in range(n)]
    best=99;cuts=[]
    for x in range(1<<(n-1)):
        c=0
        for a,b in E:
            if (x>>a)&1==(x>>b)&1:
                c+=1
                if c>best:break
        else:
            if c<best:best=c;cuts=[]
            cuts.append(x)
    F=Q(best,n*n);c=json.load(open(V.CERT));bad=V.rules();tb=V.tables(c,bad,False)
    eq=dict(c);eq['cuts']=[[1,c['cuts'][0][1],[0]*len(c['cuts'][0][2])]];eq['blocks']=[dict(b,P=[[0]*(i+1) for i in range(len(b['P']))]) for b in c['blocks']]
    te=V.tables(eq,bad,False);t0=tuple(c['cuts'][0][1])
    memo={};tot=[0,0,0,0];cnt=0
    for x in cuts:
        l=[(x>>i)&1 for i in range(n)]
        for v in itertools.product(range(n),repeat=3):
            v=(0,)+v;key=(tuple(l[i]^l[0] for i in v),tuple(col[v[i]][v[j]] for i,j in V.PAIRS))
            if key not in memo:
                a=[[0]*4 for _ in range(4)]
                for (i,j),z in zip(V.PAIRS,key[1]):
                    a[i][j]=a[j][i]=z
                if any(tuple(sorted((a[i][j],a[i][k],a[j][k]))) in bad for i,j,k in itertools.combinations(range(4),3)):raise RuntimeError('forbidden pattern occurs in '+name)
                A,B=V.phi(tb,key[0],a);Ae,Be=V.phi(te,key[0],a)
                for p in V.PERMS: # remove the dummy cut row
                    if (key[0][p[0]]^key[0][p[1]],a[p[0]][p[1]])==t0:
                        Be-=8
                        if a[p[2]][p[3]]==1:Ae-=4
                memo[key]=(A,B,Ae,Be)
            m=memo[key]
            for i in range(4):tot[i]+=m[i]
            cnt+=1
    print(name,'D_2 =',best,'min cuts',len(cuts),'E[phi_F]/den = %.3e'%float((tot[0]-F*tot[1])/(cnt*192*c['den'])),'>=0:',tot[0]-F*tot[1]>=0,'| equality rows average exactly 0:',tot[2]-F*tot[3]==0,flush=True)
g=sys.argv[1]
if g=='M20':run('Mobius M_20',20,[(i,(i+1)%20) for i in range(20)]+[(i,i+10) for i in range(10)])
else:run('C_'+g,int(g),[(i,(i+1)%int(g)) for i in range(int(g))])
