import re,sys,subprocess,os,pickle,math
os.environ['OMP_NUM_THREADS']='4'
from build import *
from sharp import TL
from fractions import Fraction as Q
def main(fn,T0,N=10**6):
    cl=[]
    t=list(TL.values());have={canon(x,3) for x in t}
    t+=[x for x in rep_types(False) if canon(x,3) not in have];H,pats,pid,one,rows=data(False,t)
    for l in open(fn):
        m=re.match(r'\s+([\d.]+) cut (\d+) 1 (\w+)',l)
        if m and int(m[2]) in TL:
            s=tuple({'a':0,'b':1,'c':2,'d':1}[x] for x in m[3]);ty=TL[int(m[2])]
            if len(s)==len(pats[ty]) and (ty,s) not in cl: cl.append((ty,s))
    cr=[]
    for ty,s in cl:
        cr.append([25*sum(w*(s[i]*s[j]+(2-s[i])*(2-s[j])) for (i,j),w in d['W'][ty].items())-8*d['ind'][ty] for d in rows])
    # c5 row: T0*120 - c5 , scaled
    cr.append([Q(T0)*120-d['c5'] for d in rows]);nc=len(cr);nH=len(H)
    bl=t+['one'];sz=[len(pats[b]) if b!='one' else len(one) for b in bl]
    # lp vars: nc, slack nH, t ; constraints nH + normalization
    ent=[];m=nH+1
    for h,d in enumerate(rows):
        for c in range(nc):
            if cr[c][h]: ent.append((h,-1,c,0,float(cr[c][h])/(200 if c<nc-1 else 1)))
        ent.append((h,-1,nc+h,0,1.0));ent.append((h,-1,nc+nH,0,1.0))
        for k,b in enumerate(bl):
            S=defaultdict(int)
            for (i,j),w in (d['M1'] if b=='one' else d['M'][b]).items(): S[max(i,j),min(i,j)]+=w
            for (i,j),w in S.items(): ent.append((h,k,i,j,w/20))
    for c in range(nc): ent.append((m-1,-1,c,0,1.0))
    nl=nc+nH+1
    txt=f"{m} {nl} {len(bl)}\n{' '.join(map(str,sz))}\n"+' '.join(['1']*(m-1)+['1'])+"\n"+' '.join(['0']*(nl-1)+['-1'])+f"\n{len(ent)}\n"+'\n'.join(' '.join(map(repr,e)) for e in ent)
    o=subprocess.run(['./sdp','1e-5','50'],input=txt,capture_output=True,text=True).stdout.split('\n')
    lp=[float(x) for x in o[1].split()];Xs=[[float(x) for x in l.split()] for l in o[2:2+len(bl)]]
    print([(x,len(pats[x])) for x in t]) if T0=='1/10000' else 0;print(fn,T0,'H',nH,'cuts',nc-1,'sdp',o[0],'margin',lp[-1]-1,flush=True)
    if lp[-1]-1<1e-5: return
    lam=[round(x*N) for x in lp[:nc]];Y=[]
    # combined: sum lam_c cr_c/200 + lam_T cr_T + <X,M>/20 ; multiply by 200
    for n,X in zip(sz,Xs): Y.append([[round(10*N*X[i*n+j])+(1 if i==j else 0)*2 for j in range(i+1)] for i in range(n)])
    worst=None
    for h,d in enumerate(rows):
        v=sum(lam[c]*cr[c][h] for c in range(nc-1))+200*lam[-1]*cr[-1][h]
        for k,b in enumerate(bl):
            for (i,j),w in (d['M1'] if b=='one' else d['M'][b]).items(): v+=w*Y[k][max(i,j)][min(i,j)]
        worst=v if worst is None else max(worst,v)
    ok=worst<0
    for n,y in zip(sz,Y):
        a=[[Q(y[max(i,j)][min(i,j)]) for j in range(n)] for i in range(n)]
        while a:
            if a[0][0]<=0: ok=False;break
            a=[[r[j]-r[0]*a[0][j]/a[0][0] for j in range(1,len(a))] for r in a[1:]]
    print(T0,'EXACT',ok,'worst',float(worst),flush=True)
    if ok:pickle.dump(dict(T0=T0,cuts=cl,lam=lam,blocks=list(zip(bl,Y)),one=one),open('ctf_%s.pkl'%T0.replace('/','_'),'wb'))
main(sys.argv[1],sys.argv[2],int(sys.argv[3]))
