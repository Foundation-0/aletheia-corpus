# builds the 7-site data for the Lean file: rational pair coefficients and rotated copies of the cluster
import pickle,sys,numpy as np
sys.path.insert(0,'search')
from fractions import Fraction as F
from fo import G,canon,isnn
C,wl,grp,tgt,c,mn=pickle.load(open('/tmp/s_7b_1.pkl','rb'));n=len(C);pos={x:i for i,x in enumerate(C)}
D=int(sys.argv[1]);E=F(sys.argv[2])
# symmetrize over cluster automorphisms
aut=[]
for g in G:
    for b in C:
        ga=g(C[0]);t=(b[0]-ga[0],b[1]-ga[1])
        m={x:(g(x)[0]+t[0],g(x)[1]+t[1]) for x in C}
        if t[0]%2==0 and t[1]%2==0 and set(m.values())==set(C):aut.append(m)
idx={frozenset(w[0]):i for i,w in enumerate(wl)};cs=np.zeros(len(wl))
for m in aut:
    for i,w in enumerate(wl):cs[idx[frozenset(m[x] for x in w[0])]]+=c[i]/len(aut)
ci=[round(x*D) for x in cs]
for (a,b),t in zip(grp,tgt):
    d=round(t*D)-sum(ci[a:b]);
    # spread the defect over one automorphism orbit whose size divides it
    if d:
        for i in range(a,b):
            orb={idx[frozenset(m[x] for x in wl[i][0])] for m in aut}
            if d%len(orb)==0:
                for j in orb:ci[j]+=d//len(orb)
                break
        else:raise SystemExit('defect %d'%d)
words=[(ci[i],pos[w[0][0]],pos[w[0][1]]) for i,w in enumerate(wl) if ci[i]]
import itertools
lo=9
for k in range(n+1):
    st=[s for s in itertools.product((0,1),repeat=n) if sum(s)==k];ix={s:i for i,s in enumerate(st)};M=np.zeros((len(st),)*2)
    for s in st:
        for co,i,j in words:
            z=list(s);z[i],z[j]=z[j],z[i];M[ix[s],ix[tuple(z)]]+=co
    lo=min(lo,np.linalg.eigvalsh(M)[0]/D)
print('aut',len(aut),'words',len(words),'bound',lo-.5,'target',float(E),'slack',lo-.5-float(E),file=sys.stderr)
cop=[]
for g in G:
    p=[g(x) for x in C];mu=min(x[0]//2 for x in p);mv=min(x[1]//2 for x in p);sub={(1,0):0,(0,1):1,(1,1):2}
    cop.append([(x[0]//2-mu,x[1]//2-mv,sub[(x[0]%2,x[1]%2)]) for x in p])
pickle.dump((words,cop,D,E),open('/tmp/lean7.pkl','wb'))
print('words',words);print('copies',cop);print('max offset',max(max(a,b) for q in cop for a,b,_ in q))
