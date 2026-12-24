from lift import *
import pickle,flint
inv,cuts,lam,Q,t=pickle.load(open('trade_5050.pkl','rb'));l=Lift(5,3,F3T);H=l.H;inv=int(inv);print('t',t,len(cuts),len(lam))
import itertools
w=np.array([sum(all(l.g[h][p[i]][p[(i+1)%5]]==1 for i in range(5)) for p in itertools.permutations(range(5))) for h in range(H)])
cuts=cuts[:len(lam)-1];D=10**7
tot=np.array([0]*H,dtype=object);mer={}
for (b,k,q),x in zip(cuts,lam):
    kk=max(tuple(int(v) for v in k),tuple(2-int(v) for v in k));mer[(b,kk)]=mer.get((b,kk),0)+x
out=[]
for (b,k),x in mer.items():
    v=int(round(D*x));
    if v<=0:continue
    x=np.array(k);C=(np.outer(x,x)+np.outer(2-x,2-x)).ravel();r=25*(np.rint(l.E[b].toarray()*120).astype(np.int64)@C)-8*np.rint(l.I[b]*120).astype(np.int64);tot=tot+v*r.astype(object);out.append((v,b,k))
# cutcol = r/(8*25*120): multiply everything by 24000
P=[]
for b in range(l.nb):
    q=(Q[b]+Q[b].T)/2*200*D;M=[[int(round(q[min(i,j),max(i,j)]))+(3000 if i==j else 0) for j in range(len(q))] for i in range(len(q))];P.append(M)
    tot=tot+np.rint(l.M[b].toarray()*120).astype(np.int64).astype(object)@np.array(M,dtype=object).ravel()
nu=int(round(lam[-1]*24000*D/inv/120));tot=tot+np.array([nu*(120-inv*int(x)) for x in w],dtype=object)
ok=all(flint.fmpz_mat([r[:k] for r in M[:k]]).det()>0 for M in P for k in range(1,len(M)+1))
print('max tot',max(tot),'pd',ok,'nu',nu)
if max(tot)<0 and ok:
    pickle.dump(dict(inv=inv,kap=25,nu=nu,cuts=out,P=P,keep=list(range(l.nb)),R=None,types=[l.typ(b).tolist() for b in range(l.nb)],flags=[[int(f) for f in F] for F in l.flags],info=l.info),open('cert25.pkl','wb'));print('SAVED')
