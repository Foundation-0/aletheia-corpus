from psd import *
from functools import lru_cache
K=[0,1,3,7,12,13,30]
sel=[x for x in bl if x[0][0]!=4 or x[0][1] in K]
rules=[(0,(-1,1,1,1)),(0,(0,-1,1,-1)),(0,(-1,-1,1,1)),(1,(-1,1,1,-1)),(1,(0,-1,1,-1)),(1,(-1,-1,1,-1))]
def extra():
 dic={t:{} for t in K}
 D={t:np.zeros(38) for t in K}
 for gi,g in enumerate(gs):
  for p in permutations(V):
   t=induced(g,p[:4])
   if t not in K:continue
   D[t][gi]+=1
   if not g&BIT[p[-2:]]:continue
   key=tuple(sorted(bits(g,j,p[:4]) for j in p[-2:]))
   dic[t].setdefault(key,np.zeros(38,dtype=int))[gi]+=1
 return dic,D
dic,D=extra()
def column(t,s):
 return sum(w*(1+s[i]*s[j]) for (i,j),w in dic[t].items())/2880,D[t]/720
def run(f0=.045,dmax=.3197,dmin=.2486,allcuts=False,maxiter=100):
 # maximize min residual cuts normalized by root mass in last iteration
 R=[(rule(c),1-rho if c[0]==0 else rho) for c in rules[:1]]
 cutkeys=[(-1,rules[0])]
 s=tuple(1 if i.bit_count()==2 else -1 for i in range(16))
 R.append(column(12,s)); cutkeys.append((12,s))
 L=[];cert=[]
 den=[1.0,0.01]
 if allcuts:
  for r in rules[1:]:
   R.append((rule(r),1-rho if r[0]==0 else rho));cutkeys.append((-1,r));den.append(1.)
 f=f0
 for it in range(maxiter):
  rows=np.column_stack(([-(c-f*p)/a for (c,p),a in zip(R,den)]+L+[rho,-rho],[1]*len(R)+[0]*(len(L)+2)))
  sol=linprog([0]*38+[-1],A_eq=[[1]*38+[0]],b_eq=[1],A_ub=rows,b_ub=[0]*(len(rows)-2)+[dmax,-dmin],bounds=[(0,None)]*38+[(None,None)],options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  if not sol.success: print('fail',sol.message);break
  z=sol.x[:38]
  if it%5==0:print('iteration',it,len(R),len(L),f,-sol.fun,rho@z)
  if abs(sol.fun)>1e-7:
   w=-sol.ineqlin.marginals[:len(R)]
   norm=sum(v*(p@z)/a for (c,p),a,v in zip(R,den,w))
   if norm>0:f=min(.07,max(.03,f+min(.005,max(-.005,-sol.fun/norm))))
  ad=[]
  for k,fl,a in sel:
   l,q=np.linalg.eigh(np.einsum('ijk,i->jk',a,z))
   for v,u in zip(l,q.T):
    if v<-1e-6:
     u=np.round(u*1e5).astype(int)
     ad.append((v,-u@a@u/720/1e10,(k,u)))
  for _,c,t in sorted(ad,key=lambda t:t[0])[:8]:
    L.append(c);cert.append(t)
  adds=0
  if allcuts:
   for t in K:
    tab=Counter({key:max(0,round(w@z*10**12)) for key,w in dic[t].items()})
    val,s,n=price(tab,2)
    c,p=column(t,s)
    if (c-f*p)@z<-1e-8 and (t,s) not in cutkeys:
     R.append((c,p));cutkeys.append((t,s));den.append(max(.001,p@z));adds+=1
  if not ad and not adds and abs(sol.fun)<1e-7:break
 print('result',it,len(R),len(L),f,-sol.fun,rho@z)
 print([(k,round(float(x),6)) for k,x in zip(cutkeys,-sol.ineqlin.marginals[:len(R)]) if x>1e-9])
 print([(int(g),round(float(w),6)) for g,w in zip(gs,z) if w>1.e-6])
 return R,cutkeys,L,cert,den,sol
if __name__=='__main__':
 run(maxiter=50)
 run(allcuts=True,maxiter=90)
