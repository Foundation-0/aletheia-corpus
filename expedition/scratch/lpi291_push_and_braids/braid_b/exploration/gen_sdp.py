from conic import *
import pickle,json
def save(proofname,cert,x):
 # x is exact target (function over 38 masks) in units of 1/720
 rows=[];tags=[]
 for key,u in cert:
  if u is None:
   row=[int(g==key) for g in gs]
   tags.append([key])
  elif key is None:
   row=[15*g.bit_count()-0 for g in gs]
   row=[16*g.bit_count()-75 for g in gs]
   tags.append([])
  else:
   k,flags,q,a=bb[key]
   u=np.array(u,dtype=object)
   row=u@next(mtx for kk,f,mtx in bl if kk==k).astype(object)@u
   tags.append([*k,list(map(int,u))])
  rows.append(list(map(int,row)))
 a=sy.Matrix(rows).T
 piv=a.T.rref()[1]
 print('rank',a.shape,len(piv),piv)
 sol=a[list(piv),:].inv()*sy.Matrix([x[j] for j in piv])
 if any(w<0 and tag!=[] for w,tag in zip(sol,tags)):
  print('failed sign')
  return
 if any(s!=v for s,v in zip(a*sol,x)):
  print('failed identity')
  return
 den=lcm(*(int(w.q) for w in sol))
 res=[[int(w*den)]+tag for w,tag in zip(sol,tags)]
 print(proofname,'den digits',len(str(den)),'slope',(float(sol[-1])*240/720 if tags[-1]==[] else 0),'n',len(res))
 with open('exploration/'+proofname+'.json','w') as ff:
  json.dump({'den':den,'terms':res},ff)
 return True
def fixed():
 cols,cert=pickle.load(open('exploration/cone.pkl','rb'))
 TT=[None]*len(bb)
 for i,(k,fl,q,a) in enumerate(bb):
  b=np.einsum('ijk,i->jk',next(mtx for kk,f,mtx in bl if kk==k),z)
  N=sy.Matrix(b).nullspace()
  N=np.array(sy.Matrix.hstack(*N)).astype(int) if 0 else np.array([list(map(int,u*sy.ilcm(*[x.q for x in u]))) for u in N]).T
  TT[i]=N
 for scale in [1,2,3,5,10,20,50,100,300,1000,5000]:
  cs=[];ct=[]
  for i,(key,u) in enumerate(cert):
   if u is None:
    cs.append(cols[i]);ct.append((key,u));continue
   N=TT[key]
   v=np.linalg.lstsq(N,bb[key][2]@u,rcond=None)[0]
   r=N@np.round(scale*v/max(abs(v))).astype(int)
   r=r//gcd(*list(r))
   row=r.astype(float)@next(mtx for kk,f,mtx in bl if kk==bb[key][0])@r.astype(float)
   if max(abs(row))<1e-6:continue
   cs.append(row/max(abs(row)));ct.append((key,r))
  A=np.column_stack(cs+[V1])
  res=linprog([1]*len(cs)+[0],A_eq=A,b_eq=h,bounds=[(0,None)]*len(cs)+[(None,None)])
  if not res.success:continue
  picks=[c for c,w in zip(ct,res.x) if w>1e-10]+[(None,1)]
  print('scale',scale,'sol',len(picks))
  if len(picks)!=37:continue
  if save('fixed',picks,[720*Q(135,2816)*(1-Q(g.bit_count(),15))-c for g,c in zip(gs,[m.cut((0,(-1,1,1,1)))[i] for i in ids])]):break
def glob():
 L=[];ct=[]
 for it in range(60):
  sol=linprog(-cost,A_eq=[1-rho],b_eq=[1],A_ub=L or None,b_ub=[0]*len(L) if L else None,options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  if not sol.success:print(sol.message);break
  if -sol.fun<.04804778:
   picks=[c for c,w in zip(ct,sol.ineqlin.marginals) if w<-1e-10]
   print('window',it,-sol.fun,len(picks),len(L))
   if len(picks)==37:
    cc=[m.cut((0,(-1,1,1,1)))[i] for i in ids]
    a=[]
    for key,u in picks:
     a.append(list(map(int,u@next(mtx for kk,f,mtx in bl if kk==bb[key][0])@u)))
    opt=(sy.Matrix(a+[[720-48*g.bit_count() for g in gs]]).T.inv()*sy.Matrix(cc))[-1]
    print('opt',float(opt),len(str(opt)))
    if save('window',picks,[int(720-48*g.bit_count())*opt-c for g,c in zip(gs,cc)]):break
  zz=sol.x/sol.x.sum()
  ad=[]
  for j,(k,f,q,a) in enumerate(bb):
   M=next(mtx for kk,f,mtx in bl if kk==k)
   l,eig=np.linalg.eigh(np.einsum('ijk,i->jk',M,zz))
   for v,u in zip(l,eig.T):
    if v<-1e-7:
     uu=np.round(u*10**6).astype(int)
     ad.append((v,-uu@M@uu/720/10**12,(j,uu)))
  if not ad:break
  for _,c,t in sorted(ad,key=lambda t:t[0])[:10]:L.append(c);ct.append(t)
fixed()
glob()
