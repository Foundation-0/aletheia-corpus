import json,sys,math,collections,os
def process(name,idx=0):
 n,k,d=map(int,name.split('-')[:3])
 h=json.load(open('work/h/'+name+'.json'))
 x,z=[h[t] for t in 'XZ']
 for p in range(n//2,1,-1):
  if any(a%p for a in (n,len(x),len(z))):continue
  if all(all(set((q//p)*p+(q+1)%p for q in row)==set(m[(i//p)*p+(i+1)%p]) for i,row in enumerate(m))for m in h.values()):break
 else:return
 rows=x[::p]+z[::p]; C=n//p; X=len(x)//p; Z=len(z)//p
 edges=[(i,q//p,q%p) for i,r in enumerate(rows)for q in r]; E=len(edges)
 eq=[]; seen=set();g=list(range(X+Z+C))
 def find(i):
  while g[i]!=i:i=g[i]
  return i
 for j,(a,b,v) in enumerate(edges):
  i,l=find(a),find(b+X+Z)
  if i!=l:
   g[i]=l;eq.append([int(r==j) for r in range(E)])
 a0=len(eq)
 for a in range(X):
  for b in range(X,X+Z):
   joint=collections.defaultdict(list)
   for j,(i,c,u) in enumerate(edges):
    if i==a:
     for t,(m,f,v) in enumerate(edges):
      if m==b and c==f:joint[(u-v)%p].append((j,t))
   for couples in joint.values():
    while couples:
     v=[0]*E
     for s in (1,-1):
      j,t=couples.pop();v[j]+=s;v[t]-=s
     eq.append(v)
 r=0;piv=[]
 while True:
  pivot=next(((l,j)for l in range(r,len(eq))for j,a in enumerate(eq[l])if abs(a)==1),None)
  if not pivot:break
  l,j=pivot;eq[r],eq[l]=eq[l],eq[r]
  if eq[r][j]<0:eq[r]=[-a for a in eq[r]]
  for i,u in enumerate(eq):
   if i!=r and u[j]:eq[i]=[x-u[j]*y for x,y in zip(u,eq[r])]
  piv.append(j);r+=1
 rem=[i for i in range(E) if i not in piv]
 bad=[[u[j] for j in rem] for u in eq[r:]if any(u)]
 print(name,C,X,Z,'gauge',a0,'free',len(rem),'leftover',bad[:2])
 if bad:return
 basis=[[int(i==j)if i in rem else -eq[piv.index(i)][j] for j in rem]for i in range(E)]
 with open('work/'+name+'.seed','w')as f:
  print(C,X,Z,E,len(rem),file=f)
  for (i,c,u),coeff in zip(edges,basis):print(i,c,*coeff,file=f)
for name in sys.argv[1:]:
 if os.path.exists('work/h/'+name+'.json'): process(name)
