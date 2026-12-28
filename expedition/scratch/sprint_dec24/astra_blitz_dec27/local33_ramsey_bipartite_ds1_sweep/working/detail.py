exec(open('extend.py').read().split('for sets,edge')[0])
def get(name):
 x=open('deliverable/'+name+'.txt').read().splitlines()
 return [{i for i,c in enumerate(r) if c=='0'} for r in x]
V=set(range(64))
C=list(map(set,cl(h,V,6)))
P=[x&V for x in get('k8')[64:]]
for a in P:
 print('P',len(a),[(i,j) for i in V for j in g[i] if g[i]-g[j]-{j}==a][:4],sum(a.isdisjoint(c) for c in C))
for a,s in zip(P[::2],P[1::2]):
 print('Ppair',len(a&s),sum((a|s).isdisjoint(c) for c in C),{sum(len((a|s)&c)==1 and t in c for c in C) for t in a|s})
for a in get('j67')[64:]:
 print('B',sorted(V-a),min(len(c&a) for c in C),len(list(cl(h,V-a,5))))
p=get('k9')
r=[set(range(64,75))-{i}-p[i] for i in range(75)]
for k in range(2,5):print('blue',k,list(cl(r,set(range(64,75)),k)))
for fn in ['j58','k8','j67','k9']:
 R=get(fn)
 n=len(R)
 def size(g):
  z=[]
  for i in range(2,10):
   num=len(list(cl(g,set(range(n)),i)))
   if not num:break
   z.append(num)
  return z
 print(fn,size(R),size([set(range(n))-{i}-R[i] for i in range(n)]),flush=True)
