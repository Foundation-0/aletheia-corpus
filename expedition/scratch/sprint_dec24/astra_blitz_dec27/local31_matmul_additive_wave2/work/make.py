from signed import *
from prelim import abc
def sign(x):return -1 if x<0 else 1
def neg(a):return tuple(-x for x in a)
def orient(rows,n):
 a=[unit(n,i) for i in range(n)]
 links=[]
 for v in rows:
  opts=[]
  for i,j in it.combinations(range(len(a)),2):
   for e,f in it.product((1,-1),repeat=2):
    if plus(a[i] if e==1 else neg(a[i]),a[j],f)==v:
     opts.append((e*(i+1),f*(j+1)))
  if not opts:raise ValueError(v)
  links.append(opts);a.append(v)
 return links
def form_choices(links,n):
 def rec(w,o):
  if len(o)==len(links):
   yield w,o;return
  for x,y in links[len(o)]:
   for s in [1,-1]:
    i=x*s*w[abs(x)-1];j=y*s*w[abs(y)-1]
    if i<0 and j<0:continue
    yield from rec(w+[s],o+[(i,j) if i>0 else (j,i)])
 yield from rec([1]*n,[])
def extract(t,c,n):
 a=[unit(n,i)for i in range(n)]+c
 return [(a.index(x)+1 if x in a else -(a.index(neg(x))+1)) for x in t]
def perm(u,sg):return [x*sg[abs(x)-1] for x in u]
def rev(links,out):
 groups=[[]for i in range(10+len(links))]
 for i,x in enumerate(out):groups[abs(x)].append(sign(x)*(i+1))
 ops=[];result=[]
 for k in range(len(groups)-1,0,-1):
  g=groups[k]
  if not g:raise ValueError('dead')
  if len(g)==1:h=g[0]
  else:
   e=-1 if all(x<0 for x in g)else 1
   h,*other=sorted([x*e for x in g],reverse=True)
   for x in other:
    ops.append((h,x));h=15+len(ops)
   h*=e
  if k>=10:
   for j in links[k-10]:groups[abs(j)].append(h*sign(j))
  else:
   if h<0:return
   result.append(h)
 return ops,result[::-1]
def gen(t,order=None):
 u,v,w=t
 a,b=map(circuits,(u,v))
 if order:
  c=[unit(9,i) for i in range(9)]
  for i,j in slp(w,order):c.append(plus(c[i-1],c[abs(j)-1],sign(j)))
  c=c[9:]
 else:c=circuits(w)
 iu,iv,iw=extract(u,a,6),extract(v,b,6),extract(w,c,9)
 links=list(it.product(*orient(c,9)))
 for wa,oa in form_choices(orient(a,6),6):
  for wb,ob in form_choices(orient(b,6),6):
   x=perm(iu,wa);y=perm(iv,wb)
   signs=[sign(i*j)for i,j in zip(x,y)]
   for l in links:
    r=rev(l,[e*j for e,j in zip(signs,iw)])
    if r:
     def orientv(rows,signs):return [a if sg>0 else neg(a)for a,sg in zip(rows,signs)]
     return ([orientv(u,x),orientv(v,y),orientv(w,signs)],[(oa,list(map(abs,x))),(ob,list(map(abs,y))),r])
def binary():
 t=datafile('set')[24]
 orders=[list(map(int,x.split()))for x in open('b44').readline().split('|')[1:]]
 stages=[]
 for n,order,row in zip([6,6,9],orders,zip(*t)):
  a=[1<<i for i in range(n)];ops=[]
  for v in order:
   ops.append(next((i+1,j+1)for i,j in it.combinations(range(len(a)),2) if a[i]^a[j]==v));a.append(v)
  stages.append((ops,[a.index(x)+1 for x in row]))
 stages[2]=rev(*stages[2])
 return [[[x>>i&1 for i in range(n)]for x in row]for n,row in zip([6,6,9],zip(*t))],stages
def write(name,out):
 t,ops=out
 print(name,[len(g)for g,r in ops],[sum(sum(map(abs,a))for a in r)for r in t])
 with open('deliverable/data/'+name+'.txt','w')as f:
  for row in zip(*t):
   print(*(''.join('0+-'[i]for i in r)for r in row),file=f)
  for a,r in ops:
   print(len(a),file=f)
   for x,y in a:print(x,y,file=f)
   print(*r,file=f)
if __name__=='__main__':
 write('binary',binary())
 for i in [59,94,196]:
  order=next(list(map(int,l.split('|')[-1].split()))for l in open('t47')if l.split()[2]==str(i))
  for t in lift(datafile('ter')[i-1]):
   q=gen(t,order)
   if q:break
  if q:break
 print(i)
 write('integer',q)
 write('published',gen([list(map(tuple,x))for x in abc]))
