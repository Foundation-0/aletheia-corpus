from math import gcd,isqrt
def upper(x,y):return -(-x//y)
def test(u,v):
 a=u*u;b=v*v-a;c=u*v;d=v-u
 k=upper(u,d)
 q0=upper(a*a,v*b)
 m0=upper(u**3+a+v*v,b)
 m1=upper(u**3+a+v*v+(u-1)*(v-1),b)
 m=next(m for m in range(m0,m1+1) if ((m*b-u**3-a-v*v)-((m*b-u**3-a-v*v)*pow(v,-1,u)%u)*v)>=0)
 q1=upper(m*u,v)
 q2=upper(upper(c,b)*c-a,v)
 q=min(q1,q2)
 g=v+k+q
 return g,(k,q0,q1,q2,m)
if __name__=='__main__':
 op={int(x) for x in open("open6") if not x.startswith('#')}
 later={int(x.split()[0]) for x in open('v8.tsv') if not x.startswith('N')}
 op={x for x in op-later if x>400}
 dav=set()
 here={}
 for u in range(2,101):
  for v in range(u+1,2*u):
   if gcd(u,v)>1:continue
   a=u*u;b=v*v-a;c=u*v
   g,data=test(u,v)
   last=isqrt(1000000//b)
   if b>c:dav.update(i*i*b for i in range(2*v-(v-u)**2//v,last+1))
   vals=set(i*i*b for i in range(g,last+1))&op
   if u<13:print(u,v,g,data,b*g*g,len(vals),min(vals or [0]))
   for i in range(g,last+1):
    if i*i*b in op:here[i*i*b]=(u,v,i)
 print(len(here),len(dav&op),len(here.keys()-dav))
 print([(x,here[x]) for x in sorted(here.keys()-dav)[:50]])
