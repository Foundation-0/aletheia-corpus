from itertools import permutations
from collections import Counter
cc=Counter()
for line in open('grlog'):
 if ',' not in line or ':' in line:continue
 al,t,x,y,g=line.split()
 if x!=y:continue
 x=int(x)
 aa=list(map(int,al.split(',')))
 for p in permutations(range(4)):
  a,b,c,d=[aa[j] for j in p]
  if (x+a)%b or (x+b)%c:continue
  if int(g[p[0]],16)!=(1<<p[1]) or int(g[p[1]],16)!=(1<<p[2]):continue
  k=(x+a)//b;l=(x+b)//c
  if not(int(g[p[2]],16)>>p[3]&1 and int(g[p[3]],16)>>p[0]&1):continue
  m,u=next((m,(x+c-m*d)//a) for m in range(1,(x+c)//d+1) if (x+c-m*d)%a==0)
  n,v=next((n,(x+d-n*a)//b) for n in range(1,(x+d)//a+1) if (x+d-n*a)%b==0)
  D=1+k+k*l+(k-v)*l*m
  key=t,bool(u),bool(v),n>u,n==u,D//a
  if key not in cc:print(key,line.strip(),(a,b,c,d),(k,l,m,n,u,v))
  cc[key]+=1
  break
 else:print(line);break
print(cc)
