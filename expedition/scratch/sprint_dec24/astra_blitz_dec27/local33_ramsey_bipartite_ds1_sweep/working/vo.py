from itertools import combinations
def q(i):
 b=[(i>>j)%2 for j in range(6)]
 return (b[0]+b[1]+sum(b[j]*b[j+1] for j in (0,2,4)))%2
g=[{y for y in range(64) if x!=y and q(x^y)==0} for x in range(64)]
h=[set(range(64))-{x}-g[x] for x in range(64)]
def cl(g,a,d):
 if d==0:yield ();return
 for x in sorted(a):
  a=a-{x}
  for b in cl(g,a&g[x],d-1):yield (x,)+b
def report(g):
 for i in range(2,9):
  s=[len(set.intersection(*(g[x] for x in y))) for y in cl(g,set(range(64)),i)]
  if s:print(i,len(s),set(s))
report(g);report(h)
for x in [1,4]:
 for op in ['and','or','xor','sub']:
  a={z for z in range(64) if {'and':z in g[0]&g[x],'or':z in g[0]|g[x],'xor':z in g[0]^g[x],'sub':z in g[0]-g[x]}[op]}
  print(x,op,len(a),len(list(cl(g,a,3))),len(list(cl(h,set(range(64))-a,6))))
def jk(g,a,r):
 return sum(len(a.intersection(*(g[x] for x in y)))>=2 for y in cl(g,a,r-2))
for x in [1,4]:
 for a in [g[0],h[0],g[0]&g[x],h[0]&h[x],g[0]-g[x],g[0]|g[x],g[0]^g[x],(g[0]-g[x])-{x}]:
  print(x,len(a),'R',jk(g,a,4),len(list(cl(g,a,4))),'B',jk(h,set(range(64))-a,6),len(list(cl(h,set(range(64))-a,6))))
C=next(cl(h,set(range(64)),6))
print(C)
for i in range(1,7):
 a=set.intersection(*(g[x] for x in C[:i]))
 print(i,a,[(x,len(g[x]&a)) for x in a])
