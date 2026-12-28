import hunt,itertools,random,collections,sys,json
from itertools import combinations as comb
def raw(t):
 key,w,f,m,_=hunt.data(t,0)
 return [[set(j for j,v in row) for row in f[s]]for s in 'XZ'],w
def swaps(T,w):
 for a in range(2):
  deg=collections.Counter(j for row in T[a] for j in row)
  syn=[sum(1<<i for i,row in enumerate(T[1-a]) if j in row)for j in range(w)]
  for i,row in enumerate(T[a]):
   for d in range(1,5):
    for leave in comb([x for x in row if deg[x]>2],d):
     for enter in comb([x for x in range(w) if x not in row and deg[x]<3],d):
      ss=0
      for x in leave+enter:ss^=syn[x]
      if ss:continue
      U=[r[:] for r in T]
      U[a][i]=row^set(leave+enter)
      if U[a].count(U[a][i])==1:yield U
def spec(T):
 return {'period':1,'base':{s:[[[j,0] for j in sorted(r)]for r in a]for s,a in zip('XZ',T)}}
def expr(T,w):
 return hunt.ls['expressions'](spec(T),w)
if __name__=='__main__':
 for t in (154,984,940,210):
  T,w=raw(t)
  print(t,collections.Counter(expr(U,w)[2] for U in swaps(T,w)))
