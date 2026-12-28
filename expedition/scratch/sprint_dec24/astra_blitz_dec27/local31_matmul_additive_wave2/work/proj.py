from synth import *
def echelon(V):
 b={}
 for v in V:
  for i in sorted(b,reverse=True):v=min(v,v^b[i])
  if v:b[v.bit_length()]=v
 return [b[i]for i in sorted(b,reverse=True)]
L=echelon([sum(1<<(6*i+j)for i,j,k in one if k==p) for p in range(9)])
def prod(x,y):
 return sum(y<<(6*i)for i in bits(x))
def red(a):
 for x in L:a=min(a,x^a)
 return a
def coords(S):
 P=[red(prod(x,y))for x,y,z in S]
 V=echelon(P)
 def get(p):
  x=0
  for i,b in enumerate(V):
   if p^b<p:x|=1<<i;p^=b
  return x
 return [get(p)for p in P]
def stat(S):
 P=coords(S)
 C=Counter(x^y for x,y in it.combinations(P,2))
 return len(set(P)),sum(C[x] for x in P)//3,tuple(sorted(Counter(C.values()).items()))
if __name__=='__main__':
 data=readset()
 print(Counter(map(stat,data)).most_common(10))
 print(stat(data[24]),coords(data[24]))
 t=datafile('ter')
 print(t[58],stat(t[58]))
