from proj import *
A={sum(1<<loc(i,j) for i in []):0}
def maskuv(a,b):
 x=0
 for i,j in it.product(bits(a),bits(b)):x^=1<<loc(i,j)
 return x
A={maskuv(a,b):(a,b)for a,b in it.combinations(range(1,8),2)}
def evals(x):
 return tuple(i for i in range(1,8)if (x & sum(1<<loc(j,k)for j,k in it.combinations_with_replacement(bits(i),2))).bit_count()%2)
D={2:29,3:5,4:51,5:3,6:23,7:7,10:24,16:46,18:30,20:54,23:6,24:10,26:26,29:2,30:18,36:48,46:16,48:36,51:4,52:52,54:20}
for x,y in D.items():print(x,y,A[x],evals(x),A[y],evals(y))
for t in [datafile('iu')[25],datafile('ter')[58],readset()[24]]:
 P=echelon([red(prod(x,y))for x,y,z in t])
 ext=[(x,y)for x,y in it.product(A,repeat=2)if not min([0]) and not any([])]
 import functools
 def ok(v):
  for p in P:v=min(v^p,v)
  return v==0
 r=sorted((x,y)for x,y in ext if ok(red(prod(x,y))))
 print(t,len(r),r)
 print('with nonedges',[(x,y)for x in range(1,64)for y in range(1,64)if ok(red(prod(x,y))) and (x,y)not in r])
