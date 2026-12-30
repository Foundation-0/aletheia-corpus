from mixed import *
import json
def survey(seq):
 X,Z=checks(seq)
 a=list(permutations(range(6)))
 safe=[set(orders(X,Z)),set(orders(Z,X))]
 count=dict(total=0,parallel=0,static=0,timed_x=0,timed_both=0)
 for p in a:
  H=[[row[i] for i in p] for row in X]
  for q in a:
   count["total"]+=1
   if not feasible(X,Z,p,q): continue
   count["parallel"]+=1
   if p in safe[0] and q in safe[1]: count["static"]+=1
   G=[[row[i] for i in q] for row in Z]
   if not sidecheck(H,G): continue
   count["timed_x"]+=1
   if not sidecheck(G,H):continue
   count["timed_both"]+=1
   if count["timed_both"]==1:
    count["first"]=(p,q)
 print(seq,count)
for seq in [[1,3,2,6,4,5],[1,3,4,5,2,6],[1,5,2,3,4,6]]:
 survey(seq)
