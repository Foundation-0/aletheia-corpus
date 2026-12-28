from universal import *
def detect(t,s,blocks):
 a,b,forms,k,_=data(t,0)
 p={}
 for row in forms['XZ'[s]]:
  v=sum(1<<q for q,_ in row)
  while v and v.bit_length() in p:v^=p[v.bit_length()]
  if v:p[v.bit_length()]=v
 mask=0
 for x in blocks:mask^=1<<x
 v=mask
 while v and v.bit_length() in p:v^=p[v.bit_length()]
 print('residual',v,bin(mask))
 if v:
  for y in range(1<<b):
   if (mask&y).bit_count()%2 and all(not (r&y).bit_count()%2 for r in p.values()):
    print([j for j in range(b) if y>>j&1]);break
detect(210,0,[0,0,1,1,1,2,4,4,4,5,5,6,6,8,8,9,9])
detect(984,1,[0,2,2,3,4,4,5,6,11,12,13,14,16])
