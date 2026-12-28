exec(open('patterns.py').read().split('if __name__')[0])
A=open('../../local15_ramsey_covering_records/deliverable/colouring.txt').read().split()
B=open('f1').read().split()
def reduce_board(X):
 Y=sat(X)
 sets=[]
 for u in Y:
  if u not in sets:sets.append(u)
 return quotient(X),[Y.count(s) for s in sets],''.join(chr(65+sets.index(y)) for y in Y)
g,w,s=reduce_board(A)
h,u,t=reduce_board(B)
print(g,w,s)
print(h,u,t)
for perm in it.permutations(range(9)):
 if not all(g[perm[i]][perm[j]]==h[i][j] for i in range(9) for j in range(i)):continue
 v=[w[i] for i in perm]
 if sum(x==y for x,y in zip(u,v))>=8:
  labels=''.join(chr(65+perm.index(ord(i)-65)) for i in s)
  print(perm,v,labels)
  for x in 'ABCDEFGHI':print(x,[j for j,c in enumerate(labels) if x==c])
print('scores',score(h,u),score(h,[7,3,7,3,3,3,3,3,3]))
