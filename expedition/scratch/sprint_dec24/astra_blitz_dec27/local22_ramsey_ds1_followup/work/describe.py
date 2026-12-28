from itertools import combinations
from collections import Counter
a=open("f1").read().split()
V=range(len(a))
part=[a.index(r) for r in a]
B=[{j for j in V if a[i][j]=='3'} for i in V]
U=[]
for i in V:
 if B[i] not in U:U.append(B[i])
t=''.join(chr(65+U.index(b)) for b in B)
print(t)
print(' '.join(chr(65+i)+chr(65+j) for i,j in combinations(range(9),2) if t.index(chr(65+i)) not in U[j]))
for i,b in enumerate(U):
 print(chr(65+i),len(b), ''.join(sorted({t[j] for j in b})))
print('clique',[(i,sum(all(a[x][y]=='3' for x,y in combinations(r,2)) for r in combinations(V,i))) for i in range(1,5)])
print('paths',Counter(sum(1 for j in B[x]&B[y]) for x,y in combinations(V,2) if y in B[x]))
print('maximal black', Counter(sum(len(B[z]&B[x]&B[y]) for z in B[x]&B[y])//2 for x,y in combinations(V,2) if y not in B[x]))
for k in '0123':
 print(k,Counter(r.count(k) for r in a), Counter(sum(a[x][i]==a[y][i]==k for i in V) for x,y in combinations(V,2)))
for i,j in [(0,1),(0,2),(1,2),(0,9),(1,10),(15,33)]:
 print('edge',i,j,a[i][j], [sum(a[i][x]==a[x][y]==a[y][j]==k for x in V for y in V if i!=y and j!=x) for k in '012'],sum(len(B[z]&B[i]&B[j]) for z in B[i]&B[j])//2)
