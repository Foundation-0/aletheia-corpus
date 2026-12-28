import sys
from itertools import combinations,permutations
from collections import Counter
for name in sys.argv[1:]:
 l=[l for l in open(name) if 'cost' in l][-1]
 sizes=l.split()
 print(name,sizes[:8])
 p=list(map(int,l.split('perm ')[1].split(' colors')[0].split()));n=len(p)
 v=iter(map(int,sizes[-1]))
 C=[[-1]*n for _ in p]
 for i in range(n):
  for j in range(i):
   if C[i][j]>=0:continue
   x,y=i,j;k=next(v)
   while C[x][y]<0:
    C[x][y]=C[y][x]=k
    x=p[x];y=p[y]
    if k<3 and sizes[7]=='3':k=(k+1)%3
 print(Counter(tuple(sorted(row.count(i) for i in range(3))) for row in C))
 V=set(range(n))
 for i in range(3):
  print(i,[(x,y,sorted(z)) for x,y in combinations(V,2) if len(z:={j for j in V if C[j][x]==C[j][y]==i})>=2][:8])
 print('K4',[(a,b,c,d) for a,b,c,d in combinations(V,4) if C[a][b]==C[a][c]==C[a][d]==C[b][c]==C[b][d]==C[c][d]==3][:10])
 for i in range(n):
  print('%2d'%i,''.join('.' if j<0 else str(j) if j<3 else '-' for j in C[i]))
