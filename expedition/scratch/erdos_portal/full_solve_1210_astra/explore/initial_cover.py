from pathlib import Path
from math import lcm
for n in map(int, Path('shortlist_1939').read_text().split()):
 D=lcm(*range(1,n)); f=[[] for _ in range(n)]; y={}; S=0
 for p in range(2,n):
  if not f[p]:
   for j in range(p,n,p):f[j].append(p)
   S+=D//p
 for a in sorted(range(2,n),key=lambda a:-f[a][0]):
  p=f[a][0]; y[p]=max(y.get(p,0),D//(n-a)-sum(y[q] for q in f[a][1:]))
 E=sum(y.values())+D//(n-1)-S
 if E*2000>=1939*D:print(n,E*10**9//D)
