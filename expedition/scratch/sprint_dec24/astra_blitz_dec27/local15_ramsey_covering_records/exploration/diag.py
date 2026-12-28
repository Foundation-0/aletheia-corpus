import sys
a=iter(map(int,open('groups').read().split()))
while True:
 try:n=next(a);i=next(a)
 except:break
 g=[[next(a) for _ in range(n)] for _ in range(n)]
 if (n,i) not in [(36,11),(48,26),(54,5)]: continue
 m={36:30844915938,48:16471317042336,54:8188898733305938}[n]
 r,s={36:(4,15),48:(6,19),54:(8,20)}[n]
 v=[set(row[k] for k in range(n) if m>>k&1) for row in g]
 t=[(i,'r',len(v[i]&v[0]),g[i][i]) if i in v[0] else (i,'b',n-2-len(v[i]|v[0]),g[i][i]) for i in range(1,n)]
 print(n,[e for e in t if e[2]>=(r if e[1]=='r' else s)])
 from collections import Counter
 print(Counter(e[1:3] for e in t))
