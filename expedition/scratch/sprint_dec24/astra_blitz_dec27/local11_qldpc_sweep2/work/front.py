import csv
from fractions import Fraction as F
rows=[(*map(int,r[:4]),*r[4:]) for r in list(csv.reader(open('data/board.csv')))[1:]]
for w in range(5,9):
 print('w',w)
 for N in (158,180,192,1000):
  print(N,[max((F(k*d*d,n),u,t) for n,k,d,v,u,t in rows if n<=N and v<=w and (not exact or t=='exact')) for exact in (True,False)])
 for D in range(5,15):
  a=0;l=[]
  for n,k,d,v,u,t in rows:
   if n<=202 and w>=v and d>=D and k>a:
    a=k
    if l and int(l[-1].split('-')[0])==n:l.pop()
    l.append(u+('?' if t!='exact' else ''))
  print(D,' '.join(l))
