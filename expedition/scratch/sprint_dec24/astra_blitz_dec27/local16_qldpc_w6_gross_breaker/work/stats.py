import csv
r=[tuple(map(int,a[:4])) for name in ['board','prior'] for a in list(csv.reader(open('deliverable/data/'+name+'.csv')))[1:]]
for w in range(5,9):
 print('w',w)
 for d in range(7,19):
  k=0; p=[]
  for n,j,m,v in sorted(r, key=lambda a:(a[0],-a[1])):
   if j>k and v<=w and m>=d and n<=400:
    k=j;p.append((n,j))
  print(d,' '.join('%s/%s'%x for x in p if x[0]>=60), max((round(j*d*d/n,2),n,j)for n,j in p) if p else '')
