from itertools import combinations,product
def ok(k,a,b):
 for c in [0,1]:
  N=[{j for j in range(len(a)) if a[i][j]==c} for i in range(len(a))]
  if any(len(x&y)>1 for x,y in combinations(N,2)):return False
  if any(a[5][j]==c==a[6][j] for j in range(5)):return False
 return True
for w in (0,2):
 for s in (1,0):
  z=0
  for x in product([0,1],repeat=10):
   a=[[-1]*7 for _ in range(7)]
   for (i,j),t in zip(combinations(range(5),2),x):a[i][j]=a[j][i]=t
   a[5][6]=a[6][5]=w
   for p in product(range(2),repeat=3):
    for i in range(5):
     a[i][5]=a[5][i]=2 if i<2 else p[i-2]
     a[i][6]=a[6][i]=2 if i in (0,2) else (1-p[i-2] if i>=3 else (s^p[0]))
    if ok(2,a,w):
     z+=1
     if z<=1:print(w,s,a)
  print('count',w,s,z)
