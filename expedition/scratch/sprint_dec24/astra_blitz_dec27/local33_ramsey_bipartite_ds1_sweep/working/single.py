from itertools import combinations,product
def ok(k,a,b):
 for c in [0,1]:
  N=[{j for j in range(len(a)) if a[i][j]==c} for i in range(len(a))]
  if any(len(x&y)>1 for x,y in combinations(N,2)):return False
  if any(a[5][j]==c==a[6][j] for j in range(5)):return False
 return True
for k in [1]:
 for w in (0,2):
  z=0
  for x in product([0,1],repeat=10):
   a=[[-1]*7 for _ in range(7)]
   for (i,j),t in zip(combinations(range(5),2),x):a[i][j]=a[j][i]=t
   a[5][6]=a[6][5]=w
   for h in range(1,6):
    for pp in product((0,1),repeat=4):
     a[5][0]=a[0][5]=2
     for i,t in enumerate(pp,1):a[5][i]=a[i][5]=t
     for i in range(5):a[6][i]=a[i][6]=2 if (h>>i)&1 else 1-a[i][5] if i else 1
     if ok(k,a,w):
      z+=1
      if z==1:print(h,w,a)
  print(z)
