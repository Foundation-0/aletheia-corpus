from collections import Counter,defaultdict
groups=defaultdict(list)
for line in open('t.txt'):
 v,*a,x=map(int,line.split())
 if v<104:groups[v,tuple(sum(x>>i&1 for x in a) for i in range(6))].append(tuple(a))
for (v,h),g in groups.items():
 for (w,j),f in groups.items():
  if h<=j and all(x+y<=8 for x,y in zip(h,j)):print(h,j,len(g),len(f),tuple(x+y for x,y in zip(h,j)))
