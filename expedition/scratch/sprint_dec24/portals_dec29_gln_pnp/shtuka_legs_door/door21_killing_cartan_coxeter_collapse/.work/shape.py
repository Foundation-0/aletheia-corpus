from collections import Counter,defaultdict
groups=defaultdict(list)
for line in open('t.txt'):
 v,*a,x=map(int,line.split())
 if v<110:groups[v,tuple(sum(x>>i&1 for x in a) for i in range(6))].append(tuple(a))
print(len(groups))
print([(h,len(g)) for (v,h),g in groups.items() if v==103][:100])
pairs=Counter()
d=Counter()
for (v,h),g in groups.items():
 for (w,j),f in groups.items():
  if v>w:continue
  c=0
  z=v+w+1
  for x,y in zip(h,j):
   c=max(0,(x+y+c-7)//2)
   z+=c
  pairs[z]+=len(g)*len(f)
  d[z]+=1
print(sorted(pairs.items())[:10],sorted(d.items())[:10])
