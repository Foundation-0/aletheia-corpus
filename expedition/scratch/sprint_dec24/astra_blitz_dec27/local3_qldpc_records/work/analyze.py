import itertools,collections,glob
for f in glob.glob('*.min'):
 n=int(f.split('-')[0])
 for a in open(f).read().split('side ')[1:]:
  r=[list(map(int,l.split())) for l in a.splitlines()[1:]]
  points=collections.Counter(i for row in r for i in row)
  pairs=collections.Counter(p for row in r for p in itertools.combinations(row,2))
  print(f,len(r),collections.Counter(map(len,r)),len(points), min(points.values(),default=0),n*(n-1)//2-len(pairs),min(pairs.values(),default=0),[i for i in range(1,n) if not pairs[0,i]][:16])
