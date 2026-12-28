import json,sys
slug,x,z=sys.argv[1:]
n=int(slug.split('-')[0])
x,z=int(x),int(z)
a,b=json.load(open(slug+'.json')).values()
cols=[j for j in range(n) if j not in {x,z}]
X,Z=([[cols.index(j) for j in r if j in cols] for r in h if i not in r] for h,i in [(a,x),(b,z)])
print(len(cols),len(X),len(Z),max(map(len,X+Z)))
for r in X+Z:print(len(r),*r)
