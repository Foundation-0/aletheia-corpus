from itertools import product,permutations
def canon(rows):
 def normal(l):
  a,b,w=l[:6],l[6:12],l[12:]
  def sg(x):return next(i for i in x if i)
  s,t=sg(a),sg(b)
  return tuple([s*i for i in a]+[t*i for i in b]+[s*t*i for i in w])
 return sorted(map(normal,rows))
ref=canon([list(map(int,l.split())) for l in open("reed.dat").readlines()[1:]])
P=[(i,j) for i in range(3) for j in range(i,3)]
W=list(product(range(3),repeat=2))
lines=open('all3').readlines()
for i in range(234):
 F=[list(map(int,l.split())) for l in lines[16*i+2:16*i+16]]
 sz=[sum(y!=0 for l in F for y in l[a:b]) for a,b in ((0,6),(6,12),(12,21))]
 if sorted(sz[:2])!=[34,41] or sz[2]!=45:continue
 for p in permutations(range(3)):
  for x,y in product((1,-1),repeat=2):
   signs=[1,x,y]
   def f(l):
    def inp(u):return [u[P.index(tuple(sorted((p[a],p[b]))))]*signs[a]*signs[b] for a,b in P]
    a,b=inp(l[:6]),inp(l[6:12]);flip=sz[0]!=34
    return (b+a if flip else a+b)+[l[12+(3*p[j]+p[k] if flip else 3*p[k]+p[j])]*signs[k]*signs[j] for k,j in W]
   if canon(list(map(f,F)))==ref: print(i+1,lines[16*i],p,signs,sz)
