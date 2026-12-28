exec(open("score.py").read().split('l=[(sc')[0])
c=collections.Counter()
pool=set()
for line in open('multi'):
 l=list(map(int,line.split()))
 for x in [l[::3],l[1::3]]:
  c.update(x)
 pool.add(tuple(sorted(zip(l[::3],l[1::3],l[2::3]))))
print(len(pool),len(c),c)
print(sorted(collections.Counter((sum((r[2].bit_count()>1)for r in x),sum(t.bit_count()>1 for r in x for t in r),sum(t.bit_count()for r in x for t in r))for x in pool))[:10])
print(min((sum(t.bit_count()for r in x for t in r),x)for x in pool))
print(min((sum(t.bit_count()>1 for r in x for t in r),x)for x in pool))
def classify(t,n):
 t=set(t)
 return len(t-{1<<i for i in range(n)}),clos(t,n)
cs=collections.Counter()
for x in pool:
 u,v,w=zip(*x)
 i,j=classify(u,6);k,l=classify(v,6);m,n=classify(w,9)
 cs[i+k+m+6,(j>0)+(l>0),n]+=1
print(sorted(cs.items())[:38])
with open('set','w')as fp:
 for x in sorted(pool):
  fp.write(' '.join(str(t)for r in x for t in r)+'\n')
