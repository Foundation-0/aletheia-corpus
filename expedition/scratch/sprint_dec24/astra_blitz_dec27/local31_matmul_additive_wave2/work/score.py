import collections,sys
def clos(t,n):
 a=set(1<<i for i in range(n))
 while True:
  b={x for x in t-a if any(x^y in a for y in a)}
  if not b:return len(t-a)
  a.update(b)
def sc(line):
 l=list(map(int,line.split()))
 rows=[l[i::3] for i in range(3)]
 ts=list(map(set,rows))
 nnz=sum(x.bit_count() for x in l)
 r=sum(sum(x.bit_count()>1 for x in t) for t in ts)+6
 aux=[clos(t,n) for t,n in zip(ts,[6,6,9])]
 return r+sum(x>0 for x in aux),nnz,tuple(aux),tuple(sorted(tuple(sorted(t))for t in ts))
l=[(sc(x),x) for x in open(sys.argv[1])]
print(len(l),len(set(a for a,b in l)),collections.Counter((a,b)for (a,b,c,d),_ in l).most_common(15))
for a,x in sorted({k[:3]:v for k,v in l}.items())[:12]:
 print(a,x.strip())
