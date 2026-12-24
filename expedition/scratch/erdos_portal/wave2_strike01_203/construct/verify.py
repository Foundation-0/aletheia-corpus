import ast
exec(open('bench.py').read(),{'__name__':'library','holder':globals()}) if False else None
__name__='library'
exec(open('bench.py').read())
with open('results') as f:
 line=max((l for l in f if l.startswith('18')),key=lambda l:int(l.split()[0]))
s=ast.literal_eval(line[line.index('['):])
m=1
step=6
for (p,d,x,a,b),c in zip(rows,s):
 m+=((-pow(x,-c,p)-m)*pow(step,-1,p)%p)*step
 step*=p
def verify(m,primes,D):
 masks=[0]*D
 for p in primes:
  rows={}
  mk=m%p
  for k in range(D):
   rows[mk]=rows.get(mk,0)|(1<<k)
   mk=2*mk%p
  rhs=-1%p
  u=pow(3,-1,p)
  for ell in range(D):
   masks[ell]|=rows.get(rhs,0)
   rhs=rhs*u%p
 return sum(v.bit_count() for v in masks)
primes=[r[0] for r in rows]
print('line',line)
print('m',m,'step',step,'count',verify(m,primes,5040))
print('primes',primes)
print('residues',[m%p for p in primes])
print('targets',[-pow(m,-1,p)%p for p in primes])
