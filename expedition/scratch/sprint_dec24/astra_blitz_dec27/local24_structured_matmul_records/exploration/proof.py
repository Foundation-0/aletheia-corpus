import textwrap
with open("deliverable/circuit.txt") as f:
 def stage():
  n,g,m=map(int,f.readline().split())
  return [list(map(int,f.readline().split())) for _ in range(g)],list(map(int,f.readline().split()))
 u,v,w=stage(),stage(),stage()
def evals(p,atoms,expressions=False):
 xs=list(atoms)
 def read(r):
  x=xs[abs(r)-1]
  return x if r>0 else ('-'+x if expressions else -x)
 for a,b in p[0]:
  xs.append(f'({read(a)} + {read(b)})' if expressions else read(a)+read(b))
 return [read(i) for i in p[1]]
def run(a,b,e=False):
 t=zip(evals(u,a,e),evals(v,b,e))
 return evals(w,[f'({x} * {y})' if e else x*y for x,y in t],e)
def unit(i):return [int(i==j) for j in range(6)]
idx=[[0,1,2],[1,3,4],[2,4,5]]
expr=run([f'(x {i})' for i in range(6)],[f'(y {i})' for i in range(6)],True)
def wrap(line):return '\n'.join(textwrap.wrap(line,width=100,subsequent_indent='      ',break_long_words=False,break_on_hyphens=False))
for k,z in enumerate(expr):
 terms=[(idx[k//3][t],idx[t][k%3]) for t in range(3)]
 rhs=' + '.join(f'(x {i}) * (y {j})' for i,j in terms)
 corrections=[]
 for i in range(6):
  for j in range(6):
   c=run(unit(i),unit(j))[k]-terms.count((i,j))
   if c%3:raise ValueError()
   if c:corrections.append(f'({c//3} : Int) * (x {i}) * (y {j})')
 print('  refine consEq ?_ ?_')
 print(wrap(f'  · change {z} % 3 = ({rhs}) % 3'))
 print(wrap('    refine modEq ('+(' + '.join(corrections) or '0')+') ?_'))
 print('    grind')
print('  rfl\n')
for name in 'wellFormed productCount additionCount height support tensorIdentity rankAtMost14 consEq modEq multiply'.split():
 print('#print axioms',name)
print('end Symmetric')
