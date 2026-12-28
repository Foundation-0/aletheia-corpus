f=open('steps')
def stage(inp):
 n,g,o=map(int,f.readline().split())
 def ref(i):return ('-' if i<0 else '')+inp[abs(i)-1]
 for _ in range(g):
  a,b=map(int,f.readline().split())
  inp.append('('+ref(a)+' + '+ref(b)+')')
 return [ref(int(i)) for i in f.readline().split()]
u=stage(['(x '+str(i)+')' for i in range(6)])
v=stage(['(y '+str(i)+')' for i in range(6)])
w=stage(['('+a+' * '+b+')' for a,b in zip(u,v)])
def ent(i,j,s):
 if i==j:return '(0 : Int)'
 if i>j:return '-'+ent(j,i,s)
 return '('+s+' '+str(i*(7-i)//2+j-i-1)+')'
def expr(i,j):
 return ' + '.join(ent(i,h,'x')+' * '+ent(h,j,'y') for h in range(4))
print('''-- A direct expansion of the executable circuit for arbitrary entries.
-- Each change of goal uses definitional equality.
theorem multiply (x y : Input) :
    execute (List.ofFn x) (List.ofFn y) = (List.range 16).map (standard x y) := by''')
for i,a in enumerate(w):
 print('  refine congrArg₂ List.cons ?_ ?_')
 print('  · change '+a+' =\n      '+expr(i//4,i%4))
 print('    grind')
print('  rfl')
