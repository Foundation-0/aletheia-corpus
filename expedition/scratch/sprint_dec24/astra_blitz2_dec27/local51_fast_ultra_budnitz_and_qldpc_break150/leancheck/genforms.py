from old import six,eight,cap
def basis(i):
 return [int(k==i) for k in range(6)]
def symbol(rows):
 return [(a[0][0], tuple(x[1] for x in a)) for a in zip(*rows)]
def sixrow(v):
 return six(*v[:4]), [(j+9)%18 for j in range(18)], [0]*18
def anyrow(r): return '['+', '.join(str(x) for x in r)+']'
for name,func in [('six',sixrow),('eight',lambda v:eight(*v))]:
 rows,pis,hs=zip(*(func(basis(i)) for i in range(6)))
 table = symbol([list(zip(pi,h)) for pi,h in zip(pis,hs)])
 print(f'def {name} : Template := ⟨')
 print('  '+anyrow(table)+',')
 print('  ['+',\n   '.join(anyrow(symbol(mat)) for mat in zip(*rows))+']⟩\n')
print('def sixBound : Symbolic :=')
print('  '+anyrow(symbol([cap(*basis(i)[:4]) for i in range(6)])))
