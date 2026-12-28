from pathlib import Path
for n in (49,61):
 def mul(a,b):
  if n==61:return a*b%n
  x,y=a%7,a//7
  u,v=b%7,b//7
  return (x*u-y*v)%7+7*((x*v+y*u)%7)
 def sub(a,b):
  if n==61:return (a-b)%n
  return (a%7-b%7)%7+7*((a//7-b//7)%7)
 def powers(g):
  a=1; l=[0]
  for _ in range(n-1):
   l.append(a);a=mul(a,g)
  return l
 g=next(g for g in range(2,n) if len(set(powers(g)))==n)
 v=powers(g)
 sq={mul(i,i) for i in range(1,n)}
 if n==49:sq={v[e+1]for e in range(48)if e%4<2}
 matrix=[''.join('x' if i==j else '1' if sub(i,j) in sq else '0' for j in v)for i in v]
 data=sum((int(c=='1')<<(x*n+y))for x,line in enumerate(matrix)for y,c in enumerate(line))
 swap=sum((v.index(sub(1,a))<<(6*i)) for i,a in enumerate(v))
 print(n,g,v,swap)
 Path('deliverable/p%d.txt'%n).write_text('\n'.join(matrix)+'\n')
 Path('runs/defs%d'%n).write_text(f'''def graph{n} : Graph := ⟨{n}, {data}⟩
private def flip{n} (i : Nat) := ({swap} >>> (6 * i)) % 64
''')
