from pathlib import Path
d=Path('deliverable')
with (d/'CIRCUITS.md').open('w') as f:
 print('''# The two schedules

Read a1 through a6 from A in the order 11, 12, 13, 22, 23, 33. Use the same order for b1 through b6 from B. The first 15 p values are products. All later p values are sums or differences. The two digits following C denote row and column.

In the second schedule, addition is exclusive or and multiplication is the product of two bits.''',file=f)
 for name,title in [('integer','Integer arithmetic'),('binary','Arithmetic modulo two')]:
  t=iter((d/'data'/(name+'.txt')).read_text().splitlines()[15:])
  print('\n## '+title+'\n\n```text',file=f)
  u=[]
  for letter in 'abp':
   base=16 if letter=='p'else 7
   if letter=='p':
    for i,(x,y)in enumerate(zip(*u),1):print(f'p{i} = a{x} * b{y}',file=f)
    print(file=f)
   for i in range(int(next(t))):
    x,y=map(int,next(t).split())
    op='+'if y>0 else '-'
    print(f'{letter}{base+i} = {letter}{x} {op} {letter}{abs(y)}',file=f)
   u.append(next(t).split());print(file=f)
  for i,p in enumerate(u[-1]):print(f'C{i//3+1}{i%3+1} = p{p}',file=f)
  print('```',file=f)
