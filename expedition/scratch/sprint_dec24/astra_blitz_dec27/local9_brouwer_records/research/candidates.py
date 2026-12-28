import itertools,pathlib,sys
src=sys.argv[1]
file=pathlib.Path('chain')/src/'current'
rows=[int(x,16) for x in file.read_text().split()]
n=int(src[:2])
for k in [int(sys.argv[2])]:
 B=[sum(1<<j for j,x in enumerate(rows) if (x>>p)&1) for p in range(n)]
 choices=[]
 def rec(x,i,c,sel):
  if c==0:
   choices.append((len(rows)-x.bit_count(),sel));return
  for j in range(i,n+1-c): rec(x|B[j],j+1,c-1,sel+(j,))
 rec(0,0,k,())
 for j,(best,sel) in enumerate(sorted(choices,key=lambda t:-t[0])[:int(sys.argv[3])]):
  res=rows
  for pos in reversed(sel):
   res=[(x&((1<<pos)-1))|((x>>(pos+1))<<pos) for x in res if not(x>>pos&1)]
  out=f'{n-k}_{src}_{j}'
  path=pathlib.Path('chain')/out
  path.mkdir(exist_ok=True)
  (path/f'a{n-k}.8.7.{best}H').write_text(''.join('%x\n'%r for r in res))
  (path/'cut').write_text(str(sel))
  print(out)
