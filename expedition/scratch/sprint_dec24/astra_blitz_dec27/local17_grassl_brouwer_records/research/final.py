from itertools import product
from pathlib import Path
D=Path("deliverable")
(D/"data").mkdir(exist_ok=True)
base=[]
for a,b,c,d in product(range(7),repeat=4):
 base.append(sum(1<<(7*i+(a+b*i+c*i*i+d*i*i*i)%7)for i in range(7))|(1<<(49+d)))
for n,i,r,file in [(57,105,0,'coll56.hits'),(60,34,4,'t60.hits')]:
 reps=open(file).read().splitlines()[i-1].split()
 (D/"data"/f"orbits{n}.txt").write_text('\n'.join(reps)+'\n')
 xs=base.copy()
 for s in reps:
  x=int(s,16);e=x>>56;x&=(1<<56)-1
  for h in range(56):
   xs.append(sum((x>>i&1)<<(i%8*7+i//8)for i in range(56))|(e<<56))
   x=(x//2)|((x&1)<<55)
   if r:e=((e*2)&((1<<r)-1))|(e>>(r-1))
 with open(f'base{n}','w') as f:
  print('$BASE=16',file=f)
  for x in xs:print(f'{x:x}',file=f)
 old=[int(x,16)for x in open(f'at{n}/w{i}').read().split()[1:]]
 extras=sorted(set(old)-set(xs)-set(old[:2401]))
 print(n,len(xs),len(extras),len(set(old[2401:])&set(xs)))
 ys=sorted(xs+extras)
 (D/"data"/f"code{n}.txt").write_text(''.join(f'{y:0{n}b}\n' for y in ys))
