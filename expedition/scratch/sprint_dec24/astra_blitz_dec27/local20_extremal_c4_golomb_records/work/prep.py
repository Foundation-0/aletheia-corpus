from pathlib import Path
import re
p=Path('paper.txt').read_text()
bounds={}
for line in p[p.index("    50     175   175"):p.index("Table 1: Lower bounds")].splitlines():
 a=list(map(int,line.split()))
 for i in range(0,len(a),3): bounds[a[i]]=a[i+2]
bounds.update({199:1173,200:1184,201:1195,202:1206,203:1218})
Path("bounds").write_text(''.join(f'{n} {w}\n' for n,w in sorted(bounds.items())))
pop=bytes([(v-63).bit_count() for v in range(256)])
for n in range(75,204):
 b=bounds[n]
 with open(f'best{n}','wb') as out:
  seen=set()
  for f in sorted(Path('.').glob(f'iter*/n{n}.g6'),reverse=True):
   for g in f.read_bytes().splitlines():
    score=sum(g[4:].translate(pop))
    if score>b:raise ValueError((n,b,score))
    if score==b and g not in seen:
     out.write(g+b'\n')
     seen.add(g)
  if not seen:print('missing',n)
