from pathlib import Path
import subprocess
D=Path('deliverable')
cases=[('six',1),('squareJ',5),('triangleJ',15),('squareFive',8),('squareSix',10)]
with open(D/'seeds.txt','w') as f:
 for case,b in cases:
  g=(D/'witnesses'/(case+'.txt')).read_text().splitlines()
  if b==1:
   print(case,len(g),0,file=f)
   print(Path('5-6.g6').read_text().splitlines()[1],file=f)
  else:
   print(case,len(g),b,file=f)
   print(*g[::b],file=f,sep='\n')
for case,b in cases:
 rows=(D/'witnesses'/(case+'.txt')).read_text().splitlines()
 seen=set()
 for i,r in enumerate(rows):
  for j in range(i):
   for val in ('01' if b==1 else '012'):
    if val==r[j] or (r[j],val) in seen:continue
    z=[list(x) for x in rows]
    z[i][j]=z[j][i]=val
    Path('mut.txt').write_text(''.join(''.join(x)+'\n' for x in z))
    p=subprocess.run(['./verify',case,'mut.txt'],capture_output=True)
    if p.returncode==1 and p.stderr==b'copy\n':
     seen.add((r[j],val))
     print(case,j,i,r[j],val)
