from pathlib import Path
import json
exec(Path("explore.py").read_text().split("for n in (")[0])
co={}
for n in range(137,172):
 if 145<=n<151 and n!=145 or n>=164:
  t=145 if n<=150 else 163
  g=read(Path(f'up{n}').read_bytes())
  co[n]={'source':t,'append': [sorted(x for x in g[i] if x<i) for i in range(t,n)]}
 if n<145 or 151<=n<=160:
  t=145 if n<145 else 163
  co[n]={'source':t,'delete':sorted(map(int,Path(f'drop{t}_{n}').read_text().split()))}
Path('../deliverable/data/comparisons.json').write_text('{\n'+',\n'.join('  "' + str(n)+'": '+json.dumps(c) for n,c in co.items())+'\n}\n')
