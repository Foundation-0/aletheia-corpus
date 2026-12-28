from pathlib import Path
import json
D=Path('deliverable')
c=D/'src/construct.py'
s=c.read_text().replace('    body = json.dumps(code', '''    if "exchange" in spec:
        code["exchange"] = spec["exchange"]
    body = json.dumps(code''')
c.write_text(s)
f=D/'data/patterns.json'
seeds=json.loads(f.read_bytes())
for tag,spec in seeds.items():
 p=spec['period']
 if int(tag.split('-')[0])!=10*p or int(tag.split('-')[2])<13:continue
 a,b=([dict(r) for r in spec['base'][t]] for t in 'XZ')
 fwd=[5,4,8,9,1,0,7,6,2,3]
 offsets={j:b[1][fwd[j]] for j in a[0]}
 shift=offsets[2]-a[1][2]-b[3][8]
 for j in (6,7):offsets[j]=(a[1][j]+b[3][fwd[j]]+shift)%p
 move=[fwd[j]*p+(offsets[j]-r)%p for j in range(10) for r in range(p)]
 spec['exchange']=move
 path=D/'data/codes'/(tag+'.json')
 code=json.loads(path.read_bytes())
 code['exchange']=move
 path.write_text(json.dumps(code,separators=(',',':')).replace('],[','],\n[')+'\n')
f.write_text('{\n'+',\n'.join(json.dumps(tag)+': '+json.dumps(spec)for tag,spec in sorted(seeds.items()))+'\n}\n')
