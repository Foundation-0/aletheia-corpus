import json,hashlib,urllib.request
from pathlib import Path
root=Path('deliverable/data')
raw=json.loads((root/'patterns.json').read_bytes())
inputs={}
coordinates={}
for tag,spec in sorted(raw.items()):
 if 'parent' in spec:continue
 files=[f for f in Path('work/cert').glob(tag.split('-')[0]+'-*.json')if json.loads(f.read_bytes())['checks']==json.loads((root/'codes'/(tag+'.json')).read_bytes())['checks']]
 f=files[0]
 seed,*u=(Path('work/cand')/f.with_suffix('.src').name).read_text().split()
 name=Path(seed).stem
 p=spec['period']
 coordinates[tag]=dict(template=name, point=list(map(int,u)))
 if name in inputs:continue
 a=Path('work/h/'+name+'.json').read_bytes()
 h=json.loads(a)
 C,X,Z,E,F=map(int,Path(seed).read_text().splitlines()[0].split())
 t=int(name.split('-')[0])//C
 base={side:[[list(divmod(q,t)) for q in row] for row in h[side][::t]] for side in 'XZ'}
 res=urllib.request.urlopen('https://qecchallenge.com/codes/'+name+'.json', timeout=12).read()
 if h!=json.loads(res)['checks']:raise ValueError(name)
 inputs[name]=dict(period=t,base=base,sha256=hashlib.sha256(res).hexdigest())
 print(name,t,inputs[name]['sha256'],flush=True)
for label,obj in [('parents',inputs),('coordinates',coordinates)]:
 (root/(label+'.json')).write_text('{\n'+',\n'.join(json.dumps(tag)+': '+json.dumps(spec)for tag,spec in sorted(obj.items()))+'\n}\n')
