from pathlib import Path
import json
root=Path('deliverable/data')
f=root/'coordinates.json'
c=json.loads(f.read_bytes())
p=json.loads((root/'patterns.json').read_bytes())
for tag,item in c.items():
 go=True
 for file,seed,lim,norm in [('6',231,32000,0),('8',723,26000,1),('ex',903,22000,0),('more',485,20000,0),('hi',173,9000,0)]:
  for line in Path('work/'+file+'.log').read_text().splitlines():
   if not line.startswith('hit'):continue
   head,u,off=line.split('|')
   _,name,period,n,k,d,w=head.split()
   if item['template']==Path(name).stem and p[tag]['period']==int(period) and list(map(int,u.split()))==item['point']:
    item.update(seed=seed,limit=lim,floor=int(d),unit=norm)
    go=False;break
  if not go:break
 if go:raise ValueError(tag)
f.write_text('{\n'+',\n'.join(json.dumps(tag)+': '+json.dumps(spec)for tag,spec in sorted(c.items()))+'\n}\n')
