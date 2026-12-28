from pathlib import Path
import json,os,sys
W=Path(os.environ['W'])
cuts=json.loads(Path('data/cuts.json').read_text())
for l in (W/'deep.out').read_text().splitlines():
 if not l.startswith('candidate'):continue
 pre,x,z=l.split(' |')
 tag,s,n,k,d,w=pre.split()
 if s not in sys.argv or any(row[0]==s for row in cuts):continue
 cuts.append([s,list(map(int,x.split())),list(map(int,z.split())),int(d)])
 Path('data/parents',s+'.json').write_bytes((W/'h'/(s+'.json')).read_bytes())
Path('data/cuts.json').write_text('[\n'+',\n'.join('  '+json.dumps(x)for x in cuts)+'\n]\n')
