from screen import *
import json
for p in sorted([*Path('lp').glob('*.json'),*Path('cpm').glob('*.json'),*Path('.work/refine').glob('*.json'),*Path('.work/short').glob('*-w*-*-*-*-?-*.json')]):
 a=json.loads(p.read_bytes()); n,k,d,w=[a[i] for i in 'nkdw']
 if p.parent.name=='short' and len(a['moves'])!=1:continue
 t0=max((int(r['k']) for r in db if int(r['n'])<=n and int(r['d'])>=d and int(r['w'])<=w),default=0)
 print(p.stem,n,k,d,w,'k0',tally(2,w,d,n),t0,'equal',','.join(r['slug']+'w'+r['w'] for r in db if int(r['n'])==n and int(r['k'])==k and (int(r['d'])==d or int(r['w'])==w)))
