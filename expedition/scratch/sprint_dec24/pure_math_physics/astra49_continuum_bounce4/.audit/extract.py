import json
from pathlib import Path
from fractions import Fraction as Q
r=Path('.audit/106/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar')
src=json.loads((r/'bounce4/BOUNCE4_RESULTS.json').read_bytes(),parse_float=str)
keys=['A','A1','C1','D1','C03','D03']
dst={}
for k in keys:
    grp=src['cases'][k]['grids']
    grids=sorted([int(x) for x in grp if x.isdigit()])[-2:]
    pair=[]
    for i in grids:
        rec=grp[str(i)]
        x=rec['third']
        window=rec['windows']
        peak=[w for w in window if Q(2,5)<Q(w['end'])<=Q(3,5)]
        Ec=Q(src['cases'][k]['parameters'][2])
        ss={Q(z['d']):z for z in rec['samples'] if z['origin']==2}
        if max(Q(w['sigma2']) for w in peak)/Ec-Q(x['T']['T1'])>Q('1e-10'): raise ValueError(k)
        if Q(ss[Q(1,2)]['twist'])!=Q(x['T']['T4']): raise ValueError('twist')
        pair.append(dict(n=i,T=x['T'],H=x['constraints']['H'],M=x['constraints']['M'],own=x['constraints']['self'],K0={nm:ss[0][nm] for nm in ('area','sigma2','ric','light','twist')},F=rec.get('fourth')))
    dst[k]=pair
z=json.loads((r/'results.json').read_bytes(),parse_float=str)
quiet={}
for row in z['interior']:
    if max(row['grids'])!=384:continue
    quiet[','.join(str(row[j]) for j in ('Q','a','Ec'))]={str(Q(s['k'])):[s[t] for t in ['sigma2','ric','light','twist','area']] for s in row['late'] if Q(s['k']) in (1,2,3,4,5,6,7)}
Path('anchors.json').write_text(json.dumps(dict(third=dst,quiet=quiet),indent=1)+'\n')
