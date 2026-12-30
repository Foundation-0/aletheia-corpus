"""Save the board and open entries, resolving metrics from sparse rows and layouts."""
from pathlib import Path
import sys, csv, json, math, itertools
base=Path(__file__).resolve().parent
def row(path,source):
    a=json.loads(path.read_bytes())
    n,k,d=a['n'],a['k'],a['distance']['d']
    loc=a.get('locality',{})
    pts=loc.get('coordinates')
    gates=a['checks']
    rows=gates['X']+gates['Z'] if 'X' in gates else [list(set(q.get('X',[])+q.get('Z',[]))) for q in gates['S']]
    w=max(map(len,rows))
    radius=max((math.dist(pts[u],pts[v]) for r in rows for u,v in itertools.combinations(r,2)),default=0) if pts else None
    layers=loc.get('layers',1) if pts else None
    cell='unrestricted'
    if pts and len(pts[0])==2:
        if layers<=2 and radius<=7.000000001: cell='bilayer'
        if layers==1 and radius<=4.000000001:cell='single'
    circ=a.get('circuit',{})
    c=a.get('code_type','CSS')
    dist=circ.get('d_circ',{})
    return [source,path.stem,c,n,k,d,w,layers,cell,radius,circ.get('rounds'),min((v['value'] for v in dist.values() if isinstance(v,dict) and 'value' in v),default=None),k*d*d/n,a.get('family')]
def save(rows,name):
    with open(name,'w') as f:
        out=csv.writer(f)
        out.writerow('source slug type n k d w layers class radius cycles d_circ kd2_per_n family'.split())
        out.writerows(rows)
if __name__=='__main__':
    sub=base/sys.argv[1] if len(sys.argv)>1 else base
    if len(sys.argv)==1:
        save((row(p,'pin') for p in sorted((base.parent/'upstream_qldpc_challenge/codes').glob('*.json'))),base/'board.csv')
    save((row(p,p.parent.name) for p in sorted(sub.glob('pr-*/*.json')) if p.name!='files.json'),sub/'pending.csv')
