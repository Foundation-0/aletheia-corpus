"""Bind circuit inputs and expand all row and combined degree vectors."""
from pathlib import Path
from hashlib import sha256
import json
def profile(path):
    v=json.loads(path.read_bytes())
    result={}
    for j,h in [('X',v['hx']),('Z',v['hz']),('all',v['hx']+v['hz'])]:
        d=[0]*v['n']
        for row in h:
            for q in row:d[q]+=1
        result[j]=dict(row=list(map(len,h)),data=d)
    return dict(weights=result,inputs={kind:sha256((Path('results',kind)/path.name).read_bytes()).hexdigest() for kind in ['codes','schedules','planar']})
if __name__=='__main__':
    Path('results/profiles.json').write_text(json.dumps({p.stem:profile(p) for p in sorted(Path('results/codes').glob('*.json'))},separators=(',',':'))+'\n')
