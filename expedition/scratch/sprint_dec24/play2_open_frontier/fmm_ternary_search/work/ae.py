from pathlib import Path
import json,re
from fractions import Fraction as F
s=''.join(json.load(open(Path(Path('tmpdir').read_text().strip())/'ae'))['cells'][6]['source'])
a=s.split("np.array(")[1:]
def exact(t):
 v=F(t.strip())
 return int(v) if v.denominator==1 else str(v)
rows=[list(zip(*[[exact(t) for t in row.split(',') if t.strip()] for row in re.findall(r'\[([^\[\]]+)\]',mat)])) for mat in a]
print(len(rows),[len(row) for row in rows])
d=dict(shape=[2,4,5],rank=32,ring="Q",source="google-deepmind/alphaevolve_results mathematical_results.ipynb cell 6",**dict(zip('UVW',rows)))
Path('deliverable/schemes/q245.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
