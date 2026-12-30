from search import *
from collections import Counter
for path in sorted(Path('.').glob('*.json')):
 n,k,d=map(int,path.stem.split('-')[:3])
 data=json.loads(path.read_text())
 x,z=([mask(r) for r in data[s]] for s in 'XZ')
 if any((a&b).bit_count()&1 for a in x for b in z) or n-k!=len(basis(x))+len(basis(z)):raise ValueError(path)
 print(path.stem,*(Counter(v.bit_count() for v in exact_log(a,b,n,d)) for a,b in [(x,z),(z,x)]),'col',max(sum(r>>j&1 for r in x+z) for j in range(n)), 'minstab',*(min((r.bit_count() for r in exact(b,n,4) if not red(basis(a),r)),default=5) for a,b in [(x,z),(z,x)]))
