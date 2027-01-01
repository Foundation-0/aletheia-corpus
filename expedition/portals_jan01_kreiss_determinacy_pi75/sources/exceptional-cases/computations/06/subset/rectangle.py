"""Record exact ranks for the eight objects used in type E6 or E7."""
from pathlib import Path
import sys
from collections import Counter
from contextlib import redirect_stdout
import io
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify as v
assert __debug__ and v.n in (6,7)
if v.n == 6:
    import six
    B = six.C6()
    def expected(i,j,t):
        if not t: return 0 if i == j else None
        if min(i,j) < 6: return None
        return ({3:6} if i==j else {2:4,5:10}).get(t)
else:
    B = v.collections()+[v.build('J',[v.w(7777)],[])]
    def expected(i,j,t):
        if not t: return 0 if i == j else None
        return {4:8,8:16}.get(t) if i==j==7 else None
assert len(B)==8
print('ordered bundles', [x[0] for x in B])
positive = v.makeRoots(v.V)
maxheight=0
operators=set()
bgg_raw=v.bgg
rank_raw=v.rank
totals=Counter()
def bgg(x,y):
    global maxheight
    assert v.sub(x,y) in {tuple(k*sum(a[l]*v.roots[l][m] for l in v.V)
                               for m in v.V) for a in positive for k in range(1,5)}
    maxheight=max(maxheight,len(v.coeff(x,y)))
    operators.add((x,y))
    v.rank=rank_raw
    try: return bgg_raw(x,y)
    finally: v.rank=rank
def rank(columns):
    r=rank_raw(columns)
    if columns:
        counts["nonempty matrices"]+=1
        counts["sum of ranks"]+=r
    return r
v.bgg,v.rank=bgg,rank
for i,a in enumerate(B):
    for j,b in enumerate(B):
        swap=v.n==6 and {i,j} in ({2,3},{4,5},{6,7})
        for t in range(int(i<j and not swap),1+v.h//2):
            k=expected(i,j,t)
            counts=Counter()
            with redirect_stdout(io.StringIO()) as buf:
                terms,complexes=v.verify(a,b,t,k)
            print(buf.getvalue(),end='')
            counts.update({'tests':1,'complexes':complexes,'terms':terms,'survivors':int(k is not None)})
            assert terms==2*counts["sum of ranks"]+int(k is not None)
            totals+=counts
print("E",v.n,"TOTAL",dict(totals))
print('BGG operators',len(operators),'maximum height',maxheight)
print('All ranks and cohomology multiplicities checked.')
