"""Read printed results of two unrelated algorithms. Not part of either proof."""
import ast
from fractions import Fraction as R
from decimal import Decimal
from pathlib import Path
import hashlib

def require(ok):
    if not ok:
        raise ValueError('comparison')
def show(r):
    return Decimal(r.numerator)/Decimal(r.denominator)
text=Path('independent_kg3_recheck.py').read_text()
tree=ast.parse(text)
require(not any(isinstance(x,ast.Assert) or isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)) for x in ast.walk(tree)))
print('independent script sha256',hashlib.sha256(text.encode()).hexdigest())
print('no asserts or floating literals')
direct=[s.split() for s in Path('numerical_coefficients.tsv').read_text().splitlines()]
exact=[s.split() for s in Path('independent_coefficients.tsv').read_text().splitlines()]
require(len(direct)==len(exact)==1701)
diff=[]; normalized=[]
for j,((k,x),(n,y,rad)) in enumerate(zip(direct,exact)):
    require(k==n==str(2*j+1))
    delta=abs(R(x)-R(y))
    diff.append(delta)
    normalized.append(delta/R(rad))
    require(delta+R(1,10**35)<R(rad))
print('all 1701 modes inside reported independent intervals')
print('peak difference',show(max(diff)),'degree',1+2*diff.index(max(diff)))
print('sum absolute differences',show(sum(diff)))
print('max fraction of error allowance',show(max(normalized)),'degree',1+2*normalized.index(max(normalized)))
for ds in (direct,exact):
    print('first and tail',ds[0][1],show(sum(abs(R(a[1])) for a in ds[1:])))
out=Path('independent.out').read_text().splitlines()
def get(key):
    return R(next(line.split()[1] for line in out if line.startswith(key+' ')))
c=get('c1_lower')
s=get('S_upper')
v=get('v_lower')
q=R(17592168494175,17592186044416)
require(q*c/(1+R(17823,10000)*s)==v and v-R(13839711,20000000)==get('excess')>0)
print('exact inequality checks',show(v),show(1/v))
print('simple outward bounds')
for b in (R(691986389114326,10**15),R(28871376,10**15)):
    print(show(b))
simple=q*R(691986389114326,10**15)/(1+R(17823,10000)*R(28871376,10**15))
require(c>R(691986389114326,10**15) and s<R(28871376,10**15) and simple>R(13839711,20000000))
print('simple lower',show(simple))
