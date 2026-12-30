"""Rigorous exclusion of near-antipodes and near-coincidences via a voxel cover."""
import json,itertools
from pathlib import Path
from math import isqrt
from fractions import Fraction as Q
import gzip
c=json.loads(gzip.decompress((Path.home()/'.cache/aletheia-snaps/kg3_werner_blinded_r1/kg3_certificate.json.gz').read_bytes()))
_,pairs=json.loads(Path('grid.json').read_text())
best=1<<158
witness=None
count=0
mass=0
offsets=list(itertools.product((-1,0,1),repeat=3))
for pi,((a,g),(b,h)) in enumerate(pairs):
    r={}
    for j,y in enumerate(b):
        for sign in (1,-1):
            v=tuple(sign*t for t in y)
            key=tuple(t>>79 for t in v)
            r.setdefault(key,[]).append((sign,j,v))
    for i,(x,y,z) in enumerate(a):
        u,v,w=x>>79,y>>79,z>>79
        for f,j,k in offsets:
            for sign,col,(xx,yy,zz) in r.get((u+f,v+j,w+k),()):
                ds=(x-xx)**2+(y-yy)**2+(z-zz)**2
                if ds<best:
                    best=ds
                    witness=pi,i,col,sign
    def length(d):
        return sum(isqrt(x*x+y*y+z*z) for x,y,z in d)
    count+=len(a)*len(b)
    mass+=Q(c['pairs'][pi][0]*length(g)*length(h),len(a)*len(b)<<220)
# Nodes in non-neighbor cells differ by >= 2^79 integer units on some axis.
# Each normalized point is within 2^-85 in Euclidean norm including rounding.
gap=Q((isqrt(best)-64)**2,1<<181)
print('pairs and products',len(pairs),count)
print('nearest pair i,j,sign (zero-based)',witness)
print('lower bound for 1-|true dot|',gap,'times 10^18 (floor)',gap*10**18//1)
print('estimated product speed mass times 10^16 (floor)',mass*10**16//1)
if count!=951160000 or gap<=Q(1,1<<47) or not 1<mass<2:
    raise ArithmeticError('endpoint or mass')
