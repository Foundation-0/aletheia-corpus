import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'raw_t0/n1_chromatic7/oai/generator/lean/scripts/plane-coloring'))
from driver.tables import *
from collections import Counter
from itertools import product
def sub(x,y): return (x&y)==x
def one(x): return x.bit_count()==1
ps=pipe_systems()
ct=Counter()
for i,p in enumerate(ps[0]):
    c=p.continuation
    for W,O in product([5,10],[16,32]):
      N=15^W
      assert ((p.left==N or p.right==N) and p.left!=p.right)==((p.left==N)^(p.right==N))
      if c is None: continue
      A=act(c.frame,[15,31,7,15][c.target])
      M=act(c.frame,3 if c.target==3 else 0)
      X=W|O
      lean=(A&15)==W and sub(O,A) and (M&X).bit_count()<2
      rust=(A&15)==W and sub(O,A) and not (c.target==3 and sub(act(c.frame,3),X))
      assert lean==rust
      wall=any(sub(m,A) and one(p.near&m) for m in (3,6,12,9))
      pay=(not wall and sub(X,A) and [c.spine==30 or c.spine==29 and p.hot==0, c.spine==30 or c.spine==29 and p.hot==0, True, not sub(M,X)][c.target])
      ct[W,O,lean,pay]+=1
print(ct)
def lean(nx,wx,ny,wy,tx,ty,hx,hy):
    px,py=nx|wx,ny|wy
    if tx and ty and sub(nx,py) and sub(ny,px) and one(nx&ny):return 'N'
    if tx or ty:return '-'
    if sub(wx,py) and sub(wy,px) and one(wx&wy) and (px&py).bit_count()==3:return 'W'
    if nx==wy and (px^63)==ny and wx==(py^63) and hx and not hy:return 'X'
    if ny==wx and (py^63)==nx and wy==(px^63) and hy and not hx:return 'Y'
    return '-'
def knots(nx,wx,ny,wy,tx,ty,hx,hy):
    if tx!=ty:return False
    ox=63^nx^wx
    if tx:return one(ny&nx) and one(ny&wx)
    if ny==ox and wy==nx:return hx==3
    if ny==wx and wy==ox:return hx==0
    return one(wy&nx) and one(wy&wx) and one(ny&ox) and one(ny&wx)
stats=Counter()
diags=[(n,w) for n,w in product(range(64),repeat=2) if n.bit_count()==w.bit_count()==2 and n&w==0]
for (n,w),tx,ty,hx,hy in product(diags,range(2),range(2),range(4),range(4)):
    v=lean(10,5,n,w,tx,ty,hx,hy)
    k=knots(10,5,n,w,tx,ty,hx,hy) and knots(n,w,10,5,ty,tx,hy,hx)
    assert not k or v!='-'
    stats[k,v]+=1
print(stats)
