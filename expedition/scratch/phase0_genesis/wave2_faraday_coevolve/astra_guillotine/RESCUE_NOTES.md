# Rescue Notes from astra_guillotine_w2c.log

## Agent Messages
I’ll read the memo and the three C files first to pin down the update rules and tie conventions. Then I’ll build independent exact probes and check the proofs against them.

---
The C files settle two important conventions. W2C-1 computes every new spin from the old vector before flipping edges, and W2C-2 takes the negative branch at zero. I also found a zero-free exception to the claimed period list. At \(d=3\), \((-1,-1,-1)\) has least period 9. I’ll separate such shorter returns from the periods of whole open sectors.

---
I found a proof for the skew graph and a finite-state description for every odd order of the sign-sum map. The latter proves that every real orbit returns, including on switching walls. It also reveals open sectors with periods 366 at \(d=5\) and 2008 at \(d=7\), beyond the memo’s sampled maxima. I’m checking the sector counts and the median map’s exceptional basins independently.

---
The median map admits a short return calculation. It resets one parameter to an integer on the first return and the other on the second. That gives a route to proving global collapse, including irrational inputs and ties. I’ll verify the resulting finite cycle list and the claimed square-root time bound.

---
The graph verifier passed all 68,744 small unweighted states and 36 weighted stress cases. The assumptions matter. A tie-free asymmetric triangle can stay fixed, and updating spins in place on a single edge gives period 2. Both counterexamples will be in the report alongside the proof for the C update.

---
The exact \(d=3\) partition has 106 open cones and 296 lower-dimensional cells. I checked the shorter returns inside the open cones as well as the switching walls. Integer bounds on the spherical areas also confirm the memo’s four percentages to the precision it reported.

---

## Last 5 Command Outputs
### CMD: `/usr/bin/bash -lc "cat >>verify_w2c_guillotine.py <<'PY'


# Integer enclosures for spherical area, in units of 1/S radians.
S = 10**16


de`
```
W2C-2 d=3 4 ++++ rotations 1 floor(ppm) 97956
W2C-2 d=3 36 +++---++-+++---++-+++---++-+++---++- rotations 9 floor(ppm) 171692
W2C-2 d=3 44 +++--++-+++----++-+++---++-+++---++-+++---+- rotations 44 floor(ppm) 530719
W2C-2 d=3 52 +++--++-+++----++-+++---++-+++---+-+++--++-+++----+- rotations 52 floor(ppm) 199630
W2C-2 cells by (dimension,return) [((1, 16), 16), ((1, 28), 28), ((1, 52), 52), ((2, 24), 24), ((2, 28), 28), ((2, 44), 44), ((2, 52), 104), ((3, 4), 1), ((3, 36), 9), ((3, 44), 44), ((3, 52), 52)] shorter rays 1xP1 9xP9

```
### CMD: `/usr/bin/bash -lc 'cat /tmp/allverify.py'`
```
if tuple(0 if h==0 else 1 if h<2*H[i-1] else 2 for i,h in enumerate(H))!=v:raise ValueError
   return tuple(H)
 raise ValueError(v)
def vv(n):
 pset=set()
 for r in range(1,n+1):
  if n%r:continue
  for v in masks(r):
   H=heights(v)*(n//r)
   active=[i for i,h in enumerate(H) if h]
   seen=set()
   for e in range(1<<len(active)):
    E=[0]*n
    for j,i in enumerate(active):E[i]=(e>>j)&1
    X=tuple((2*E[i]-1)*H[i]+2*E[i-1]*H[i-1] for i in range(n))
    if X in seen:continue
    if sum(X[::2])!=sum(X[1::2]):raise ValueError
    x=X
    p=0
    while True:
     seen.add(x)
     if x[-1]>0:x=x[1:]+x[:1]
     else:x=(x[1]-2*x[0],)+x[2:]+(-x[0],)
     p+=1
     if x==X:break
    pset.add(p)
 p,t=periods(n)
 print(n,len(pset),sorted((p|t)-pset),sorted(pset-(p|t)))
for n in range(4,10,2):vv(n)

```
### CMD: `/usr/bin/bash -lc 'cat /tmp/allties.py'`
```
in v):continue
  yield v

def periods(n):
 N=1<<n
 pf=set()
 pt=set()
 for r in (r for r in range(1,n+1) if not n%r):
  for v in masks(r):
   z=sum(1<<i for i in range(n) if not v[i%r])
   trials=[]
   for i in range(r):
    if not v[i]:continue
    trig=1<<((i-1)%n)
    if v[i-1]!=2:
     trig|=1<<((i-2)%n)
    trials.append((1<<i,trig))
   hit=bytearray(N)
   for e in range(N):
    if hit[e] or e&z: continue
    h=e
    p=0
    while not hit[h]:
     hit[h]=1
     p+=r
     for toggle,trig in trials:
      if not h&trig:h^=toggle
     h=(h>>r)|((h&((1<<r)-1))<<(n-r))
    if e!=h:raise ValueError
    if z: pt.add(p)
    elif p!=2:pf.add(p)
 return pf,pt
if __name__=='__main__':
 for n in range(4,11,2):
  p,t=periods(n)
  print(n,len(p),len(t),len(p|t),max(p),max(t),sorted(t-p),sorted(p))

```
### CMD: `/usr/bin/bash -lc "cat >>verify_w2c_guillotine.py <<'PY'


def masks(r, full):
    \"\"\"Spatial period r of the heights. Quotient only by c`
```
ntity
W2C-2 d 7 generic count/max (63, 2008) [8, 56, 72, 80, 88, 128, 144, 152, 160, 192, 208, 240, 248, 256, 272, 296, 304, 320, 336, 368, 384, 392, 400, 408, 416, 424, 496, 520, 552, 560, 584, 640, 648, 672, 688, 696, 720, 736, 760, 784, 800, 832, 872, 944, 960, 976, 984, 1016, 1032, 1080, 1104, 1128, 1200, 1216, 1264, 1344, 1416, 1456, 1512, 1528, 1744, 1928, 2008]
  additional periods [1, 4, 16, 20, 24, 32, 40, 48, 64, 84, 92, 96, 112, 120, 129, 168, 176, 184, 212, 232, 276, 280, 292, 352, 464, 488, 504, 516, 564, 704, 912, 952]
  witness (-1, -1, -1, -1, -1, -1, -1) P 129 zero False nonidentity
  witness (0, -1, -1, -1, -1, -1, -1) P 256 zero True nonidentity
W2C-2 d 9 generic count/max (251, 10190) 
W2C-2 d 11 generic count/max (943, 47808) 

real	0m0.872s
user	0m0.866s
sys	0m0.003s

```
### CMD: `/usr/bin/bash -lc "python3 -I -B - <<'PY'
from itertools import product
exec(open('/tmp/med5_astra.py').read().split('for k in range')[0])
d`
```
0 (54, 107, 107, 53, -2) 54 -57
11 (107, 107, 53, -2, -57) 53 -111
12 (107, 53, -2, -57, -111) -2 -110
13 (53, -2, -57, -111, -110) -57 -52
start (6, 36, 61, 56, 19)
0 (6, 36, 61, 56, 19) 36 -18
1 (36, 61, 56, 19, -18) 36 -55
2 (61, 56, 19, -18, -55) 19 -75
3 (56, 19, -18, -55, -75) -18 -58
4 (19, -18, -55, -75, -58) -55 -2
start (2, 5, 7, 6, 0)
0 (2, 5, 7, 6, 0) 5 -6
1 (5, 7, 6, 0, -6) 5 -12
2 (7, 6, 0, -6, -12) 0 -13
3 (6, 0, -6, -12, -13) -6 -8
4 (0, -6, -12, -13, -8) -8 1
5 (-6, -12, -13, -8, 1) -8 10
6 (-12, -13, -8, 1, 10) -8 19
7 (-13, -8, 1, 10, 19) 1 19
8 (-8, 1, 10, 19, 19) 10 9
9 (1, 10, 19, 19, 9) 10 -2
10 (10, 19, 19, 9, -2) 10 -13
11 (19, 19, 9, -2, -13) 9 -23
12 (19, 9, -2, -13, -23) -2 -22
13 (9, -2, -13, -23, -22) -13 -8
2 (-1, 1, -1) (0, 0, 1) 5
2 (1, -1, 1) (0, 0, -1) 5

```
