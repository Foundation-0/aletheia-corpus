# Rescued Astra ULTRA Miracle 1 Work (from 953 KB run)
## [agent_message]
I’ll read the reproducer and both reports first, then work on the proof, an independent verifier, and a prior-art check. I’ll keep the empirical claims separate from what the argument establishes.

## [agent_message]
The seven-site pump has an exact three-step formula. I also found that the reported “irrational” run used binary64 inputs. I’ll replay those values as exact dyadic rationals and test genuinely irrational inputs separately.

## [agent_message]
I found an exact counterexample in dimension seven. Every three steps in the moving frame, the displacement from a periodic state shrinks by \((\sqrt{17}-3)/2\) and stays nonzero. A tolerance test would eventually report a false lock. I’ll verify the branch symbolically and work out what can still be proved for periodic states and their basins.

## [agent_message]
I’ve found a family of Lyapunov functions. For each \(j\), the minimum sum over \(j\) nonadjacent sites can only increase. I’m also checking where the report’s geometric claims need qualifications, including whether every recurrent state must have an adjacent tie.

## [agent_message]
The geometric picture now has a precise qualification. Mixed two- and three-site blocks attract an open set onto lower-dimensional strata, but a recurrent state can have no adjacent ties. I also derived a finite test for each proposed period and shift, including shorter returns caused by spatial symmetry.


# Last 12 Command Outputs
## [cmd] `/usr/bin/bash -lc "cd /tmp; python - <<'PY'
from mat import *
for n in range(3,14):
 for _ in range(250):
  x=fix(tuple(randrange(1000) for i in range(n)))
  y=x;t=0;eq=0
  while y"'!=x or t==0:
   eq`
```
4 (77, 516, 780, 678) 4 1
6 (667, 400, 643, 170, 966, 482) 3 1
8 (980, 771, 347, 436, 840, 476, 210, 589) 8 1
10 (242, 1068, 123, 463, 322, 567, 306, 781, 241, 432) 5 1
12 (122, 638, 220, 679, 158, 489, 80, 618, 244, 798, 213, 216) 6 1

```

## [cmd] `/usr/bin/bash -lc "cd /tmp; python - <<'PY'
from matches import *
for x in [(73,33,56,26,29,31,27),(2552,4352,5180,4608,3813,9753,5975), (0,1,3,2,3)]:
 for _ in range(5):
  n=len(x)
  g=[sum(x[(i+j)%n`
```
v.vX.G. [3] [5]
vXvG.G. [1] [3, 5]
v.vGvGX [6] [3, 5]
v.vX.G. [3] [5]
vXvG.G. [1] [3, 5]
X.vv.vG [0] [6]
v..vX.G [4] [6]
vXXvG.v [1, 2] [4]
vv.vGX. [5] [4]
.vX.Gv. [2] [4]
X.G.v [0] [2]
GvGXv [3] [0, 2]
X.G.v [0] [2]
GvGXv [3] [0, 2]
X.G.v [0] [2]

```

## [cmd] `/usr/bin/bash -lc 'cat /tmp/mflow.py'`
```
from random import *
def F(x):
 n=len(x)
 return tuple(min(x[i],x[(i+1)%n])+max(0,x[i-2]-x[i-1]) for i in range(n))
def v(x): return tuple(max(0,a-b) for a,b in zip(x,x[1:]+x[:1]))
def R(x,j): return x[-(j%len(x)):]+x[:-(j%len(x))] if j%len(x) else x
def A(x):return R(F(x),-2)
def B(x):return R(F(x),1)
def fix(x):
 seen=set()
 while x not in seen:
  seen.add(x)
  x=F(x)
 return x
def printx(x):
 y=v(x);u=tuple(a-b for a,b in zip(x,y))
 print(' '.join('%3d'%i for i in x),' |',''.join('v' if a>b else '.' if a==b else '^' for a,b in zip(x,R(x,-1))),min(x),sum(y),min(y),sum(u), '  u',' '.join('%3d'%i for i in u))
if __name__=='__main__':
 seed(1)
 for n in [5,6,7,8,9,10,11,12,13,14,15]:
  x=fix(tuple(randrange(50) for i in range(n)))
  x=tuple(a-min(x) for a in x)
  for t in range(n//2+1):
   printx(x);x=A(x)
  print()

```

## [cmd] `/usr/bin/bash -lc 'cd /tmp; python mat.py; ls /tmp/*note*'`
```
2 Counter({1: 4})
[('10', 1)]
3 Counter({0: 3, 2: 3, 1: 1, 7: 1})
[('110', 2)]
4 Counter({1: 7, 0: 4, 2: 4, 5: 1})
[('1010', 1), ('1100', 1), ('1110', 2)]
5 Counter({1: 21, 0: 10, 11: 1})
[('10110', 1), ('11000', 1), ('11010', 1), ('11100', 1), ('11110', 1)]
6 Counter({1: 33, 0: 30, 7: 1})
[('101010', 1), ('101110', 1), ('110000', 1), ('111000', 1), ('111010', 1), ('111100', 1), ('111110', 1)]
7 Counter({0: 84, 1: 36, 2: 7, 8: 1})
[('1010110', 1), ('1011010', 1), ('1100000', 1), ('1100110', 1), ('1101010', 1), ('1101100', 1), ('1110000', 1), ('1111000', 1), ('1111100', 2)]
8 Counter({0: 144, 1: 95, 2: 16, 5: 1})
9 Counter({0: 318, 1: 136, 2: 30, 3: 27, 7: 1})
10 Counter({0: 690, 1: 223, 2: 60, 3: 20, 4: 20, 6: 10, 11: 1})
ls: cannot access '/tmp/*note*': No such file or directory

```

## [cmd] `/usr/bin/bash -lc 'cat /tmp/mflow.py'`
```
from random import *
def F(x):
 n=len(x)
 return tuple(min(x[i],x[(i+1)%n])+max(0,x[i-2]-x[i-1]) for i in range(n))
def v(x): return tuple(max(0,a-b) for a,b in zip(x,x[1:]+x[:1]))
def R(x,j): return x[-(j%len(x)):]+x[:-(j%len(x))] if j%len(x) else x
def A(x):return R(F(x),-2)
def B(x):return R(F(x),1)
def fix(x):
 seen=set()
 while x not in seen:
  seen.add(x)
  x=F(x)
 return x
def printx(x):
 y=v(x);u=tuple(a-b for a,b in zip(x,y))
 print(' '.join('%3d'%i for i in x),' |',''.join('v' if a>b else '.' if a==b else '^' for a,b in zip(x,R(x,-1))),min(x),sum(y),min(y),sum(u), '  u',' '.join('%3d'%i for i in u))
if __name__=='__main__':
 seed(1)
 for n in [5,6,7,8,9,10,11,12,13,14,15]:
  x=fix(tuple(randrange(50) for i in range(n)))
  x=tuple(a-min(x) for a in x)
  for t in range(n//2+1):
   printx(x);x=A(x)
  print()

```

## [cmd] `/usr/bin/bash -lc "cat /tmp/bnote.md; cd /tmp; python - <<'PY'
from mflow import *
for n in [20,40,80,160,320,640]:
 x=tuple(n-i for i in range(n))
 for t in range(n+1):
  if t in (n//4,n//2,n):print(`
```
### B cuts and their exact delays

Write $B=R^2T$, $v_i=(x_i-x_{i+1})_+$, $w_i=(x_{i+1}-x_i)_+$. Work on a periodic $B$-orbit with time indexed by $\mathbb Z$.
A **cut** at $i$ means $v_i\equiv0$ over this orbit. The identities
$$x'_i=x_i+v_{i-3}-w_{i-1},\qquad v'_{i+3}=(v_{i+3}+v_i-w_{i+2}-v_{i+1})_+$$
show that at a cut $w_{i+2}\equiv0$ by summing in time, so $x_{i+3}$ is constant.
Then $v_{i+3}$ cannot increase and is constant too. Thus either $i+3$ is a cut or $i+1$ is.

Suppose a cut exists. On the lifted cuts send $i$ to the first cut $j\ge i+3$.
Applying the alternative up to three time
...[clipped]...
.1525 0.95 0.265
20 20 0.155 0.95 0.38
40 10 0.0575 0.975 0.0825
40 20 0.14625 0.975 0.265
40 40 0.165 1.0 0.38125
80 20 0.05453125 0.9875 0.084375
80 40 0.16265625 0.9875 0.285625
80 80 0.1628125 0.9875 0.4078125
160 40 0.0533984375 0.99375 0.085859375
160 80 0.161484375 0.99375 0.2859375
160 160 0.1665625 1.0 0.408203125
320 80 0.052724609375 0.996875 0.0866796875
320 160 0.165634765625 0.996875 0.2922265625
320 320 0.16564453125 0.996875 0.41455078125
640 160 0.05240966796875 0.9984375 0.0870849609375
640 320 0.1653662109375 0.9984375 0.29224609375
640 640 0.16666015625 1.0 0.4145751953125

```

## [cmd] `/usr/bin/bash -lc "cd /tmp; python - <<'PY'
from mflow import *
x=(1,)*36+(0,)*36
for i in range(12):
 print(''.join(str(a) for a in x));x=F(x)
PY"`
```
111111111111111111111111111111111111000000000000000000000000000000000000
111111111111111111111111111111111110010000000000000000000000000000000000
111111111111111111111111111111111100100100000000000000000000000000000000
111111111111111111111111111111111001001001000000000000000000000000000000
111111111111111111111111111111110010010010010000000000000000000000000000
111111111111111111111111111111100100100100100100000000000000000000000000
111111111111111111111111111111001001001001001001000000000000000000000000
111111111111111111111111111110010010010010010010010000000000000000000000
111111111111111111111111111100100100100100100100100100000000000000000000
111111111111111111111111111001001001001001001001001001000000000000000000
111111111111111111111111110010010010010010010010010010010000000000000000
111111111111111111111111100100100100100100100100100100100100000000000000

```

## [cmd] `/usr/bin/bash -lc 'ls -la /tmp/*pump*; cat /tmp/bnote.md|wc -l'`
```
-rw-r--r-- 1 shahid shahid    2361 Jan  1 00:51 /tmp/pump.py
-rw-r--r-- 1 shahid shahid    2402 Jan  1 00:51 /tmp/pump2.py
-rw-r--r-- 1 shahid shahid    1515 Jan  1 00:55 /tmp/pump_cone.py
-rw-r--r-- 1 shahid shahid     559 Jan  1 00:58 /tmp/pump_dd.log
-rw-r--r-- 1 shahid shahid    1233 Jan  1 00:58 /tmp/pump_dd.py
-rw-r--r-- 1 shahid shahid 2101303 Jan  1 00:58 /tmp/pump_dd_5.pkl
-rw-r--r-- 1 shahid shahid 6302104 Jan  1 00:58 /tmp/pump_dd_6.pkl
-rw-r--r-- 1 shahid shahid    1316 Jan  1 00:59 /tmp/pump_ddfaces.py
-rw-r--r-- 1 shahid shahid    2031 Jan  1 00:59 /tmp/pump_debr.log
-rw-r--r-- 1
...[clipped]...

-rw-r--r-- 1 shahid shahid     497 Jan  1 00:56 /tmp/pump_poly.py
-rw-r--r-- 1 shahid shahid     722 Jan  1 00:52 /tmp/pump_queue.py
-rw-r--r-- 1 shahid shahid     587 Jan  1 00:53 /tmp/pump_rad.py
-rw-r--r-- 1 shahid shahid    1584 Jan  1 00:55 /tmp/pump_randeig.py
-rw-r--r-- 1 shahid shahid    1039 Jan  1 00:52 /tmp/pump_spec.py
-rw-r--r-- 1 shahid shahid    2155 Jan  1 00:55 /tmp/pump_st2.py
-rw-r--r-- 1 shahid shahid    2045 Jan  1 00:54 /tmp/pump_station.py
-rw-r--r-- 1 shahid shahid    3219 Jan  1 00:58 /tmp/pump_z3.log
-rw-r--r-- 1 shahid shahid    1051 Jan  1 00:56 /tmp/pump_z3.py
40

```

## [cmd] `/usr/bin/bash -lc 'cat faraday_signed_flow.c; cat /tmp/pump_exact.py; cat /tmp/pump.py'`
```
// gcc -std=c11 -O3 -Wall -Wextra faraday_signed_flow.c -o faraday_signed_flow
// Exact signed mass transport. All coefficient and orbit decisions use integers.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#include <time.h>
#define N 64
#define H (1<<24)
#define RING 128
#define CAP 10000000
static int pos(int x){return x>0?x:0;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int a,b,c,e,f,g,m;
static uint64_t steps,tests,grown,timeout,found,configs,allpass,shortpass,flags;
static int x0[9][12][8];
static int sign
...[clipped]...
11 or
                        max(abs(a - b) for a, b in zip(cur, rot(prev, -6))) < 1e-11):
                    if t - 3 > longest[0]:
                        longest = (t - 3, x)
                    break
    u_long, x_long = longest
    print(longest)
    print(tr)
    x0=x_long
    n=max(x.as_integer_ratio()[1] for x in x0)
    x0=tuple(int(x*n) for x in x0)
    print(n,x0)
    x=x0
    for t in range(1870):
        if t<45 or t>=1820 or t%100==0:
            y=tuple(round((v-min(x))/n,5) for v in x)
            print('%4d %.5f'%(t,min(x)/n),y,rot(y,-t))
        x=step_m1(x)
test_m1_deep()

```

## [cmd] `/usr/bin/bash -lc "cd /tmp; python - <<'PY'
from mflow import *
x=(13710269150706224,-23685355448065472,-21612335318591776,6451005100535066,-16922521958109582,-7653809937365120,-8399069783460803)
for `
```
0 -23685355448065472 (37395624598771696, 0, 2073020129473696, 30136360548600538, 6762833489955890, 16031545510700352, 15286285664604669)
1 -23685355448065472 (39468644728245392, 6762833489955890, 6762833489955890, 38659812723249317, 15286285664604669, 745259846095683, 0)
2 -22940095601969789 (38723384882149709, 14541025818508986, 0, 22628267212548965, 13795765972413303, 6762833489955890, 6017573643860207)
3 -22940095601969789 (24182359063640723, 28336791790922289, 6762833489955890, 14850074883995869, 13050506126317620, 15286285664604669, 0)
4 -22940095601969789 (6762833489955890, 3462446442728
...[clipped]...
3 4641 10
5 14 5567 10
5 15 6585 10
5 16 7686 10
5 17 8870 10
5 18 10141 10
5 19 11505 10
5 20 12954 10
6 1 16 9
6 2 119 13
6 3 488 21
6 4 1504 28
6 5 3826 31
6 6 8570 32
6 7 17630 34
6 8 33738 36
6 9 61213 40
6 10 105181 40
9 6 Counter({'unknown': 9})
10 6 Counter({'unknown': 10})
11 6 Counter({'unknown': 11})
12 6 Counter({'unknown': 10, 'auto': 2})
13 6 Counter({'unknown': 11, 'auto': 2})
14 6 Counter({'unknown': 12, 'auto': 2})
15 6 Counter({'unknown': 13, 'auto': 2})
16 6 Counter({'unknown': 14, 'auto': 2})
17 6 Counter({'unknown': 15, 'auto': 2})
18 6 Counter({'unknown': 17, 'auto': 1})

```

## [cmd] `/usr/bin/bash -lc "cd /tmp; python - <<'PY'
from mflow import *
x=(1,1,2,0,20,5,5,8,0,30)
for i in range(5): print(x,R(x,i));x=A(x)
PY"`
```
(1, 1, 2, 0, 20, 5, 5, 8, 0, 30) (1, 1, 2, 0, 20, 5, 5, 8, 0, 30)
(0, 0, 7, 5, 20, 0, 0, 9, 1, 30) (30, 0, 0, 7, 5, 20, 0, 0, 9, 1)
(5, 5, 2, 0, 20, 1, 1, 8, 0, 30) (0, 30, 5, 5, 2, 0, 20, 1, 1, 8)
(0, 3, 3, 1, 20, 0, 0, 13, 5, 27) (13, 5, 27, 0, 3, 3, 1, 20, 0, 0)
(1, 1, 2, 0, 20, 5, 5, 8, 0, 30) (5, 8, 0, 30, 1, 1, 2, 0, 20, 5)

```

## [cmd] `/usr/bin/bash -lc 'cat /tmp/pump_station.py; cat /tmp/pump_spec.py'`
```
import numpy as np,random,itertools
from pump_queue import F
from functools import lru_cache
def rotate(y,s):
    s%=len(y)
    return y[-s:]+y[:-s]
def search(d,ns=100,lim=10):
    L=np.roll(np.eye(d),-1,axis=0);I=np.eye(d)
    forms=I-L
    r=random.Random(d)
    examined=set()
    @lru_cache(None)
    def mat(sig):
        return L@L+(I-L@L)@(np.array(sig)[:,None]*forms)
    for j in range(ns):
        x=[r.randrange([1000,4,2,10][j%4]) for i in range(d)]
        for i in range(60):x=F(x)
        xs=[x]
        ret=False
        for p in range(1,d//2+1):
            xs.append(F(xs[-1]))
   
...[clipped]...
)&(vals.real>1e-7)&(vals.real<1-1e-6))
        if len(a)==0: continue
        w=vecs[a,:,b].real
        w=np.concatenate((w,-w))
        v=w
        for i in range(p):v=np.clip(v@forms.T,0,None)@(I-L@L).T+v@(L@L).T
        err=np.max(np.abs(v-np.roll(w,-s,axis=1)*np.tile(vals[a,b].real,2)[:,None]),axis=1)
        if min(err)<1e-7:
            idx=np.argmin(err)
            print('HIT',d,p,s,w[idx],vals[a,b][idx%len(a)],a[idx%len(a)],flush=True)
            return True
    print('OK',d,p,flush=True)
for n in range(3,17):
    for p in range(1,n//3+1):
        if n%p==0 and spec(n//p,p): quit()

```
