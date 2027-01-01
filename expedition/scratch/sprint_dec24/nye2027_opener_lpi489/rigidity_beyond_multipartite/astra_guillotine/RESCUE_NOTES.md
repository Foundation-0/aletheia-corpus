# Rescue Notes from astra_guillotine_rigidity2.log

## Agent Messages
I’ll read the probe first, then build a standalone two-prime oracle and check the proofs and cited literature independently. I’ll keep all new files in `astra_guillotine` and the report within 95 lines.

---
I found a prior-art match for the six-dimensional witness. Sun and Ye explicitly mention the same four-chain attachment. I’ll check how far that overlap extends and test whether the displayed equations admit cases outside the proof’s assumptions.

---
The matching claim has a counting contradiction. For \(K_{8,5,5}-M_3\) in dimension six, the edge count forces at least 15 stresses. The proposed formula gives 3. I’ll also test cases where every stress already satisfies the center condition, to isolate which extra hypotheses are needed.

---
Both primes gave the headline graph \((s,\rho)=(2,3)\), connectivity 8, and unchanged rigidity rank after all 77 edge deletions. I also confirmed that the displayed equations admit a full-rank example if \(r_i>c\) is dropped. I’ll separate that case from the intended family in the results.

---
The first sweep found no single-edge mismatch across 31,149 deletions when the triangle score applies only on its rank branch. The probe leaves that convention undefined, and using the raw score misses its own \(K_{12,7,6}\) example. I’ll record both readings and expand the boundary tests.

---
The runs separate two ways the matching claim fails. Some graphs have extra stresses outside the proposed subspace. In others, every stress vanishes on the center, yet a short leaf still permits extra stresses. I’m testing a narrower statement that requires vanishing on all three part spans.

---

## Last 6 Command Outputs
### CMD: `/usr/bin/bash -lc "ps -C astra_r2 -o pid,%cpu,etime; head -3 test.raw; python3 - <<'PY'
from astra_guillotine_rigidity2 import *
generate()
`
```
    PID %CPU     ELAPSED
2740050  794       00:07
Counter({'small': 45909, 'base': 12941, 'boundary': 5069, 'prefix': 867, 'M6': 127, 'M3': 124, 'B': 88, 'M0': 84, 'fan': 27, 'bent': 27, 'grid': 27, 'negative': 1}) 65291 Counter({4: 127, 3: 124, 2: 109, 1: 84})
Counter({(16, 4): 20})
Counter({((13, 12), 10): 3, ((14, 12), 10): 2, ((13, 13), 10): 1, ((12, 12), 10): 1, ((13, 13), 11): 1, ((14, 14), 12): 1, ((15, 15), 13): 1, ((16, 16), 14): 1, ((17, 17), 15): 1, ((15, 14), 10): 1, ((16, 16), 12): 1})

```
### CMD: `/usr/bin/bash -lc "python3 - <<'PY'
p='astra_guillotine_rigidity2.c'
s=open(p).read().replace('cloops','coloops')
s=s.replace('coloops,block`
```
Counter({'small': 45909, 'base': 12941, 'boundary': 5069, 'prefix': 867, 'M6': 127, 'M3': 124, 'B': 88, 'M0': 84, 'fan': 27, 'bent': 27, 'grid': 27, 'negative': 1}) 65291 Counter({4: 127, 3: 124, 2: 109, 1: 84})

real	0m31.541s
user	3m43.776s
sys	0m0.414s

```
### CMD: `/usr/bin/bash -lc "cat >> astra_guillotine_rigidity2.py <<'PY'

def compare(rows, write=True):
    data={}
    it=iter(rows)
    for j in jo`
```
 11
fan pure dependent 11
fan pure fails 11
fan wrong rho 25
fan wrong s 24
fan wrong support 27
global mismatch 0
grid any failure 21
grid count 27
grid independent 20
grid independent failures 14
grid pure 11
grid pure dependent 5
grid pure fails 5
grid wrong rho 17
grid wrong s 19
grid wrong support 17
largest 12706
negative deletions 238
rank mismatch 0
raw triangle mismatch 69
single 51213
single b=-1 3550
single b=-10 291
single b=-11 160
single b=-12 81
single b=-13 35
single b=-14 13
single b=-15 3
single b=-2 3424
single b=-3 3296
single b=-4 2947
single b=-5 2377
single b=-6 1753
single b=-7 1204
single b=-8 788
single b=-9 491
single b=0 3557
single b=1 5461
single b=10 451
single b=11 176
single b=12 40
single b=13 2
single b=2 5156
single b=3 4170
single b=4 3042
single b=5 2603
single b=6 2223
single b=7 1775
single b=8 1305
single b=9 839
single d<=15 51211
smallest 12935

```
### CMD: `/usr/bin/bash -lc "python3 - <<'PY'
from astra_guillotine_rigidity2 import *
generate()
it=iter(open(\"test.raw\")); obs={}
for j in jobs:
 `
```
=0, active=0, kappa=12, tests=212, bad=0)
Job(d=14, n=(16, 16), r=(11, 13), pair=(0, 1), cut=()) Obs(edges=389, rank=343, s=46, rho=11, cl=0, block=0, active=0, kappa=16, tests=389, bad=0)
Job(d=10, n=(15, 14), r=(6, 8), pair=(0, 1), cut=()) Obs(edges=253, rank=235, s=18, rho=9, cl=0, block=0, active=0, kappa=14, tests=253, bad=0)
Job(d=12, n=(16, 16), r=(5, 11), pair=(0, 1), cut=()) Obs(edges=321, rank=306, s=15, rho=9, cl=0, block=0, active=0, kappa=16, tests=321, bad=0)
1 Counter({'rank or block': 12, 'rank or block or base': 12})
2 Counter({'rank or block': 47, 'rank or block or base': 47})
3 Counter({'rank or block': 70, 'rank or block or base': 70})
4 Counter({'rank or block': 104, 'rank or block or base': 104})
min raws [(25, (12, 7, 6), 10, (1, 2)), (25, (12, 8, 5), 10, (1, 2)), (26, (12, 7, 6, 1), 11, (1, 2)), (26, (12, 8, 5, 1), 11, (1, 2)), (27, (12, 7, 6, 1, 1), 12, (1, 2))]

```
### CMD: `/usr/bin/bash -lc 'cat astra_guillotine_rigidity2.py; python3 --version'`
```
m
        table.append([tag,line(j).strip(),pred,*a])
    print('Jobs',len(jobs),'both fields agree',counts)
    print('Single',single_types,'dimensions',len(single_dims))
    assert set((d,k) for d in range(1,16) for k in range(2,6))<=single_dims
    print('Mismatches in normalized single-edge law:',len(mismatches),mismatches[:10])
    for name,count in sorted(checks.items()): print(name,count)
    if write:
        with (root/'astra_results.csv').open('w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['suite','C input','prediction',*Obs._fields])
            w.writerows(table)
    return data

if __name__=='__main__':
    generate()
    output=subprocess.run([str(root/'astra_r2')],input=''.join(map(line,jobs)),text=True,
                          capture_output=True,check=True,timeout=170)
    compare(output.stdout.splitlines())
Python 3.14.8

```
### CMD: `/usr/bin/bash -lc "python3 - <<'PY'
p='astra_guillotine_rigidity2.py'
s=open(p).read().replace('    # Only used for predictions, after colle`
```
 independent 124
M_b3 independent failures 73
M_b3 independent rank or support failure 70
M_b3 pure 51
M_b3 pure fails 0
M_b3 rank or support failure 70
M_b3 wrong rho 60
M_b3 wrong s 73
M_b3 wrong support 69
M_b4 any failure 106
M_b4 count 127
M_b4 independent 127
M_b4 independent failures 106
M_b4 independent rank or support failure 104
M_b4 pure 21
M_b4 pure fails 0
M_b4 rank or support failure 104
M_b4 wrong rho 93
M_b4 wrong s 106
M_b4 wrong support 104
bent any failure 16
bent count 27
bent independent 27
bent independent failures 16
bent independent rank or support failure 11
bent pure 11
bent pure dependent 0
bent pure fails 0
bent rank or support failure 11
bent wrong rho 11
bent wrong s 16
5e43aff6c1e724c7c7630975ab41a3b86ad44a4933291e6d0695c53d62778288  astra_guillotine_rigidity2.c
2e5c6507fad5f8577814e9aa94265c970182e3dc4e988094cef3dcbcc6645f40  astra_guillotine_rigidity2.py

```
