# Rescue Notes from astra_faraday_w3_comb_geom.log

## Agent Messages
I’ll check the workspace, then run the three sweeps under a shared CPU budget. I’ll keep only findings that survive exact checks and have a clear mathematical mechanism.

---
The actor sweep has a promising threshold at four vertices with identical rows and columns. I’m checking where that rule first fails. For signed graphs, I’ll use relabeling and sign switching to cover every labeled case through seven vertices without repeating billions of equivalent Smith calculations.

---
The signed-graph sweep found a pattern worth testing beyond order seven. At ternary rank at most four, 5-torsion appears to depend on whether half the triangles are negative, with one exception on eight vertices. I’ll check the full classification using two finite families that cover graphs of every order.

---
The all-orders signed-graph check passed on 66,560 subsets. I also found a published version of the size-13 bound behind a tournament lead, so I’m leaving that one out of the three findings. I’ll now cross-check the counts and run the standalone files together.

---
`verify_all.sh` passed in 24.99 CPU seconds, including compilation, with about 56 MiB peak memory. I’m finishing the report with the proof sketches, counterexamples, and a clear distinction between direct checks and counts recovered by symmetry.

---

## Last 4 Command Outputs
### CMD: `/usr/bin/bash -lc "d=/tmp/comb_geom.aFF2WviqWU; python3 - <<'PY'
from pathlib import Path
p=Path(\"miracle_w3a_actors.py\")
s=p.read_text().`
```
856 9856 188 4279 11765 2492 CPU 0.5205
    14.440 user + 0.025 system seconds

== C | ternary forms ==
Smith exponents {1: 11357, 2: 720, 3: 45920, 5: 252, 6: 7464, 9: 199, 12: 180, 15: 252, 18: 216} 5-torsion by size {4: 180, 5: 72, 6: 180, 8: 72}
    4.103 user + 0.004 system seconds

== C | discarded order bound ==
p=3 max=13 count=24240
p=5 max=10 count=43200
p=7 max=10 count=85120
p=11 max=12 count=1008
p=13 max=8 count=50400
p=17 max=9 count=6720
p=19 max=8 count=30240
p=23 max=8 count=20160
p=29 max=7 count=32768
p=31 max=8 count=2520
p=37 max=7 count=32768
p=41 max=7 count=32768
p=43 max=7 count=32768
p=47 max=7 count=32768
Compatible sets = 5838488
C13 invertible six-sets mod 3 = 1313
    0.052 user + 0.000 system seconds

All checks passed.
exit 0 cpu 24.987525 maxrss KiB 56932

```
### CMD: `/usr/bin/bash -lc 'd=/tmp/comb_geom.aFF2WviqWU; cat > "$d/independent.py" <<'"'PY'
from collections import Counter
from itertools import pro`
```
all nonidentity full maps [0, 4, 112, 7520] 0.693584233
independent rank checks 16 Counter({8: 72}) 3.036695014
independent rank checks 10 Counter({4: 180, 6: 180, 5: 72}) 3.062531861

real	0m3.781s
user	0m3.767s
sys	0m0.003s

```
### CMD: `/usr/bin/bash -lc 'd=/tmp/comb_geom.aFF2WviqWU; cat "$d/independent.py"; wc -l "$d/independent.py"; date -u'`
```
i]
U=list(product(range(3),repeat=2))
H=[[0]+[1]*9]+[[1]+[(0,1,-1)[((x-u)**2+(y-v)**2)%3] for u,v in U] for x,y in U]
for A in (G,H):
    assert all(sum(x*y for x,y in zip(r,s))==9*(i==j) for i,r in enumerate(A) for j,s in enumerate(A))
    assert rank(A,range(len(A)),3)==4
    f=Counter()
    for n in range(4,len(A)+1):
        for S in combinations(range(len(A)),n):
            # Every minor is at most 3^16 by the row norm, hence the large prime gives Q-rank.
            diff=rank(A,S,2147483647)-rank(A,S,5)
            if diff:
                assert diff==1
                f[n]+=1
    print('independent rank checks',len(A),f,process_time()-t,flush=True)
    assert f==({8:72} if len(A)==16 else {4:180,5:72,6:180})
48 /tmp/comb_geom.aFF2WviqWU/independent.py
Fri Jan  1 07:15:52 UTC 2027

```
### CMD: `/usr/bin/bash -lc "d=/tmp/comb_geom.aFF2WviqWU; sed -e 's/range(4,len(A)+1)/range(len(A)+1)/' -e '1i\"\"\"Independent permutation counts and`
```
+ 0.005 system seconds

== C | discarded order bound ==
p=3 max=13 count=24240
p=5 max=10 count=43200
p=7 max=10 count=85120
p=11 max=12 count=1008
p=13 max=8 count=50400
p=17 max=9 count=6720
p=19 max=8 count=30240
p=23 max=8 count=20160
p=29 max=7 count=32768
p=31 max=8 count=2520
p=37 max=7 count=32768
p=41 max=7 count=32768
p=43 max=7 count=32768
p=47 max=7 count=32768
Compatible sets = 5838488
C13 invertible six-sets mod 3 = 1313
    0.050 user + 0.000 system seconds

== A + C | independent checks ==
all nonidentity full maps [0, 4, 112, 7520] 0.575766638
independent rank checks 16 Counter({8: 72}) 2.766953042
independent rank checks 10 Counter({4: 180, 6: 180, 5: 72}) 2.793567459
    3.382 user + 0.001 system seconds

All checks passed.
exit 0 cpu 28.849491999999998 maxrss KiB 56128

```
