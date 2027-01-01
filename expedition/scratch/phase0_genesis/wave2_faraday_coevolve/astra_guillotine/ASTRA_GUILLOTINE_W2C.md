# ASTRA · Neon Wave 2C — exact referee report

| Anomaly | Verdict | Novelty | Scope |
|---|---|---|---|
| W2C-1 | `SURVIVED_SHIP_MATH0` | N2 | Every finite tie-free skew graph locks to `++-++---`. |
| W2C-2, d = 3 | `SURVIVED_REFINED` | N2 | Four generic periods, nine least periods overall. |
| W2C-2, odd d ≥ 5 | `SURVIVED_REFINED` | N2 | Every orbit returns. Divisibility and matrix identity hold generically. |
| W2C-3, lags 1 and 2 | `SURVIVED_SHIP_MATH0` | N1 | All real triples become integral, including ties. |

N2 marks a candidate new mechanism and N1 a structural refinement of median cancellation. These are provisional judgments of novelty.

## W2C-1 · Spin block first, edge block second
For skew real weights $B$, assume no signed row sum vanishes. Compute all $y=\mathrm{sgn}(Bx)$ from old spins, then negate precisely the edges joining two new negatives to obtain $C$.
Row by row, $(C\mathbf1,Cy)$ equals $(B\mathbf1,By)$ with entries exchanged where $y_i<0$. Thus $L=\|Bx\|_1+\|B\mathbf1\|_1$ gains $\|By\|_1+x^TBy\ge0$ by skew symmetry.
Finite state forces eventual equality, so $\mathrm{sgn}(By)=-x$. At each vertex $(x,y,u)$ with $u=\mathrm{sgn}(B\mathbf1)$ advances to $(y,-x,u)$ for $y>0$, otherwise $(y,u,-x)$.
This single 8-cycle gives the stated waveform up to phase. Joint negative counts by lag are $4,2,1,2,2,2,1,2$. Full period is 16 iff some edge has phase gap $\pm2\bmod8$, otherwise 8.
Census totals were 68,744 unweighted and 36 weighted. Outside scope, the circulant with first row $(0,2,-1)$ fixes all plus. In-place vertex updates on $B_{12}=-B_{21}=1$ from $(+,-)$ settle to period 2.

## W2C-2 · Tribonacci branch and odd-order proof
Use $x_{t+1}=s(x_t)\sum_{j=0}^{d-1}(-1)^jx_{t-j}$, with $s=+1$ only for positive input and $-1$ at zero. Let $n=d+1$ be even, $d\ge3$.
Prepend the alternating sum to the oldest-to-newest history, giving slots $a_0,\ldots,a_{n-1}$ of zero alternating sum. A positive last slot rotates left. Otherwise rotate after replacing $(a_0,a_1)$ by $(-a_0,a_1-2a_0)$.
Positive lists merely rotate. Else solve cyclically $z_i=a_i-2\max(z_{i-1},0)$. Any nonpositive slot forces $z_i\le0$, so starting just after it determines the unique solution.
When the last slot is nonpositive, $z_0=a_0$. The replacement negates only $z_0$ before rotation, since the correction to $a_1$ preserves $z_1$. This holds also at equality.
Hence magnitudes rotate and only signs change. The move is invertible since the old last slot survives. At most $n2^n$ states occur, so **100% of real inputs have transient zero** and $P\le n2^n$.
Generically magnitudes have full spatial period, forcing $n\mid P$. On any open itinerary of common return the linear product fixes an open set, hence $M_w=I_d$.
For enumeration, encode zero heights, comparisons of $|z_i|$ with $2|z_{i-1}|$, and sign bits. Equality takes the nonpositive branch. Enumerate balanced masks up to rotation and include shorter spatial periods for exceptional returns.

At $d=3$, split the 26 nonzero signed coordinate strata by the current first matrix row into negative, zero and positive parts. Stop when the product fixes every generator. Intersect with earlier fixed spaces at proper divisors.
**106 open cones** give $1,9,44,52$ rotations at returns $4,36,44,52$, all with identity product. The **296 boundary cells** comprise 200 faces and 96 rays. Counts and certified spherical shares appear below.
Inside the cones one positive constant ray has $P=1$ and nine rays have $P=9$. The origin is fixed. The complete spectrum is $1,4,9,16,24,28,36,44,52$.
Universal least-period divisibility and identity are `FALSIFIED_COUNTEREXAMPLE`. In newest-first order $(-1,-1,-1)$ has no zero, $P=9$ and $M_w=A_+\ne I$. The wall seed $(0,-1,-1)$ has $P=16$ and $M_w\ne I$.
At $d=5,7$ the full spectra have 31 and 95 periods. Maxima 366 and 2008 occur at $(-31,-15,-7,-3,-1)$ and $(-63,-31,-15,-7,-3,-1,-1)$. Counts for $d=9,11$ below are generic only.

## W2C-3 · Two returns erase fractional parts
Append $c-\mathrm{med}(a,b,c)+\mathrm{sgn}(c-x_{t-k})$ to oldest-first $(a,b,c)$, with $\mathrm{sgn}(0)=0$. Write $S(u,x)=(u,u+x-1,x)$ for $u,x>1$.
Split homogeneous $(a,b,c,1)$ by pairwise comparisons including equalities and the entry test $a\le b<c,\ b>1$ or its sign reversal. Each branch reaches zero or $\pm S$ within 8 steps for lag 1 and 14 for lag 2 (191 and 211 cells, respectively).
On $S$, while $u>x$, three steps reverse sign and replace $(u,x)$ by $(u-x+1,x+2)$. After $j$ repetitions the pair is $(u-j(x+j-2),x+2j)$, so $j\le\lceil\sqrt u\rceil$.
Using the resulting $u\le x$, put $b=\mathbf1_{x>u}$. Direct substitution gives lag 1 return $S(x+3,2)$ in 7 more steps and lag 2 return $-S(x+1-b,2+b)$ in 4. Carry the incoming overall sign through both formulas.
The first return makes the second parameter integral, the second makes both integral. Thereafter $u'\le5+2\lceil\sqrt u\rceil$ and $x\in\{2,\ldots,1+k\}$. This contracts geometrically above 16, giving total time $O(1+\sqrt{\|v_0\|_\infty})$.
Checking $2\le u\le16$ leaves zero and exactly these cycles up to rotation. Lag 1 has $\pm S(9,2)$ of period 13 and one period-32 cycle through $S(11,2)$. Lag 2 has the odd pair $\pm S(5,3)$ and exceptional pair $\pm S(5,2)$ of period 7.
The latter requires section entry at $(5,2)$ or $(4,4)$, a null set by the affine cell tests. Cube counts below cover all 15,625 starts in $[-12,12]^3\cap\mathbb Z^3$ per lag.

## R4 receipt · Python 3.14.8
Run `python3 FLAGS verify_w2c_guillotine.py` with `-I -B`, `-I -O -B`, `-I -B -W error`. All exited 0 with empty stderr and byte-identical stdout (22 lines, 2,132 bytes). Zero floats, true divisions or bare asserts.
Only the first mode was repeated for this report. The archived three-mode receipt matches. Append `--cones` for generators, products and earlier fixed loci.

```text
ff7481e3874425bf6e869736b6b02898aaa474da853ff49ee1586a36827997c8  verify_w2c_guillotine.py
f4002640184df51f3c86ba27660899337ca186ed0fe6acc810616585ab962a5f  stdout
```

### Exact stdout
```text
W2C-1 unweighted [(8, 67304), (16, 1440)] weighted [(8, 25), (16, 11)] controls asymmetric/directed=1 ties/in-place=2 old=4 ordered-mask3=6
W2C-2 d=3 4 ++++ rotations 1 floor(ppm) 97956
W2C-2 d=3 36 +++---++-+++---++-+++---++-+++---++- rotations 9 floor(ppm) 171692
W2C-2 d=3 44 +++--++-+++----++-+++---++-+++---++-+++---+- rotations 44 floor(ppm) 530719
W2C-2 d=3 52 +++--++-+++----++-+++---++-+++---+-+++--++-+++----+- rotations 52 floor(ppm) 199630
W2C-2 cells by (dimension,return) [((1, 16), 16), ((1, 28), 28), ((1, 52), 52), ((2, 24), 24), ((2, 28), 28), ((2, 44), 44), ((2, 52), 104), ((3, 4), 1), ((3, 36), 9), ((3, 44), 44), ((3, 52), 52)] shorter rays 1xP1 9xP9
W2C-2 d 3 generic count/max (4, 52) [4, 36, 44, 52]
  additional periods [1, 9, 16, 24, 28]
  witness (-1, -1, -1) P 9 zero False nonidentity
  witness (0, -1, -1) P 16 zero True nonidentity
W2C-2 d 5 generic count/max (16, 366) [6, 30, 42, 72, 90, 96, 108, 120, 138, 144, 186, 192, 204, 222, 306, 366]
  additional periods [1, 3, 12, 15, 18, 24, 36, 45, 46, 48, 69, 93, 126, 162, 174]
  witness (-1, -1, -1, -1, -1) P 46 zero False nonidentity
  witness (0, -1, -1, -1, -1) P 48 zero True nonidentity
W2C-2 d 7 generic count/max (63, 2008) [8, 56, 72, 80, 88, 128, 144, 152, 160, 192, 208, 240, 248, 256, 272, 296, 304, 320, 336, 368, 384, 392, 400, 408, 416, 424, 496, 520, 552, 560, 584, 640, 648, 672, 688, 696, 720, 736, 760, 784, 800, 832, 872, 944, 960, 976, 984, 1016, 1032, 1080, 1104, 1128, 1200, 1216, 1264, 1344, 1416, 1456, 1512, 1528, 1744, 1928, 2008]
  additional periods [1, 4, 16, 20, 24, 32, 40, 48, 64, 84, 92, 96, 112, 120, 129, 168, 176, 184, 212, 232, 276, 280, 292, 352, 464, 488, 504, 516, 564, 704, 912, 952]
  witness (-1, -1, -1, -1, -1, -1, -1) P 129 zero False nonidentity
  witness (0, -1, -1, -1, -1, -1, -1) P 256 zero True nonidentity
W2C-2 d 9 generic count/max (251, 10190) 
W2C-2 d 11 generic count/max (943, 47808) 
W2C-3 k 1 entry (cells,zero,max steps) (191, 3, 8) cube [('13', 12166), ('32', 3434), ('zero', 25)]
W2C-3 k 2 entry (cells,zero,max steps) (211, 1, 14) cube [('extra7', 282), ('odd7', 15342), ('zero', 1)]
```
