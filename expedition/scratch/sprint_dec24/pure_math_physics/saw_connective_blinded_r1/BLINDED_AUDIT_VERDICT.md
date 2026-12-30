# Blinded audit verdict: exact SAW upper bounds (r1)

Audit date 2026-12-30. Snapshot `saw_connective_blinded_r1`; its `SHA256SUMS` verified 15/15 before and after the audit.

## Verdict: **FAIL as submitted**, on two of the three record claims, not on the mathematics

| Component | Result |
|---|---|
| Theorems and proofs (§§1–6) | **PASS.** No error found |
| Certificates (5,016,989 rows) | **PASS.** Independently rechecked, all strict |
| Candidate verifier | **PASS.** No false accept found on faulty certificate or JSON input |
| Mutation suite | 161/161 reproduced, but with a real blind spot (F4) |
| Record claim, Kagome 2.56541168 | **N1 stands**, on the searches made here |
| Record claim, simple cubic 4.734266465 | **Refuted.** Must be N0 |
| Record claim, triangular 4.234970235 | **Refuted.** Must be N0 |

All five inequalities are true theorems. The cubic and triangular values are not records. Tighter upper bounds were public on Zenodo from 28 November 2026, 32 days before this report's date, and the survey does not mention them. I re-ran those two bounds from posted source and they certify (§5). The submission becomes acceptable once F1–F3 are fixed. None of those fixes touches a proof or a certificate.

## Findings

| ID | Severity | Finding |
|---|---|---|
| F1 | **CRITICAL** (claim) | **Cubic is not a record.** Hernandez, [10.5281/zenodo.24624179](https://doi.org/10.5281/zenodo.24624179) (2026-11-28), has μ(ℤ³) ≤ 98827533296/20900728509 (4.7284252917 rounded up). Version 2, [10.5281/zenodo.24986341](https://doi.org/10.5281/zenodo.24986341) (2026-12-08), has ≤ 4.7234085521. Both are below 4.734266465 |
| F2 | **CRITICAL** (claim) | **Triangular is not a record.** The same preprints give ≤ 5886719893/1393113961 (4.2255838775 rounded up) and ≤ 4.2169077015. Both are below 4.234970235 |
| F3 | **MAJOR** | **The survey is wrong or stale in several places.** It says "No tighter value located" (triangular) and "no later improvement of the published 4.7387" (cubic). It misses both Hernandez records, McBee 4.73788, Qiu arXiv:2611.31872 (4.73195, as quoted by Hernandez) and several open GitHub claims down to 4.71933. The **method** also needs credit: forgetting-only alternatives, greedy policy iteration and an integer Collatz–Wielandt certificate are what Hernandez v1 describes |
| F4 | MINOR | **The checks are one-sided.** Source faults that *under*-count the left side pass every inequality. Setting the contact weight for c=1 or c=2 to 0 is unsound, yet it passes and leaves the printed output byte-identical. The shipped code is correct; the suite would not notice this regression |
| F5 | MINOR | Rejection paths never exercised by the mutation suite: `unused moves`, `weight count`, `graph size`, `unlisted state`, `memory capacity`, `noncanonical prefix mask`, `spine size`, and an illegal chord in a real policy run. I exercised all of these except `unlisted honeycomb state`; each one rejects |
| F6 | MINOR | The verifier hard-codes the comparison thresholds 4.7387 and 4.251419, so its `PASS` can be misread as "beats the best known". They need updating or relabelling as historical |
| F7 | NOTE | The "tighten" mutations set p=q, a very weak test. Mine set each threshold 10⁻²⁰ below the exact optimum; all are rejected |
| F8 | NOTE | The verifier does not check `SHA256SUMS`, and `PASS` does not state that rows are strict (the test is `>= 0`; strictness is visible only from the printed positive minimum) |
| F9 | NOTE | The constant in D ≤ C+4 is **sharp**, first attained at m=16. The report could say so |
| F10 | NOTE | Survey lower bounds are also stale: triangular 4.124341087, Kagome 2.550092478 (both Hernandez), cubic 4.646973425 ([10.5281/zenodo.25551371](https://doi.org/10.5281/zenodo.25551371)). None affects an upper-bound claim |
| F11 | NOTE | The snapshot contains no Lean. The brief's `pure-lean` scope tag does not describe what was delivered or audited |

## 1. Direct automata (§§1–2): sound

**Visited-site invariant.** Suppose every remembered site has been visited. A transition keeps a subset of those sites and adds the new tip, so the invariant persists. A chord is only a claim that two kept sites are adjacent; it adds no site. The automaton therefore forbids only visited sites and can never block a genuine SAW step. Forgetting admits extra walks, which only raises the bound.

**Distinct walks stay distinct.** Fix, for each raw child word, one symmetry that canonicalizes it. By induction the current physical tip and frame are functions of the earlier move choices. The frame is a bijection from physical to local directions, so the next local direction determines the next physical step. Hence n-step SAWs inject into n-step sequences of *moves*, giving c_n ≤ (Aⁿ1)_∅.

**Ties and parallel moves.** If several symmetries give the same minimal word, any fixed choice works, because the proof uses only that the map is an isometry. The policy acts on indices of the canonical word, which does not depend on which minimizer was chosen, so nothing is dropped twice or mis-indexed. Two directions reaching the same state contribute two terms to the row sum. No stabilizer factor appears, and none is needed.

**Packing.** The test compares two vectors whose coordinates have magnitude at most k−1 ≤ 31 and at most 1, or two path positions. If x+128y+128²z = 0 with |x|,|y|,|z| ≤ 63, then x ≡ 0 mod 128 forces x = 0, then y = 0, then z = 0. All differences compared here have coordinates at most 62, so equality of codes is equality of points for k ≤ 32. The honeycomb table reaches radius k+1 ≤ 33, also inside the range in which the unpacking `divmod(x+64,128)` is exact.

**Collatz–Wielandt.** From qAv ≤ pv and A ≥ 0, induction gives Aⁿv ≤ (p/q)ⁿv. Since 1 ≤ v/min v, Aⁿ1 ≤ (p/q)ⁿ v/min v, so c_n ≤ (max v/min v)(p/q)ⁿ and μ ≤ p/q. Irreducibility is never used; zero rows and transient states are harmless.

**Empirical checks.** Every short SAW was lifted with an explicit physical frame (square n ≤ 8, cubic and triangular n ≤ 5), with no collision among choice sequences. A further 101,241 steps of long random SAWs were followed, 88,228 of them in states that had already forgotten sites. Remembered sites were always visited sites and no legal step was blocked.

The submatrix quotient claim (states with equal target multisets, minimum weight per class) and the Alm overlap argument in §1 are also correct. Neither is needed for the bounds.

## 2. Kagome argument (§§3–5): sound

**Spine decomposition.** Consecutive edges are distinct, so in a simple graph they share exactly one vertex.
- *Run length.* A run of length L at a vertex uses L+1 distinct incident edges, so L ≤ 2.
- *No repeated vertex.* Two separate runs at one vertex would use four distinct edges there, impossible in degree 3.
- *Path property.* At a change of run the common edge contains both vertices, so the spine is a honeycomb path.
- *Edge cases.* m=0 is a finite polynomial (4x+4x²). For m ≥ 1, the walk is recovered from the spine, the run lengths and the final edge. A closed hexagon cannot re-enter u₀ as a new run, by the four-edge argument. The initial edge may be used in either orientation, which costs the factor 2.

**Contacts form a matching.** An internal u_i has neighbours u_{i−1}, u_{i+1} and exactly one other. If u_j is adjacent and nonconsecutive, it *is* that other neighbour, and the edge u_iu_j is the third edge of both. An edge has two endpoints, so no third vertex u_k can share it.

**Detour factor.** Both detours would use the same edge twice, so the pair contributes at most x²+2x³ = (x+x²)²·(1+2x)/(1+x)². Any use of that edge by an endpoint run only removes more walks, so ignoring it is safe.

**D ≤ C+4.** Each detected contact is a true nonconsecutive adjacent pair. A pair is either internal, and counted in C, or it involves u₀ or u_m. Each endpoint has one spine neighbour and hence at most two other contacts, so at most 4 pairs are excluded. The inequality cannot fail by 1 or 2. Exhaustive enumeration through m=18 gives max(D−C) = 0,0,0,0,0,1,1,1,1,2,2,2,3,3,2,3,4,4,3, so 4 is sharp.

**No double counting.** A pair is charged only when its later vertex is appended. The earlier vertex is never revisited and the old tip is excluded. My recount from the geometric definition equals the transfer's D on every honeycomb SAW with m ≤ 18. Also, a contact at stored index i has length-plus-distance i+2, so shortening never removes one. Counting before or after shortening gives the same result here.

**Colour flip.** With colour (x−y) mod 3, the tip d has colour 1, and v ↦ d−v sends colour s to 1−s. It swaps colours 0 and 1, fixes the deleted class 2, and preserves adjacency. In my model (triples with sum 0 or 1) distance is the L1 norm. That agreed with breadth-first search on all 1,396 vertices of the radius-30 ball.

**Moment step.** Hölder gives Z_m^r ≤ c_m^{r−1} Σa^{rD}. With a = p(p+2q)/(p+q)², the test B[p(p+2q)]^r ≤ b(p+q)^{2r} is exactly b/B ≥ a^r. Then ⌈b²/B⌉/B ≥ (b/B)² ≥ a^{2r}: **the rounding is upward, the safe direction**. The slack is so large that even rounding down would remain valid for these numbers.

**Root test.** With y = q(p+q)/p², the strict integer test is exactly y^r (H/J)^{r−1} P/Q < 1. As h < H/J, limsup (y^m Z_m)^{r/m} < 1, so Σ y^m Z_m converges geometrically. Endpoint factors are uniform constants, hence Σ c_n x^n < ∞ at x = q/p, and μ ≤ p/q. The value of the left side is at most 0.999999994849766.

**Honeycomb input (§5).** I checked the vertex identity (2cos(7π/8) = −2cos(π/8), and 2cos(3π/2) = 0), the boundary coefficients, the padding of layer pieces to column crossings, the strictly decreasing widths in the bridge decomposition, and the lower direction 1/B_{T+1} − 1/B_T ≤ c/z. All hold. The upper direction alone proves the Kagome bound. The lower direction is needed only to identify the previous Kagome bound as exactly g(h).

**Numbers in §6.** The bracket of h, both radical residuals and both g(h) comparison integers reproduce exactly.

## 3. Independent recheck

`independent_saw_recheck.py` imports nothing from the candidate and uses only `int` and `Fraction`. It uses different models throughout: cube coordinates, sum-0/1 honeycomb triples with axis words, isometry groups found from Gram matrices (orders 8, 48, 12), and greedy canonical forms tested against the full group minimum.

| System | Rows | Claimed | Tightest ratio from the same vector | Upper decimal | Slack ≥ |
|---|---:|---|---|---:|---:|
| Square | 1,972,673 | 26785876447/10000000000 | 6566638282/2451530117 | 2.678587644697494 | 2.50e-12 |
| Cubic | 759,774 | 946853293/200000000 | 23671332324837/5000000000000 | 4.734266464967400 | 3.26e-11 |
| Triangular | 1,176,560 | 846994047/200000000 | 116786552436/27576711517 | 4.234970234359000 | 6.41e-10 |
| Honeycomb | 553,991 | 748243567/400000000 | 3920013443/2095581501 | 1.870608917443388 | 5.66e-11 |
| Spine, weighted | 553,991 | 18253858122229/10¹³ | 4945950549/2709537083 | 1.825385812222892 | 8e-15 |
| **Kagome μ** (same w, b, r, H/J) | – | 16033823/6250000 | – | 2.565411679140130 | 8.59e-10 |

The certificates are close to optimal for their policies, so no meaningful improvement is hidden in them.

Brute-force counts agree with the known sequences, and c_n ≤ (Aⁿ1)_∅ holds for every n tested. For Kagome I enumerated every walk through n = 11. The decomposition was injective, the per-spine polynomial bound held for every spine, and so did the coefficientwise bound (for example 12208 ≤ 18792 at n=9). The Hölder and tilted-sum inequalities hold exactly for m ≤ 18.

### R4 parity

| Program | `-I -B` | `-I -O -B` | `-I -B -W error` | stdout SHA-256 (all three) |
|---|---|---|---|---|
| `verify_saw_bounds.py` | 0 | 0 | 0 | `cf70fe24bc822d3e08d991082faac0f02a7d00671da67c14862a09943184563e` |
| `mutate_saw_bounds.py` | 0 | 0 | 0 | `6718021cb9a0618da63b04eaf581c9232bedfe3d2c36cc9d95d1cfecb5ce773b` |
| `independent_saw_recheck.py` | 0 | 0 | 0 | `9e58412d1f6896fadc78284dae17e92f080b65be0144a49ded4d2c54c24a8434` |

Entries are exit codes. Every stderr was empty. The first two hashes equal the shipped `verification.txt` and `mutation_audit.txt`. Source SHA-256 of my checker: `d6fc7fc8e34b0ee538326ec25f520c21eea9e5c4f0514ee1d9973439a9173d0b`.

### Full output of the independent checker

```
PARAMETERS
  sha256 bounds.json 22a2dbf22c9314b9e4d3af5853f6c91658de30adab7c888b9987e68df2625b11 bytes 821
SQUARE
  sha256 square.keep b5d34726176e673df0eb6f99c7ab0daea55fefcbdf1d4b20309f43df9158f104 bytes 8494447
  sha256 square.v a2a67825f8f8cc237cca801f6321a2da55d246750195329228c7fd59e34c42aa bytes 11836038
  symmetry group order 8 canonical forms tested 1216
  rows checked 1972673 moves 4400023 chord moves 1364808 prefix-equivalent masks 0 row classes 1635004
  longest state word 19 min weight 1 max weight 10000000000000
  min residual p*v-q*Av = 6145429900 strict True
  claimed    26785876447/10000000000 = 2.678587644700000
  tightest   6566638282/2451530117 row 1657816
            <= 2.678587644697494  claimed-tightest >= 0.000000000002506773
  brute c_n   1 4 12 36 100 284 780 2172 5916 16268 44100
  (A^n 1)_0   1 4 12 36 100 284 780 2172 5916 16268 44100 120292 324932 881500 2374444
  exhaustive physical lift ok through n = 8  random lift (steps, steps with forgotten sites): 25457 19989
CUBIC
  sha256 cubic.keep 85ed7923ad09045c13cfd16e0935af83560839954e7de23913de6b0d9bd1a352 bytes 6079166
  sha256 cubic.v cf876a11e812af3d78d25886bfb0920292b0400a503120db28381142eff642c4 bytes 4558644
  symmetry group order 48 canonical forms tested 4446
  rows checked 759774 moves 3122796 chord moves 1478185 prefix-equivalent masks 0 row classes 677244
  longest state word 13 min weight 1 max weight 10000000000000
  min residual p*v-q*Av = 4734266465000 strict True
  claimed    946853293/200000000 = 4.734266465000000
  tightest   23671332324837/5000000000000 row 0
            <= 4.734266464967400  claimed-tightest >= 0.000000000032600000
  brute c_n   1 6 30 150 726 3534 16926 81390 387966
  (A^n 1)_0   1 6 30 150 726 3534 16926 81390 387966 1853886 8809878 41934150 198842742
  exhaustive physical lift ok through n = 5  random lift (steps, steps with forgotten sites): 47573 43863
TRIANGULAR
  sha256 triangular.keep ec33d06515d41579748a8dacdb022188f3846587c072ae20360692c8fad2feeb bytes 8393277
  sha256 triangular.v c1278e520b7b5e71a70cf4c71514c91e70f64e3bf14a47799634094a9b653d51 bytes 7059360
  symmetry group order 12 canonical forms tested 3522
  rows checked 1176560 moves 4023877 chord moves 2184700 prefix-equivalent masks 0 row classes 975696
  longest state word 13 min weight 1 max weight 10000000000000
  min residual p*v-q*Av = 234970235000 strict True
  claimed    846994047/200000000 = 4.234970235000000
  tightest   116786552436/27576711517 row 1001393
            <= 4.234970234359000  claimed-tightest >= 0.000000000641000885
  brute c_n   1 6 30 138 618 2730 11946 51882 224130
  (A^n 1)_0   1 6 30 138 618 2730 11946 51882 224130 964134 4133166 17668938 75355650
  exhaustive physical lift ok through n = 5  random lift (steps, steps with forgotten sites): 28211 24376
HONEYCOMB / KAGOME SPINE
  L1 = graph distance on ball of 1396 vertices; colour flip ok
  sha256 honeycomb.v eb5ecb53b76861087a941dabbd41c40e96d8bb6cb1c9275287cf4527deeaa041 bytes 3323946
  sha256 kagome.v c00c22e47cfef0278149e6e1ec19ba2fb187d9f388dfbec41e858aef6dbdfc50 bytes 3323946
  rows checked 1107982 (two vectors) moves 913739 contacts 0/1/2 677603 205116 31020 joint row classes 433787
  honeycomb min residual 237270335000 strict True
  kagome    min residual 11105900350000000000000 strict True
  honeycomb claimed  748243567/400000000  tightest 3920013443/2095581501 row 288028
            tightest <= 1.870608917443388
  weighted  claimed  18253858122229/10000000000000  tightest 4945950549/2709537083 row 536702
            tightest <= 1.825385812222892
  brute honeycomb c_n 1 3 6 12 24 48 90 174 336 648 1218 2328 4416 8388 15780 29892 56268
  (A^n 1)_0 to n=32   1 3 6 12 24 48 90 174 336 648 1218 2328 4416 8388 15780 29892 56268 106200 199350 375504 704304 1323996 2479692 4654464 8710212 16328220 30526374 57161568 106794084 199788408 373776420 699360648 1308492060
  spine audit through m = 18 : D matches definition, internal contacts form a matching
  max(D-C) by m       0 0 0 0 0 1 1 1 1 2 2 2 3 3 2 3 4 4 3
  first m with D-C = c: 0:0 1:5 2:9 3:12 4:16
KAGOME
  brute kagome c_n 1 4 12 32 88 240 652 1744 4616 12208 32328 85408
  spines 3414 max m 10 injective lift ok, per-spine polynomial bound ok, equalities 6484
  coefficient bound  1 4 16 48 132 360 984 2664 7104 18792 49728 131664
  h bracket 739103626009/400000000000 < sqrt(2+sqrt2) < 9238795325113/5000000000000 ok
  y^12 h^11 P/Q <= 0.999999994849766 < 1;  a^12 <= 0.374120727737682  b/B = 0.374120728218900
  strictly below g(h): lambda^2/(lambda+1) <= 1.845884200357033
  Hoelder and tilted-sum inequalities ok for m <= 18
  sum_{n<=11} c_n x^n = 25.452807 <= bound partial sum 1835.985921
  tightest mu(Kagome) from same w, b, r, H/J <= 2.565411679140130  claimed-tightest >= 0.000000000859870
TOTAL ROW INEQUALITIES 5016989
COMPARISONS
   cubic 946853293/200000000 < 47387/10000 gap 0.004433535000
   triangular 846994047/200000000 < 4251419/1000000 gap 0.016448765000
   square 26785876447/10000000000 < 535838499/200000000 gap 0.000604850300
   square exceeds Tomar 105432502045487/39656386815908 (N0); honeycomb bound exceeds h (sanity)
ALL INDEPENDENT CHECKS PASSED
```

## 4. Candidate code audit

I read every line of both programs. Exact lengths, trailing bytes, truncated masks, a dropped tip, out-of-range bits, illegal chords, zero weights, capacity, unlisted or missing states, move counts, and JSON float, bool, string, duplicate, extra-field and trailing-data faults are all rejected. Duplicate vertices cannot be expressed, because a mask is a strictly increasing index set over distinct sites and the new tip is tested against all of them. I found no crafted `.keep` or `.v` that yields a false bound.

I ran 48 extra cases. Ten did not behave as first labelled, and I classified each:

| Case | Meaning |
|---|---|
| k=29 on the spine; contacts counted after shortening | Equivalent to the shipped rule (parity; and i+2 ≤ k) |
| Floor instead of ceiling; weight b for c=2; contacts capped at 1 | Still sound for these numbers |
| **Weight 0 for c=1; weight 0 for c=2** | **Unsound, accepted, output identical (F4)** |
| Two contacts reported for one; old tip counted; `total =` for `total +=` | Unsound and accepted by the inequalities, but the printed statistics change, so comparison with `verification.txt` catches them |

```
ok   keep trailing byte                         reject ValueError: unused moves
ok   keep last byte cut                         reject ValueError: short mask
ok   v trailing byte                            reject ValueError: weight count
ok   v extra whole weight                       reject ValueError: weight count
ok   v extra weight + states+1                  reject ValueError: graph size
ok   v cut + states-1                           reject ValueError: unlisted state
ok   v zero in last entry                       reject ValueError: nonpositive weight
ok   edges+1                                    reject ValueError: graph size
ok   k-1 (capacity)                             reject ValueError: memory capacity
ok   last weight halved upstream                reject ValueError: Collatz-Wielandt
ok   honeycomb v trailing                       reject ValueError: weight count
ok   spine k-1                                  reject ValueError: Collatz-Wielandt
ODD  spine k+1                                  accept 
ok   spine edges+1                              reject ValueError: spine size
ok   json float                                 reject ValueError: noninteger input
ok   json bool                                  reject ValueError: positive integers
ok   json string                                reject ValueError: positive integers
ok   json duplicate                             reject ValueError: duplicate key
ok   json extra field                           reject ValueError: parameter list
ok   json k=33                                  reject ValueError: packing radius
ok   json trailing                              reject JSONDecodeError: Extra data: line 46 column 1 (char 821)
ok   json p negative                            reject ValueError: positive integers
ODD  src floor instead of ceil b^2/B            accept 
ODD  src factor[2]=b                            accept 
ODD  src factor[2]=0                            accept 
ODD  src factor[1]=0                            accept 
ODD  src contacts capped at 1                   accept 
ODD  src contacts + 1 (overcount)               accept 
ODD  src old tip counted as contact             accept 
ODD  src contacts after shortening              accept 
ok   src retention off by one                   reject ValueError: Collatz-Wielandt
ok   src kagome test uses v for w               reject ValueError: Collatz-Wielandt
ok   src first-map canonical                    reject ValueError: Collatz-Wielandt
ODD  src drop last total term                   accept 
ok   src chord symbol reversed                  reject ValueError: Collatz-Wielandt
ok   tight exact ratio triangular               accept 
ok   tight ratio - 1e-20 triangular             reject ValueError: Collatz-Wielandt
ok   tight exact ratio cubic                    accept 
ok   tight ratio - 1e-20 cubic                  reject ValueError: Collatz-Wielandt
ok   tight exact ratio square                   accept 
ok   tight ratio - 1e-20 square                 reject ValueError: Collatz-Wielandt
ok   tight exact ratio honeycomb+weighted       accept 
ok   tight - 1e-20 honeycomb                    reject ValueError: Collatz-Wielandt
ok   tight - 1e-20 weighted                     reject ValueError: Collatz-Wielandt
ok   policy mask fault: chord                   reject ValueError: nonadjacent shortcut
ok   policy mask fault: tip                     reject ValueError: site mask
ok   policy mask fault: range                   reject ValueError: site mask
ok   policy mask fault: prefix                  reject ValueError: noncanonical prefix mask
cases 48 unexpected 10
```

```
src floor instead of ceil b^2/B      (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
src factor[2]=b                      (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
src factor[2]=0                      (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
src factor[1]=0                      (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
src contacts capped at 1             (433787, [677603, 236136, 0], 237270335000, 11105900350000000000000) output differs
src contacts + 1 (overcount)         (433787, [677603, 0, 236136], 237270335000, 11105900350000000000000) output differs
src old tip counted as contact       (433787, [309373, 527181, 77185], 237270335000, 11105900350000000000000) output differs
src contacts after shortening        (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
src retention off by one             rejected Collatz-Wielandt 
src kagome test uses v for w         rejected Collatz-Wielandt 
src first-map canonical              rejected Collatz-Wielandt 
src drop last total term             (975696, 2184700, 3040711880000) output differs
src chord symbol reversed            rejected Collatz-Wielandt 
spine k+1                            (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000) SAME OUTPUT
```

## 5. Prior art

**Confirmed from the papers' own text:** Pönitz–Tittmann 4.7387 at k=14; Clisby–Liang–Slade §7.2 calling the 4.7114 claim erroneous (the correct value by that method is 4.7626) and retaining 4.7387; Guttmann–Parviainen–Rechnitzer Theorem 8 with 2.5674465… for vertex SAWs on Kagome; Duminil-Copin–Smirnov Theorem 1; Tomar 105432502045487/39656386815908.

**Not confirmed at source:** Alm's 4.251419. The article is paywalled and the archived manuscript did not download. Hernandez v2 quotes the same number from the preprint of Alm's paper.

### Cubic and triangular: reproduced refutation

The competing bounds are unrefereed, so I did not take them on trust. I read Hernandez's second implementation (`auto_c.c`). Its transitions store only visited sites, forbid only stored sites, and finish with an exact 128-bit integer row check, so the same argument as in section 1 makes its bounds valid. I compiled and ran it:

```
mine lattice Z^3 k 16 policy 3 states 12994574 transitions 53163331 build 51.9s
a_n(plain): 6 30 150 726 3534 16926 81390 387966 1853886 8809878 41934150 198842742 943974510 4468911678 21175146054 100121875974
round 0 iters 74 lam 4.731908554500 switched 25959643
round 1 iters 79 lam 4.728806127841 switched 4796974
round 2 iters 67 lam 4.728434069067 switched 968691
round 3 iters 63 lam 4.728425377885 switched 134982
round 4 iters 51 lam 4.728425293380 switched 26314
round 5 iters 51 lam 4.728425291723 switched 7757
round 6 iters 51 lam 4.728425291619 switched 2713
round 7 iters 51 lam 4.728425291611 switched 1105
round 8 iters 51 lam 4.728425291611 switched 484
round 9 iters 51 lam 4.728425291610 switched 136
round 10 iters 51 lam 4.728425291610 switched 12
round 11 iters 51 lam 4.728425291610 switched 1
round 12 iters 51 lam 4.728425291610 switched 0
reachable 12994574
a_n(final): 6 30 150 726 3534 16926 81390 387966 1853886 8809878 41934150 198842742 943974510 4468911678 21175146342 100122052470
refine passes 1
float_lam 4.728425291610
certified mu <= 98827533296/20900728509 = 4.7284252917 (rounded up)
claim 98827533296/20900728509: refine passes 1; rows violating My <= claim*y: 0 -> CERTIFIED (exact, our automaton, our y)
cpu 424.8s
exit 0
```

```
mine lattice tri0 k 16 policy 3 states 16333113 transitions 55613818 build 87.6s
a_n(plain): 6 30 138 618 2730 11946 51882 224130 964134 4133166 17668938 75355206 320734686 1362791250 5781765582 24497330322
round 0 iters 84 lam 4.240790616369 switched 26760582
round 1 iters 99 lam 4.227709523773 switched 11243354
round 2 iters 79 lam 4.225710331031 switched 3384463
round 3 iters 73 lam 4.225587530890 switched 606416
round 4 iters 62 lam 4.225583946777 switched 80149
round 5 iters 55 lam 4.225583877596 switched 8937
round 6 iters 51 lam 4.225583876789 switched 1120
round 7 iters 51 lam 4.225583876778 switched 97
round 8 iters 51 lam 4.225583876777 switched 5
round 9 iters 51 lam 4.225583876777 switched 0
reachable 16333113
a_n(final): 6 30 138 618 2730 11946 51882 224130 964134 4133166 17668938 75355206 320739306 1362958854 5784048342 24519169362
refine passes 4
float_lam 4.225583876777
certified mu <= 5886719893/1393113961 = 4.2255838775 (rounded up)
claim 5886719893/1393113961: refine passes 1; rows violating My <= claim*y: 0 -> CERTIFIED (exact, our automaton, our y)
cpu 461.2s
exit 0
```

This used their code after review, not a checker of my own. I did not reproduce the k=18 values (4.7234085521 and 4.2169077015); they need about 230 million states each and are not needed for the conclusion.

Other public cubic claims, which I did not verify: McBee 4.73788 (2026-12-25), and open pull requests to `lefttosolve2/open-math-agents` at 4.72999248 (#219760), 4.7266912 (#245697), 4.71947 (#390775) and 4.71933 (#406271, 2026-12-29).

At equal memory k=14, this submission's policies are better than Hernandez's: 4.734266 against 4.734858 on cubic, and 4.234970 against 4.236749 on triangular. That is a legitimate, modest point to make in place of the record claim.

### Kagome

I found no upper bound below g(h) = 2.5674465…. Hernandez v2 (8 December 2026) uses g(h) as its Kagome upper bound in Table 2, and Remark 8 says that value is well below what its automaton reaches. Searches of Zenodo, arXiv, GitHub and the web through 30 December found nothing tighter. **N1 is justified as "best located"; N2 is not.** A search cannot exclude an unindexed posting.

## 6. Required changes before publication

1. Change cubic and triangular from N1 to **N0**, and rewrite the title claim, results table and opening paragraph to claim **one** improvement, Kagome.
2. Cite Hernandez v1 and v2, McBee and Qiu, and list the open GitHub claims as unverified. Credit Hernandez for the shared method.
3. Remove "No tighter value located" and "no later improvement of the published 4.7387". Refresh the lower bounds (F10).
4. Update or relabel the hard-coded thresholds in `validate()` (F6).

Recommended hardenings:

5. Check the contact weights against their definition at the point of use: `factor[c]*(p+q)**(2*r*c) >= B*(p*(p+2*q))**(r*c)` for c = 0, 1, 2. This kills both F4 survivors.
6. Add known-answer checks for (Aⁿ1)_∅ and weighted path sums, so that under-counting faults are caught.
7. Add the untested rejection paths of F5 to the mutation suite, and tighten thresholds to just below the exact optimum (F7).
8. Say that D ≤ C+4 is sharp, and print whether all rows are strict.

## Files

`independent_saw_recheck.py`, `run_parity.sh`, `run_candidate.sh`, `adversarial_candidate_tests.py`, `survivors_vs_output.py`, `build_verdict.py`, and `logs/`.
