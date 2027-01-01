# Faraday Pilot 0A • Three empirical questions from exact sweeps

**Verdict — `PROMISING_SIGNAL`**

The strongest lead is a signed nonlinear flow. Every one of 2,078,984 validation inputs returned to a rotated copy of a recurrent state after a short block of steps. A second lead is the unique worst initial word of a ternary ring. A third is an equality of entire sets of transitions for two binary rules with very different recurrent state counts. The best matrix pattern failed an explicit dependence check.

No literature, theorem matching, or web search was used. Whether anyone has observed these patterns before remains unknown. The filters and follow-up questions were developed during exploration. The reported hit rates describe these finite searches. They do not give statistical significance or a guarantee of novelty.

## Search budget and replay

| Production executable | Search coverage | CPU seconds |
|---|---|---:|
| [faraday_dynamics.c](faraday_dynamics.c) | 18,195 ternary representatives, 99,225 graph evaluations including extensions and perturbations, 1,782,684,693 state visits | 11.984511 |
| [faraday_density.c](faraday_density.c) | All 4,294,967,296 binary five-input tables covered by rank pruning, 673,246,175 necklace comparisons | 32.200223 |
| [faraday_algebra.c](faraday_algebra.c) | 1,048,576 sign tuples, 9,437,184 primary matrices, 9,463,464 three-way rank checks including controls | 18.487199 |
| [faraday_signed_flow.c](faraday_signed_flow.c) | 777,120 tuples, 4,662,720 tuple-size pairs, 4,702,277 screening trajectories plus validation | 2.808187 |
| **Sum of process CPU times** | **Four production sweeps** | **65.480120** |

Times use process clocks. The table excludes compilation, development probes, separate audits, and replays. The sections below report additional measured costs. All production selections used integers, rational numerators or finite fields. Timings are the only floating-point measurements.

Run `./verify.sh` for the three standalone checks. Run `./run_all.sh` for a fresh parallel build with GCC -O3 and a full replay in a new directory. Python requires only its standard library. The scripts compare actual states, without hashes. [Verification log](verification.log) and [full replay log](replay.log) accompany the sources. A clean parallel replay including compilation and all audits finished in 46.799 seconds of wall time, using 99.105 user and 0.635 system CPU seconds. All 18 output files [matched](comparison.log) after removing CPU timings, including a byte-for-byte match of the uncompressed binary-rule ledger.

| Rank | Standalone script | Lines | Exit | What it verifies |
|---|---|---:|---:|---|
| 1 | [miracle_1.py](miracle_1.py) | 49 | 0 | Independently recovers cycles and the rotation test on 9,828 ternary grid inputs plus perturbations |
| 2 | [miracle_2.c](miracle_2.c) | 53 | 0 | Peels all 21,523,320 states across lengths 4–15, checks the unique extremizer and complete cycle statistics |
| 3 | [miracle_3.c](miracle_3.c) | 57 | 0 | Checks conservation, active edge equality and period restrictions on 67,108,832 rule-state pairs at lengths 4–24 |

## 1 · Territory C — Two possible rotations after a short block of nonlinear steps

**PROMISING_SIGNAL.** Boundedness and eventual rational cycles have an elementary explanation. The short, tightly constrained block length and its two possible rotations remain unexplained in this experiment. This is an empirical question with no novelty claim.

### What was measured

All indices wrap modulo d. Let l, v, r, s be the entries at i−1, i, i+1, i+2. The flux and synchronous update were

    u_i = a v + b l + c r + e s + f h(l,v,r) + g h(v,r,s)
    x'_i = x_i + u_{i+1} − u_i.

The positive part of w is written w₊. The ten h functions, in order from mode 0, were |l|, |v−l|, |v+l|, (v−l)₊, (v+l)₊, l₊, (v+2l)₊, (2v−l)₊, (v−r−l)₊, (v−2r+l)₊. The grid used a,b,c,f,g in −3…3 and e in −2…2, excluding (f,g)=(0,0). The linear kernel has stencil (−b, 1+b−a, a−c, c−e, e) on offsets −1…3. It sums to one. After wrapping we required a negative entry at every scale. Counts refer to parameter tuples, which can encode equivalent maps.

* The initial exploratory pass in `C_probe.c` used 71,808 tuples on a smaller grid, early rejection from d=8 down to 3 and at most eight starts with denominator 5. Its 71,969 tuple-dimension pairs covered 73,326 trajectories and 656,499 attempted updates. Its seven informal leads in `C_probe.log` took 0.0305 CPU seconds. All are mode 3. KILLED_TRIVIAL applies to (0,−1,0,0,−1,−1), (1,0,0,0,1,1), (1,0,1,0,−1,−1) because the linear part is a permutation and fails the signed-kernel requirement. The other four reappear in the primary log as two period rejections and two flags. The period filter and subsequent rotation hypothesis were developed after this first look.
* The primary run in `faraday_signed_flow.c` tested 777,120 tuples × six dimensions 3…8 = 4,662,720 tuple-dimension pairs. Per pair, it tried up to 12 rational starts, stopping that dimension at the first failed trajectory. Start k=0…10 uses denominator 97, numerators (83i²+311k²+137ik+59 mod 503)−251 for i=1…d−1 and the residual at site 0. The final start takes one numerator unit from site 1 to site 0 of start 0. Exact full-state repeats within a 512-update cycle search were required. All counts are in `C_results.log`. Of 4,702,277 trajectories and 34,480,969 attempted updates, 4,653,649 crossed the absolute numerator cap 10,000,000, 6,099 timed out and 42,529 returned. Crossing the cap is a rejection, without any inference of divergence. Integer intermediates at this cap are below 710,000,001 in magnitude, and squared norms use 64 bits.
* The search took 1.217603 CPU seconds and the full primary run including grid and random validation took 2.808187 CPU seconds. An independent Python replay of all 17 all-pass tuples took 0.372613429 CPU seconds, logged in `C_audit.log`. A separate undefined-behavior sanitizer replay of the C run returned identical results apart from timing in 3.937783 CPU seconds. CPU figures count the specified executions, excluding compilation and exploratory debugging.
* Seventeen tuples returned for all 72 starts. Two failed the proposed scale test p/gcd(p,d) ≤ floor(d/2) for least period p. Of 15 passing that test, 13 are KILLED_TRIVIAL. Their recurrent transitions merely permuted the observed coordinates, checked by comparing sorted values in the independent exact replay, and eleven shared a single shift across the entire test set. `C_results.log` and `C_audit.log` record all 17 tuples individually. Two flags showed changing squared norm on recurrent trajectories at five scales, exceeding the detector threshold of four. The flags represent one effect.

### Definition and validation

The mode-3 tuple (1,−1,1,0,−1,−1) produces

    (Mx)_i = l − v + s
    (Tx)_i = (Mx)_i + (v−l)₊ − (s−r)₊ = min(r,s) + (l−v)₊.

Write R for the right shift, (Rx)_i=x_{i−1}. The second flag, mode 3 with (0,−1,1,0,−1,−1), is S=R⁻¹JTJ where (Jx)_i=−x_{−i}. J reverses the sign of total mass. The identity acts on unrestricted vectors and one can add a constant vector to restore total mass. T commutes with shifts and with addition of constants. The conjugacy interchanges the two rotations below, so S counts as a duplicate.

For every tested start x the search found an iterate y=T^u x and an integer k satisfying

    ceil(d/3) ≤ k ≤ floor(d/2)
    T^k y = R^k y   (A)    or    T^k y = R^(−2k) y   (B).

Either relation certifies an exact return after k d/gcd(j,d) steps for the indicated shift j. Thus the actual period divides this number. Rotation is checked by full vector comparison. A and B counts use the first witness by end time, then increasing k, preferring A at ties. Some starts admit both. The reported u is a witness time and need not be minimal.

For every word v in {0,…,5}^d the input was x_i=v_i+(1−sum(v))/d. These 2,015,496 words allow duplicates after centering. Each row gives exact full-state periods by explicit comparison from the witness, the number changing squared norm between y and Ty, and the largest observed witness u.

| d | words | A | B | largest u | changed norm | period → count |
|---|---:|---:|---:|---:|---:|---|
|3|216|216|0|3|0|1 → 6, 3 → 210|
|4|1,296|680|616|6|740|1 → 6, 2 → 662, 4 → 628|
|5|7,776|7,601|175|9|5,110|1 → 6, 5 → 2,475, 10 → 5,295|
|6|46,656|46,656|0|22|3,114|1 → 6, 2 → 42, 3 → 4,326, 6 → 42,282|
|7|279,936|158,675|121,261|15|226,156|1 → 6, 7 → 30,478, 21 → 249,452|
|8|1,679,616|1,603,452|76,164|34|1,200,716|1 → 6, 2 → 19,790, 4 → 59,764, 8 → 248,280, 24 → 1,351,776|

An additional 1,024 starts per dimension for every d=3…64 used denominator 97, pseudorandom numerators in [−10⁶,10⁶] at sites 1…d−1 and site 0 chosen for total mass one. The source fixes the generator and seed. All 63,488 starts returned under the same rule within the 2²⁴ step cap. The largest u was 264,212 at d=21. An initial 4,096-step cutoff missed some of these long transients. `C_results.log` reports certified return lengths on these samples, which may exceed the least periods.

### Triviality and perturbation checks

**KILLED_TRIVIAL** applies to boundedness alone. The minimum cannot decrease, and fixed total mass then bounds the maximum. The denominator never increases, so every rational orbit eventually cycles. A state-count bound grows with the input denominator and does not predict the observed denominator-independent return law. On d=4…8 some cycles change squared norm, ruling out simple permutations and standard orthogonal evolution. For d=5, both (0,0,0,1,1)/2 and (0,1,0,0,1)/2 map to (1,0,1,0,0)/2. The map is many-to-one and cannot be a reversible symplectic map. It shifts basis vectors right but mixes their sums, excluding an affine shift. M fixes constants and its column norms exceed one. The kernel M−I has only constants in its nullspace by applying 2v=l+s at a maximal entry and propagating left. Thus its rank is d−1. The nonlinear correction also has rank greater than one on basis inputs, where it equals (I−R⁻²)x. None of this excludes a more subtle change of coordinates.

Initial-state perturbations of ±(e₀−e₁)/101 about z=(−5,1,0,…,0,5) retained the rotation property for all d=3…8. The standalone replay also independently checks 9,828 centered ternary words with Python integers.

For a sharp coefficient test take T_ε=T+ε(I−R), keeping the signed column sums. For either ε=±1/q and any prime q>d, starting at z, put w_t=q^t T_ε^t z. These integer vectors satisfy w_{t+1}=qT(w_t)±(I−R)w_t. Modulo q the first iterate is nonzero since z is nonconstant modulo q, and it has zero sum. The only kernel of I−R comprises constants, whose intersection with that zero-sum subspace is zero. Hence a coordinate always has reduced denominator q^t. Exact cycles are impossible at these arbitrarily small perturbations. The same argument works for the other integer maps in the audit. The audit tested both signs and q=101 through step 128 for all 17 tuples at all six sizes. This concerns exact recurrence, without a claim about boundedness or all nearby coefficients.

**Phase-0 New Question**

Does every rational mass-one input on every ring of length d≥3 eventually satisfy one of the two rotation identities for a k in the stated interval? What property of the initial data selects k and the rotation, even when the transient is orders of magnitude longer than the period?

Reproduce with `gcc -std=c11 -O3 -Wall -Wextra faraday_signed_flow.c -o faraday_signed_flow`, `./faraday_signed_flow > C_results.log`, `python3 C_audit.py`, and the 49-line standalone Python script. The short replay uses independent dictionary cycle detection and the flux formula instead of the optimized min formula.

## 2 · Territory A · A one-site defect and one exceptionally slow initial word

### Reproduce

```sh
gcc -std=c11 -O3 -Wall -Wextra faraday_dynamics.c -o faraday_dynamics
./faraday_dynamics > A_scan.log
gcc -O3 A_audit.c -o A_audit
./A_audit < A_scan.log > A_audit.log
gcc -O3 A_repro.c -o A_repro
./A_repro > A_repro.log
```

Each digit word specifies the nine entries of the ternary operation f in row-major order, starting with f(0,0). Site i outputs f(x_i,x_{i+1}) synchronously, with indices modulo L. At site 0 only, apply p to that output. The three digits of p give p(0), p(1), p(2). The base sweep enumerates all 19,683 tables per twist, retaining minimal base-three codes up to simultaneous color relabeling commuting with p and also reflection in the homogeneous case. This gives 1,734 homogeneous tables at L=4..12, 9,882 with p=021 and 6,579 with p=120 at L=4..8. All initial words are examined.

The measured production run used 11.984511 CPU seconds. There were 97,911 base graphs and 1,543,542,075 vertices. Six selected rules were evaluated again at L=4..15. For each, all 18 one-entry changes and five other permutations were examined at L=4..12. The total was 99,225 graph evaluations with 1,782,684,693 vertices, including repeated checks. A separate exact integer audit using direct digit evaluation and indegree peeling verified every metric on the 144 CHECK and NEIGHBOR rows, 1,314 graphs and 239,142,618 vertices in 10.718702 CPU seconds. The 53-line standalone check took 1.128767 CPU seconds to verify 21,523,320 vertices and exited 0. These are exact counts over the integers, a subring of the rationals. No modular hashes or floating point comparisons were used. Budgets refer to the reproducible production runs, excluding exploratory versions and compiler time.

SCAN and NEIGHBOR log cells list maximum period, LCM of all periods, recurrent words, cycles, and maximum time to reach a cycle. A zero in the LCM column means above 10^9 and never qualifies. CHECK adds the count reaching fixed points, number of maximizers, and one maximizing word. The detector requires the LCM to equal the maximum period and grow linearly with positive slope, a constant positive second difference in the longest transient, and more than 200 recurrent states at L=8. This exploratory filter was chosen after viewing trial sweeps. The exact count, unique maximizing seed and numerical formulas were not input to this filter.

A descriptive secondary screen tests 728 edge densities w per map. The conserved quantity is the sum of w(x_i,x_{i+1}) around the ring. This includes weighted symbol counts and any ternary lookup can be interpolated by a rational polynomial. Fix w(0,y)=0 to remove constants and telescoping differences. The remaining six entries are the six least-significant-first base-three digits of each logged rho index minus one. This is a restricted family of integer densities. Among 13,245,960 map-density pairs, 2,534 survived exhaustive tests at L=4..8, comprising 1,670 on 218 homogeneous maps and 864 on 216 maps with p=021. None survived with p=120. The density list is diagnostic and does not trigger an anomaly flag independently.

### Six flags

Five KILLED_TRIVIAL rows have p=021 and f in 010012012, 011112012, 021112012, 012112012, 022112012. On symbols 1,2 each is exactly the right-neighbor shift with one binary flip at the seam. All 2^L binary words plus the all-zero fixed point exhaust the recurrent count at every tested size. Their period law 2L follows directly. This kills the period anomaly even if the transient itself deserves study.

The remaining case has p=120 and f=221110110, equivalently

```
f(x,y) = 1 + [x=0] - [y=2]
T_i = (f(x_i,x_(i+1)) + [i=0]) mod 3.
```

This is noncommutative since f(0,1)=2 and f(1,0)=1. It is nonassociative since (0*0)*2=0 and 0*(0*2)=2. Interior 02 merges with 11 when embedded in a word of ones. The map is many-to-one and cannot be a permutation or a nondegenerate distance-preserving map. Its row dependence has repeated values and then changes, excluding an affine operation over the three-element field. The twist breaks translation symmetry. A binary subalphabet cannot be stable under the three-cycle twist and also realize a direct shift. There is nevertheless a simple pulse description of the recurrent dynamics below.

| L | Recurrent | Maximum = LCM | Cycles | Longest transient | Unique maximizer | Fixed basin |
|---:|---:|---:|---:|---:|:---|---:|
| 4 | 17 | 6 | 5 | 10 | 1220 | 3 |
| 5 | 33 | 8 | 7 | 17 | 12200 | 5 |
| 6 | 65 | 10 | 9 | 26 | 122200 | 8 |
| 7 | 129 | 12 | 15 | 37 | 1222000 | 13 |
| 8 | 257 | 14 | 21 | 50 | 12222000 | 21 |
| 9 | 513 | 16 | 37 | 65 | 122220000 | 34 |
| 10 | 1025 | 18 | 61 | 82 | 1222220000 | 55 |
| 11 | 2049 | 20 | 109 | 101 | 12222200000 | 89 |
| 12 | 4097 | 22 | 189 | 122 | 122222200000 | 144 |
| 13 | 8193 | 24 | 353 | 145 | 1222222000000 | 233 |
| 14 | 16385 | 26 | 633 | 170 | 12222222000000 | 377 |
| 15 | 32769 | 28 | 1183 | 197 | 122222220000000 | 610 |

The complete four-metric signature changed for 23 out of 23 neighbors over L=4..12, meaning at least one metric differed at some size. At L=12, changing only f(1,0) from 1 to 2 gives maximum 94, LCM 44,650, 162 recurrent states, and transient 68. Taking the seam permutation to be the identity gives 24, 24, 103682, 1. Changing only f(0,2) from 1 to 0 keeps the period metrics 22 and 22 but gives 39604 recurrent states and transient 24.

### What remains unexplained

A partial reduction is important. Write A_i=[x_i=0], B_i=[x_i=2]. Outside the seam, an A becomes B at its own site and a B becomes A one site to the left unless an adjacent A,B pair annihilates. A_0 can only decrease. To reach the fixed point 01...1 one needs A_0 initially and only disjoint 02 pairs and single 1s in the interior, giving the simple tiling count 3,5,8,... . Otherwise an unmatched pulse eventually reaches site 0.

With A_0=0, let b_t=B_0(t), d_t=B_1(t), e_t=A_(L−1)(t+1). After the first step no interior A_i,B_(i+1) can collide because that would require both symbols at the same previous site. The seam is exceptional. Hence b_(t+1)=1−d_t, e_t=b_t(1−e_(t−1)), and d_(t+2L−2)=e_t d_t after initialization. Thus each lap can only delete pulses. In a recurrent nonempty train every surviving pulse resets e to 1 and the next pulse must be an even distance away. This suggests the recurrent counts via two parity classes of nonempty subsets of L−1 slots, two empty-train phases, and one fixed point. The simple pulse picture makes the observed period and count substantially less mysterious.

**Phase-0 New Question**

Is the exact maximum entry time into the recurrent set always (L−1)^2+1 for L≥4, uniquely attained at the word 1 followed by floor(L/2) twos and then zeros? Which initial pulse arrangements saturate a sharp bound on successive deletions, including the delay before A_0 dies? The lap monotonicity alone gives no such sharp bound or uniqueness result. The honest verdict is PROMISING_SIGNAL. The recurrent period on its own is too close to a shift to call a miracle.

### Holdout of larger rings

```sh
gcc -O3 A_holdout.c -o A_holdout
./A_holdout > A_holdout.log
```

An independent representation stores zeros and twos as two 64-bit masks. For each L=16..64 it checks the designated slow word and all 2L Hamming-distance-one neighbors. For each word x it compares the trajectory with a copy advanced by 2(L−1) steps, recording their first equality. Finding equality certifies a cycle whose period divides this lag, and its first occurrence gives the exact transient. All 49 slow words reached M=(L−1)^2+1. The maximum neighbor transient was M−(L−1) on even sizes and M−L on odd sizes. At L=64 the times were 3970 and 3907. These are lower bounds on global maxima beyond L=15. The measured cost was 0.025450 CPU seconds for 3,969 words and 16,220,992 updates.

### Freezing as a one-entry boundary

[boundary.py](boundary.py) scanned 18,276 directed pairs among the homogeneous representatives that differ in exactly one entry. For 600 pairs at every L from 8 through 12, the first rule had at least one nonconstant cycle and the second had multiple fixed states and no other recurrent states. Thirteen also had first-rule maximum periods strictly above L² at all five lengths. This is a control for sensitivity. These counts refer to represented pairs without expanding symmetry classes.

The largest minimum initial maximum period occurred for `011122200` → `010122200`, changing only f(0,2) from 1 to 0. The maximum periods 360, 963, 1,340, 6,776, 1,571 all fall to 1. The fixed counts become 47, 76, 123, 199, 322. The frozen rule requires a zero after every nonzero symbol in a fixed word, and a 1 cannot follow a zero. Hence its fixed words use only 0 and isolated 2. The count has a direct explanation. We assign no anomaly status to a long finite cycle or to this freezing comparison alone. See [boundary.log](boundary.log).

## 3 · Territory A · Different recurrent sets, identical Hamming-changing transitions

Index a five-bit neighborhood by w = Σⱼ 2ʲ xᵢ₊ⱼ for j=0,…,4. The synchronous output at i is bit w of the 32-bit table. Use precisely this orientation for the periods. Let F have table `f4f690f4` and G have table `f4f6d0f4` in hexadecimal. They differ only at w=14, the word 01110. For each map define

    H(x) = count of cyclic windows in {0000, 0110, 1001}
    E(F) = {(x,Fx) | x lies on a cycle of F and weight(x) ≠ weight(Fx)}.

**Observation.** Both preserve H. More surprisingly, E(F) = E(G) at every tested length, including the actual labeled source and destination of every edge. The LCM of all periods is the same for both, divides 2L, and equals 2L throughout L=13…24. At L=24 the two recurrent sets differ in size by 113,010. Checking the labels prevents a match of aggregate counts from masquerading as the same dynamics.

| L | Recurrent F | Recurrent G | Edges in each E | Symmetric difference | Common LCM |
|---:|---:|---:|---:|---:|---:|
|4|8|12|0|0|2|
|5|12|17|0|0|5|
|6|34|28|6|0|6|
|7|44|51|14|0|14|
|8|64|76|16|0|16|
|9|71|107|6|0|18|
|10|144|189|20|0|10|
|11|222|310|44|0|22|
|12|278|432|6|0|6|
|13|483|769|78|0|26|
|14|760|1271|98|0|28|
|15|1008|1898|36|0|30|
|16|1696|3244|112|0|32|
|17|2637|5323|238|0|34|
|18|3913|8533|114|0|36|
|19|6177|14119|342|0|38|
|20|9628|23197|380|0|40|
|21|14876|38046|482|0|42|
|22|23258|62616|528|0|44|
|23|36227|103019|874|0|46|
|24|56998|170008|1174|0|48|

### How the detector found the pair

For j=0,…,7 let Mⱼ be the cyclic sum of the Boolean monomial supported on the set bits of 2j+1. These eight masks represent all nonconstant multilinear terms of width at most four up to translation. The search builds the rows M(x)−M(Fx) on primitive rotation representatives of lengths 1…8. It branches over the 32 truth-table bits and prunes a whole branch when the determined rows have rank eight modulo 251. Full modular rank excludes a rational law by a nonzero minor. Every pruned table has a short countertest. Passing the first screen alone certifies nothing about larger rings.

The [branch log](density.log) accounts for the full space. [Compressed raw output](density.raw.gz) records the 1,424,915 unpruned tables and ranks. Of these, 1,373,078 had rank seven, with 454 distinct normalized null lines. For each line, [density_audit.py](density_audit.py) took the minimum squared norm of the centered representatives obtained by multiplying by 1,…,34. The exploratory priority was a dense law with all eight coefficients nonzero and squared norm ≥70. Fourteen tables met that criterion. Ten failed to show recurrent Hamming change at every length 6…12 and are logged as `REJECTED_WEAK`. The remaining four are F, G and their reflected tables `f0b2bbf0`, `f0b2fbf0`. The pair comparison was selected after seeing matching counts. Lengths 19…24 provide a further exhaustive check.

**Exact arithmetic check.** The vector (−4,4,2,−4,2,−2,−2,3) gives H−L. For all 256 eight-bit inputs z the audit computes the indicator change D(z) on the first four sites. It constructs h(0)=0 and h(t)=D(t)+h(⌊t/2⌋) on 1…127, then checks

    D(z) = h(z mod 128) − h(⌊z/2⌋).

Summing cancels every term around any ring. This proves conservation over the integers at all lengths. The same test on every eligible table, including all ranks below seven, leaves exactly 100 preservers of H among 51,845 possibilities. Twelve simply transport the local indicator by a fixed shift and are individually logged as `KILLED_TRIVIAL` in [density_audit.log](density_audit.log). Neither selected map does this. Their rank-seven result also excludes any independent shorter monomial-sum law. The 256-word proof settles the conservation question. It gives no direct equality of the two recurrent graphs.

**Triviality and boundary.** F and G have 544 and 514 distinct images respectively at L=10 out of 1,024 words. Neither image count is a power of two, ruling out affine maps over the binary field, including shifts. Noninjectivity rules out invertible isometries. Multiple cycles exclude collapse to a constant. On both rules only four single-bit edits preserve H, at 2, 14, 18 and 26. The other 28 fail the integer certificate. That test is necessary as well as sufficient because zero extension gives a path from every seven-bit vertex to zero and the overlap graph is strongly connected. Flipping bit 18 kills all recurrent Hamming change on L=6…12. Flipping 26 gives 54 changing edges at L=12 in place of six. Thus the conserved sum allows different active dynamics.

The Python audit used 12.320432 CPU seconds. The paired boundary audit used 0.234350 CPU seconds. The [standalone extension](miracle_3.log) used 1.952703 CPU seconds.

**Phase-0 New Question**

For every L≥6, do F and G have identical recurrent edges that change Hamming weight? Can one characterize which cyclic words permit these changes and explain the common period LCM of 2L from length 13 onward?

## Territory B · A persistent rank defect with a short explanation

**Final disposition of 822067 is `KILLED_TRIVIAL`.** A q-dependent left relation slipped past an exclusion test for common kernels. The exact arithmetic checks succeeded. The surprise failed the explanation test.

### Reproduction and budget

```sh
gcc -O3 -std=c11 -Wall -Wextra faraday_algebra.c -o faraday_algebra
./faraday_algebra | tee B_sweep.log
python3 B_repro.py > B_repro.log
python3 B_audit.py > B_audit.log
```

The definitive run used 18.487199 CPU seconds. It tested all 1,048,576 sign tuples at all nine sizes 4 through 12, hence 9,437,184 primary matrices. Every one of the 1,460 persistent tuples received 18 additional checks, one alternative q and one single-entry deletion per size. All 9,463,464 ranks agreed over the rationals by integer elimination and over each of 1,000,000,007 and 998,244,353. The program also tests stacked kernels over both primes and input and difference ranks over the integers. Those diagnostics are separate from the three-way count. The standalone exact integer script ran in 1.355 user CPU seconds and the Python audit recorded 3.002128 process CPU seconds. Times depend on the machine.

In preliminary motif selection I also tried 373,248 three-row patterns with each of two boundaries and three q values, in six short, early-exiting pilot runs. Their shell user times were 0.985, 0.608, 0.534, 0.879, 0.579 and 0.493 s in open then cyclic order, with q = −1, −2, +2 each time. In the same digit order as below, the first six digits run through −1,0,+1 and the final nine through −1,+1. The pilot kept bit x+6 for each integer eigenvalue x from −6 to 6 appearing at every size until the mask emptied. `B_exploratory_masks.txt.gz` preserves provisional nonempty masks for 124936, 0, 0, 21182, 856 and 942 tuples. These were calibration results using unguarded 64-bit arithmetic and are excluded from the verified budget and evidence. An early period-three lead 156510 at x=1−q had a fixed right kernel at n=4,6,7,9,10,12, a `KILLED_TRIVIAL` control. A preliminary prescreen of the four-row family (0.222 user seconds) was completely superseded by the exhaustive run. The q and motif choices are exploratory.

### Definition and detector

Use cyclic zero-based i, assigning signs by i mod 4 even across a partial terminal block. The twenty bits of the integer id, least significant first, encode 0 → −1 and 1 → +1. In four-bit groups these control the diagonal of A, diagonal of B, right neighbor of B, left neighbor of A and left neighbor of B. The right neighbor of A is +1 everywhere. Other entries vanish. Let U=AB−I, V=BA−I and T(q)=U−qV. A persistent deficit means T(−2) has rank below n for every size.

`B_screen.tsv` logs every persistent tuple, detector status and nine-entry nullity strings in size order for −2, +2 and −2 with A[0,0] deleted. First-applicable filters produced the following counts.

* 1,455 `KILLED_TRIVIAL_fixed_right` had a vector in both right kernels at one or more sizes. Exactly 1,399 had this at all nine. The rejection was conservative for the remainder. For 0 to 9 such sizes, counts were 0,3,3,4,1,34,7,4,0,1399.
* No additional tuple was removed by the left kernel filter. IDs 19353, 413081, 665548 failed the nonsingular-input test. ID 204236 failed the nonzero-trace test. These are screen exclusions, without claiming those features explain the pattern.
* No additional rejection came from requiring rank(A−B)>1 at n≥7 or from asking that the +2 nullity string match the −2 string.
* The one machine flag, 822067, was subsequently explained. The raw log records the flag before the independent audit.

Integer ranks use fraction-free elimination with 128-bit intermediate products. Row absolute sums of T are bounded by 30, hence minors by 30^12, below the signed 64-bit limit. Signed modular products and differences stay within 64 bits. The input and difference matrices have smaller bounds.

### The flag and its falsification

The flagged signs were ++−−, ++−−, ++−+, −−−+, −−++ in the order above. Each row below gives an exact nullity. The last perturbation deletes A[0,0] at q=−2.

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| q=±2 |1|1|1|1|2|1|2|1|1|
| q=−1 |1|1|1|2|2|2|2|3|3|
| q=1 |2|3|4|3|4|5|6|5|6|
| deletion |0|0|0|0|1|0|1|0|0|

The ±2 profile equals 1 plus the indicator of n mod 8 in {0,2} through n=64. Deletion reduces this by one. Every one of 20 separate flips of a motif sign destroyed nine-size persistence. Neither the stacked U,V nor the stacked transposes lose column rank through n=64. At n=4 a proportional pair exists, and A−B has rank one for n=4,5,6. At n=7 through 32 the difference has rank floor((n+1)/4) and square zero, while T(−2) has nonzero trace and no zero or proportional pairs of rows or columns. `B_audit.py` checks n+1 distinct q from −2 to n−2 at each n=4 through 32. All minors larger than the observed maximum rank vanish at these points and have degree at most n, proving the generic rank at each of these fixed sizes.

The independent review found a direct dependence. Tile E=(1,0,1,0,1,0,1,0) and O=(0,1,0,−1,2,−1,2,1), truncating to n. Select E for even n and also O for residues 0,2 modulo 8. Select E+O for residues 1,3 and E−O for 5,7. Multiply each selected vector entry by 1−q on indices congruent to 2 modulo 4 and 1+q elsewhere. The resulting vectors annihilate T(q) from the left, accounting for the observed generic deficiencies. Their q dependence explains the failure of the fixed-kernel filters. The standalone 46-line script reproduces a rejected signal for audit purposes. No unexplained result is claimed.

[B_dependence.py](B_dependence.py) checks all three polynomial coefficients of each left relation exactly at every size 4…64, and independence at q=±2. Its [log](B_dependence.log) records 0.385315 CPU seconds. This supersedes the raw machine flag in [B_screen.tsv](B_screen.tsv).

## Disposition ledger

| Search | Outcome and complete records |
|---|---|
| Ternary | Five binary-shift kills and one retained transient question. [A_scan.log](A_scan.log) records every tested representative and every selected neighbor. [A_audit.log](A_audit.log) verifies the selected rows. [A_holdout.log](A_holdout.log) gives the larger seeds. |
| Binary | Twelve pointwise transports killed, ten weak dense-law cases excluded, four strong tables in two reflection classes. [density_audit.log](density_audit.log) lists their identities and tests. |
| Matrix | [B_screen.tsv](B_screen.tsv) lists all 1,460 persistent tuples with controls. 1,455 fixed-kernel exclusions, four other filters, one explicit q-dependent relation. [B_audit.log](B_audit.log) contains the sign flips. |
| Signed | [C_results.log](C_results.log) and [C_audit.log](C_audit.log) enumerate all 17 fully returning tuples. Thirteen observed permutation cases killed, two period failures, two equivalent detections. The three preliminary unsigned-kernel exclusions are listed above. |

The strongest remaining question concerns the two possible rotations under signed flow. The finite evidence leaves open the universal rotation bound, the ternary extremizer beyond the enumerated lengths, and equality of the binary edge sets on larger rings. None warrants a novelty claim.
