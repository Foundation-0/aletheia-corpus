This issue follows our exact-arithmetic, written-proof and Lean work on [Erdős problems][r1] across math0 and the Foundation-0 repositories. Each entry gives the extent of the result, the verification reported at its source revision and the public proof and reproduction files, with prior results credited where known. Result scope and PR review status are recorded separately.

**Last inventory refresh:** 18 December 2026 (UTC). Proof and certificate links are pinned to full commit SHAs. Counts come from the linked revisions and source check records. This refresh used source inspection.

**Inventory:** 44 problems, 71 linked pull requests across 24 repositories.

## Master progress table

| Erdős # | Problem Summary | Status | Key Result | Exact Checks / Verification | PR & Branch | Primary Proof / Verifier Files |
|---|---|---|---|---|---|---|

| [#28](https://www.erdosproblems.com/28) | Ordered representation coverage | Open; partial | For B=4..7, coverage horizons are Θ((m+1)²); a degree-8 rational missing-density certificate forces limsup r(n) ≥ 8. | See submitted certificate | [ math0 #168](https://github.com/Foundation-0/math0/pull/168) (OPEN) | [README](https://github.com/Foundation-0/math0/blob/d32f1dc4b1d88e76bc5993a7f1ece2af625dacb7/erdos_142_28/README.md) |
| [#107](https://www.erdosproblems.com/107) | Convex lattice configurations | Open; finite results | Sharp 33 threshold for ordered blocks of size ≤25; six exact lattice thresholds including f₇×₇(7)=14. | See submitted certificate | [ incentre-lattices #135](https://github.com/Foundation-0/incentre-lattices/pull/135) (OPEN) | [README](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/README.md) |
| [#160](https://www.erdosproblems.com/160) | Progression-free colourings | Open; proposed asymptotic under independent review | Proposed log h(N)=O((log N)^(13/14) log log N); h(98)≤8 and explicit h(N)≤3(N/4)^log₂₁₇₂₇(102), checked across 472,040,802 directed APs. | See submitted certificate | [ incentre-lattices #135](https://github.com/Foundation-0/incentre-lattices/pull/135) (OPEN) | [README](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/README.md) |
| [#901](https://www.erdosproblems.com/901) | Hypergraph extremal bounds | Open; finite bounds | m(5)≥33, m(6)≥67, m(7)≥135, m(8)≥276, m(9)≥565; improvements over Grill–Linzmayer and the November 2026 SII table for n=7,8,9. | See submitted certificate | [ math0 #170](https://github.com/Foundation-0/math0/pull/170) (OPEN) | [README](https://github.com/Foundation-0/math0/blob/cb57821f0821e95359f43aadda2388d64f87ad63/erdos_901_840/README.md) |
| [#840](https://www.erdosproblems.com/840) | Sidon constants | Open; partial | Exact rational certificate C₁ₐ < 1.502664611731, improving Wright and Kang #1072 by more than 8796 × 10⁻¹⁵. | See submitted certificate | [ math0 #170](https://github.com/Foundation-0/math0/pull/170) (OPEN) | [README](https://github.com/Foundation-0/math0/blob/cb57821f0821e95359f43aadda2388d64f87ad63/erdos_901_840/README.md) |
| [#1088][r2] | Rainbow subsets in high dimensions | Sharp Theorem / Partial / Unconditional Bound | $\log_2 f_d(n)\le 2^{44}n^2\sqrt d$; sharp Hamming maximum 1,024 | 22,200,218 checks, 28 cross-checks, 21 mutations | [math0 #164][r3] (OPEN), [branch][r4] | [README.md][r5] |
| [#217][r6] | Planar crescent configurations | Obstruction / Sharp Theorem | Six-vector shell: nine points force ≥9 distances; marked eight-point extensions excluded through 14 | 25,006 checks, 9,039 cross-checks, 17/17 mutations | [incentre-lattices #133][r7] (OPEN), [branch][r8] | [README.md][r9] |
| [#317][r10] | Signed reciprocal sums, part 2 | Partial / Unconditional Bound | All-cutoff digit criterion; equality only at 1–4 through $2\cdot10^9$; density bound | 98,308,118 checks jointly with #287, 80,425 cross-checks, 19/19 mutations | [math0 #165][r11] (OPEN), [branch][r12] | [SIGNED.md][r13] |
| [#287][r14] | Unit fractions summing to one, gaps at most two | Partial / Unconditional Bound | Exact one-prime completion; consecutive-denominator exclusions past $4\cdot10^{1096}$ | Shared #317/#287 count | [math0 #165][r11] (OPEN), [branch][r12] | [GAPS.md][r15] |
| [#203][r16] | Covering the exponent plane for $2^k3^\ell m+1$ | Obstruction | At least 2,137 primes beyond one million and image order >20,000; no period cutoff | 166,625 checks, 162,325 cross-checks, 29/29 mutations | [math0 #166][r17] (OPEN), [branch][r18] | [README.md][r19] |
| [#1084][r20] | Contact numbers of unit-separated points | Partial / Unconditional Bound | $c_dn^{1-1/d}<\tau_dn/2-f_d(n)\le C_dn^{1-1/d}$ for $d=3,4,8,24$ with explicit constants | 78,941 checks jointly with #668, 78,873 cross-checks, 20 mutations | [incentre-lattices #134][r186] (OPEN), [branch][r187] | [surface.md][r188], [contact3.md][r192], [verify.py][r190], [CERT.json][r191] |
| [#668][r30] | Incongruent maximizers of planar unit distances | Partial / Unconditional Bound | Exact congruence counts through 21 using published graph list; 45 degree-three classes at 22; flexible near-maximizers | Shared #1084/#668 count | [incentre-lattices #134][r186] (OPEN), [branch][r187] | [plane.md][r189], [extension.md][r194], [motion.md][r195], [verify.py][r190], [CERT.json][r191] |
| [#142][r33] | Arithmetic-progression-free sets | Open; partial | New: 424 ≤ r₄((ℤ/4ℤ)⁵) ≤ 450; at most 24 separated fibres, sharply attaining 424; a growing prime-length MRST plateau. [math0 #168](https://github.com/Foundation-0/math0/pull/168). | 2 catalogue checks; 7 SA-1 audited names, 9 rational bounds; 165 independent fiber checks, 12 mutants | [math0 #1][r34] (MERGED), [main][r35], [math0 #73][r36] (MERGED), [main][r35], [quotient-lp-bounds #15][r37] (MERGED), [main][r38], [erdos142-z4-4-exact128-hadamard #1][r39] (OPEN), [fiber-density][r40] | [Lean 142][r41] |
| [#1150][r42] | Uniform lower bound on Littlewood polynomial sup norms | Previously resolved negatively; finite certification | Previously resolved negatively in September/October 2026; finite order-16 certification gives sharp worst-row energies 40, 40, 48, 56, 52 and four peak minimisers. [math0 #169](https://github.com/Foundation-0/math0/pull/169). | 80,397 row checks, 85 spectral checks, 18 mutations; 40,040 restrictions | [barker-hadamard-frontier #1][r43] (OPEN), [order-16-row-energies][r44], [math0 #102][r45] (MERGED), [main][r35] | [README.md][r46] |
| [#307][r47] | Product of two reciprocal-prime sums | Open; partial | Three-side ≥213 and four-side ≥70, improving Bonfioli v1.78.4 bounds 211 and 66. [math0 #169](https://github.com/Foundation-0/math0/pull/169). | No public certificate yet | — | — |
| [#242][r48] | Erdős–Straus unit fractions | Partial / Unconditional Bound | Mod-840 reduction and prime scans through $10^8$, $10^{10}$ | 5,761,455 and 455,052,511 primes; zero failures, 14/14 and 18/18 study mutations | [ground0 #48][r21] (OPEN), [branch][r22], [ground0 #49][r23] (OPEN), [branch][r24], [ground0 #50][r25] (MERGED), [main][r26] | [README.md][r49] |
| [#2][r50] | Minimum modulus of distinct covering systems | Disproved (prior work) / Active / Queued | Hough’s boundedness theorem; independent check of Owens’s 42 and construction of 43 pending | 6 toy controls; historical covers await transcription | [math0 #95][r51] (MERGED), [main][r35], [covering-min-modulus #7][r52] (MERGED), [main][r53], [covering-min-modulus #11][r54], [covering-min-modulus #12][r55] | [README.md][r56] |
| [#30][r57] | Maximum size of a Sidon set | Partial / Unconditional Bound | Elementary universal difference-count bound, Singer constructions and exact small case | 21 axiom-free theorems and 20/20 mutants for mixed study; separate 81-theorem study | [math0 #59][r58] (MERGED), [main][r35], [ground0 #50][r25] (MERGED), [main][r26] | [ConjecturesAndHeritage.lean][r59] |
| [#10][r60] | Prime plus powers of two | Obstruction | Grechuk: 1,117,175,146 is not a prime plus at most three powers of two. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r61], [notes][r62] |
| [#319][r63] | Minimal signed zero-sum reciprocal sets | Obstruction | No single constant equals the greatest size of a primitive signed zero-sum subset of $[1,N]$ for all $N$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35], [math0 #73][r36] (MERGED), [main][r35] | [Lean][r64], [notes][r65] |
| [#367][r66] | Products of higher-full parts | Partial / Unconditional Bound | For $r\ge3,k\ge2$, the normalized product of $r$-full parts of $k$ consecutive integers has infinite limsup with exponent $1+1/(2r)$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r67], [notes][r68] |
| [#409][r69] | Iteration of $\varphi(n)+1$ | Obstruction | No constant equals the least iteration at which a prime is reached for every $n>0$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35], [math0 #73][r36] (MERGED), [main][r35] | [Lean][r70], [notes][r71] |
| [#503][r72] | Largest isosceles set | Partial / Unconditional Bound (related observation) | The classical Blokhuis upper bound gives $f_d(3)\le\binom{d+2}2+1$. | See #1088 | [math0 #164][r3] (OPEN), [branch][r4] | [README.md][r5] |
| [#723][r73] | Orders of projective planes | Partial / Unconditional Bound | There exists a projective plane of every prime-power order. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r74], [notes][r75] |
| [#750][r76] | Infinite chromatic number and independent sets | Partial / Unconditional Bound | For every $c>1/4$ an infinite-chromatic graph has an independent set of size at least $m/2-cm$ in every $m$-vertex subset. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r77], [notes][r78] |
| [#775][r79] | Distinct maximal-clique sizes | Partial / Unconditional Bound | At most $n-\log_2 n+1$ maximal-clique sizes in a graph on $n$ vertices. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r80], [notes][r81] |
| [#816][r82] | Equal-degree endpoints at distance three | Sharp Theorem | The graph $K_{n,n+1}$ has $n^2+n$ edges and no equal-degree distinct endpoints joined by a path of length 3. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r83], [notes][r84] |
| [#834][r85] | Critical 3-uniform hypergraphs | Solved (part ii, known) | A 9-vertex, 22-edge 3-critical 3-uniform hypergraph with minimum degree ≥7 exists. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r86], [notes][r87] |
| [#835][r88] | Johnson graph chromatic number | Partial / Unconditional Bound | $\chi(J(18,9))\ge11$, excluding $k=9$ in the equality question. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r89], [notes][r90] |
| [#1000][r91] | Diophantine approximation density | Partial / Unconditional Bound | For $r_k=\varphi_A(k)/n_k$, $\liminf r_k=0$ implies $\limsup r_k=1$; $r_k$ cannot tend to zero. | 2 catalogue statement checks | [math0 #1][r34] (MERGED), [main][r35] | [Lean one][r92] |
| [#1008][r93] | Large $C_4$-free subgraphs | Partial / Unconditional Bound | Every $m$-edge graph has a $C_4$-free subgraph with at least $\sqrt m/2$ edges. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r94], [notes][r95] |
| [#1010][r96] | Triangles above the Turán threshold | Sharp Theorem | Exactly $\lfloor n^2/4\rfloor+1$ edges force at least $\lfloor n/2\rfloor$ triangles. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r97], [notes][r98] |
| [#1026][r99] | Weighted monotone subsequence | Sharp Theorem | Every admissible asymptotic constant is at most 1. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r100], [notes][r101] |
| [#1048][r102] | Diameter of polynomial lemniscates | Sharp Theorem | For $n\ge1$, the component of $\{\|z^n\|\le1\}$ containing zero has diameter 2. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r103], [notes][r104] |
| [#1089][r105] | Distinct distances in the whole set | Partial / Unconditional Bound (related observation) | $g_d(\binom n2)\le f_d(n)$, relating two extremal functions. | See #1088 | [math0 #164][r3] (OPEN), [branch][r4] | [README.md][r5] |
| [#1098][r106] | Noncommuting graph clique bound | Partial / Unconditional Bound | If $[G:Z(G)]=n<\infty$, the noncommuting graph is $K_{n+1}$-free. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r107], [notes][r108] |
| [#1119][r109] | Erdős–Wetzel interpolation | Solved (known conditional theorem) | If $\aleph_1<\mathfrak c$, a pointwise countable-valued family of entire functions is countable. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r110], [notes][r111] |
| [#1121][r112] | Covering nonseparable balls | Solved (known variant) | A finite nonseparable family of closed balls in $\mathbb R^d$ lies in a ball of radius $\sum_i r_i$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r113], [notes][r114] |
| [#1136][r115] | Sets avoiding power-of-two sums | Sharp Theorem | Density 1/2 is attainable and bounds lower density above; multiples of 3 give density 1/3. | 3 catalogue statement checks | [math0 #1][r34] (MERGED), [main][r35] | [Lean mueller][r116] |
| [#1148][r117] | Difference of three squares | Partial / Unconditional Bound | Every natural $n=x^2+y^2-z^2$ with $\max(x^2,y^2,z^2)\le n+2\sqrt n$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35] | [Lean][r118], [notes][r119] |
| [#1180][r120] | Reciprocals modulo primes | Obstruction | The pinned all-primes constant must exceed $\epsilon^{-2}$ along $\epsilon=1/(m+1)$ for arbitrarily large $m$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35], [math0 #73][r36] (MERGED), [main][r35] | [Lean][r121], [notes][r122] |
| [#1193][r123] | Additive representation functions | Disproved (literal questions, known) | Take $A=\mathbb N$ and $g(n)=n+1$: the equality set has both densities 1. | 2 catalogue statement checks | [math0 #1][r34] (MERGED), [main][r35] | [Lean i][r124] |
| [#1202][r125] | Sieve by half of each prime’s residue classes | Obstruction (formal statement); Disproved (prior work) | At $N=100000$ the pinned Green 44 statement has 10,005 survivors, exceeding $N/10$. | 1 catalogue statement check | [math0 #1][r34] (MERGED), [main][r35], [math0 #73][r36] (MERGED), [main][r35] | [Lean][r126], [notes][r127] |
| [#1208][r128] | Rainbow subsets, fixed dimension | Partial / Unconditional Bound (related observation) | The uniform dimension estimate of #1088 and this fixed-dimension regime concern related but different asymptotics. | See #1088 | [math0 #164][r3] (OPEN), [branch][r4] | [README.md][r5] |


## Recent submitted work



- **#142**: the new finite bound and plateau are submitted in [math0 #168](https://github.com/Foundation-0/math0/pull/168); [MRST verification](https://github.com/0thernes/erdos142-mrst-all-prime/pull/1) finds 13 as the sharp uniform starting prime.
- **#1150**: previously resolved negatively in September/October 2026; [math0 #169](https://github.com/Foundation-0/math0/pull/169) certifies finite order-16 energies and four peak minimisers.
- **#307**: [math0 #169](https://github.com/Foundation-0/math0/pull/169) gives split lower bounds 213 and 70, versus 211 and 66 in Bonfioli v1.78.4.
- Further upstream submissions cover [cyclotomic and character-kernel verification](https://github.com/0thernes/fuglede-spectral-tiling-frontier/pull/1) and [E₈, Barnes–Wall and Leech shells through q⁶⁰](https://github.com/0thernes/octonionica/pull/1). All seven PRs are open.

## Earlier formal catalogue provenance

[math0 #1][r34], [math0 #72][r129] and [math0 #73][r36] are the original results import, restored commit ancestry and scope corrections. The current [catalogue][r130] and [results index][r131] include 29 Erdős-related declarations (including Green 44), with one statement check per entry. The original collection reported 153 distinct statement checks, four independent kernel-replay shards, the axiom audit and 11 rejected audit tests plus one accepted control. The five refutations across four numbered questions in the original catalogue concern misformalizations at the pinned upstream revision `c77fdd446d23539302aa73bcfae4a9fa962b8382`; Green 44 was subsequently reclassified. The remaining entries record formalizations of known results, stronger or weaker variants and finite cases. The allowed standard axioms on these catalogue proofs are `propext`, `Classical.choice` and `Quot.sound`. See the [original verification run][r132] and the individual proof files below.

## Detailed per-problem breakdown

### [#1088][r2] · Rainbow subsets in high dimensions

[math0 #164][r3] (OPEN).

Let $f_d(n)$ be the least size of a set in $\mathbb R^d$ guaranteeing an $n$-point subset with all $\binom n2$ distances distinct. Howe, Huffman, Kohlmeyer and Kruer already proved the fixed-$n$ subexponential bound ([paper][r133]). Eibl obtained $2^{O_n(\sqrt d)}$ ([proof][r134]). The submitted written proof makes the dependence on $n$ explicit: for $d\ge1,n\ge3$, $\log_2 f_d(n)\le2^{44}n^2\sqrt d$. This is subexponential when $n=o(d^{1/4})$ and gives rainbow subsets of size $\Omega(\sqrt R\,d^{1/4})$ in binary codes of rate at least $R>0$. Brukhim, Bruner and Raz give the stronger constant-density estimate ([paper][r135]). The general order for fixed $n\ge4$ remains open.

- With $D=d+1$, $f_d(4)\ge\binom D5+2D+1$ for $d\ge5$. For each fixed $n\ge5$ the signed layers add $\Omega_n(D^{n-3})$ to the $\binom D{\binom n2-1}$ construction for large $D$.
- Keeping the entire centred weight-five layer in the zero-sum hyperplane, for all sufficiently large $D$ the maximum number of extra points avoiding a rainbow quadruple is between $2D$ and $2D+13$.
- In the extended binary $[16,11,4]$ Hamming code, a rainbow-four-free subset has at most 1,024 words, with equality precisely for transversals of the complement pairs. At size $1024-e$ there are at most $2e$ complete pairs. A separate Delsarte dual gives the sharp 1,024 maximum for 15-bit codes with distances $\{4,6,8,10,12\}$. The root constructions with 25 and 241 points give finite examples in dimensions 4 and 8.
- Exact verification reports 22,200,218 finite checks (including 2,096,128 codeword pairs, 65,536 complement occupancy masks, all quadruples in the 32-word block and 72- and 144-point constructions, 243 elimination coefficients), 28 independent comparisons and 21 rejected mutations. Three isolated Python modes give identical JSON. The verifier prints the certificate to standard output at this revision. The general arguments are written proofs submitted for review.

Related questions are [#503][r72] (isosceles triples, Blokhuis's bound), [#1089][r105] (distinct distances in the entire set) and [#1208][r128] (fixed dimension, input size tending to infinity). See the #1088 report.

### [#217][r6] · Planar crescent configurations

[incentre-lattices #133][r7] (OPEN).

A crescent of size $n$ is in general position (no three collinear, no four concyclic) and its distinct distances have multiplicities $1,\ldots,n-1$. The sharp lattice theorem applies to nine triangular-lattice points in general position with exactly eight pairs on one squared-length shell represented by six vectors. They determine at least nine distances, with equality attained. There is no restriction on diameter, and shells of greater size remain outside the argument.

- For the marked eight-site pattern $(0,0),(-2,1),(-1,-1),(0,2),(2,0),(-2,-1),(1,-3),(3,-2)$ in the basis $1,e^{i\pi/3}$, the distance multiplicities are $1,4,5,6,7,2,3$ at squared lengths $1,3,4,7,13,19,21$. Mixed cubic Gram minors force the pattern up to similarity, including each of the 28 single-edge releases. For extensions to 9, 10, 11, 12, 13 and 14 points in the real plane the distinct-distance minima are 9, 10, 11, 13, 14 and at least 14 respectively. Thus no crescent of those sizes contains the specified pattern even after one edge is released.
- For triangular squared diameter at most 81, nine points with multiplicities 1 through 8 have at least three violations (collinear triples plus genuine concyclic quadruples), attained by one similarity class. The nine-point equality pattern itself forces similarity in the real plane. The bounded search also gives one eight-point crescent similarity class. Square-lattice controls exclude five points through squared diameter 20 and seven through 40.
- 25,006 exact checks, including 9,039 independent comparisons and 17/17 rejected mutations. The two plane enumerations agree on 696 rational and 2,092 irrational candidate points before the general-position filter. All three isolated Python modes reproduce the committed certificate byte for byte.

Credit Pomerance, Palásti, Chen et al. ([classification][r136]), IheartTesla's [nine-point example][r137], and Wang's [nine-point exclusion][r138] and [subsequent asymptotic claim][r139]. Our calculations have the restricted scopes above. The two recent preprints have yet to be independently replayed here.

### [#317][r10] · Signed reciprocal sums, part 2

[math0 #165][r11] (OPEN).

Put $L_n=\operatorname{lcm}(1,\ldots,n)$ and $B(n)=L_n$ times the least positive absolute value of $\sum_{k\le n}\delta_k/k$, $\delta_k\in\{-1,0,1\}$. The written construction gives necessary and sufficient prime-power first-digit tests for $B(n)=1$ for every cutoff. More generally it constructs signs for each admissible scaled integer $u$ with $|u|/L_n\le 2H_{\lfloor\sqrt n\rfloor}-H_n$. The density theorem gives upper density at most $6\alpha$ for $\{n:B(n)\le e^{\alpha n}\}$ for $0<\alpha\le1/8$, with a further nontrivial estimate for $\alpha<233/1830$.

The interval sweep establishes $B(n)=1$ exactly at $1,2,3,4$ among $n\le2\cdot10^9$ and $B(n)>\sqrt n$ for every $29\le n\le2\cdot10^9$. This extends the [earlier computation to one billion][r140]. Isolated equalities beyond the cutoff remain possible.

The joint verifier for #317 and #287 records 98,308,118 checks, 80,425 cross-checks and 19/19 rejected mutations, counted once for the combined study. The independent oracle enumerates signs through $n=11$ and directly computes the first failing prime through 2,000. The full sweep checks constant intervals with an independent count of their events. Three isolated Python modes reproduce the certificate.

### [#287][r14] · Unit fractions summing to one, gaps at most two

[math0 #165][r11] (OPEN).

Erdős asks whether every expression of one as a sum of distinct unit fractions with denominators greater than one must have a gap of at least three. The one-prime completion test decides feasibility for arbitrary prescribed inclusions and omissions. The two-multiple exclusion, combined with the small cases, covers every candidate largest denominator $b\le145235941862$. At depth at most five the finite chain covers all $b\le\lfloor27\cdot425535101^{127}/5\rfloor>4\cdot10^{1096}$. The certificate gives the full integer and 2,727 prime-power rows. These are bounded exclusions. Chen's [prime-power chain][r141] supplies a construction used in the second portion of the witness list. The verification covers intervals from the beginning and is independent of the proposed asymptotic arguments of [Peng][r142] and Chen.

The combined exact verification counts are those in #317. The independent oracle checks small partial assignments by rational enumeration and checks the chain. The supply of further prime pairs needed for an unlimited chain remains open.

### [#203][r16] · Covering the exponent plane for $2^k3^\ell m+1$

[math0 #166][r17] (OPEN).

For $p\ge5$ let $d_p=|\langle2,3\rangle\bmod p|$. A divisor condition on $2^k3^\ell m+1$ selects a translate of a kernel in $\mathbb Z^2$. Let $P$ contain the primes satisfying at least one of $p\le10^6$, $d_p\le20000$, $d_p\mid1441440$ or $d_p<14000(5/3)^{w(d_p)}$, where $w$ counts distinct prime factors at least five. The exact census gives 78,599 primes. For every selection of one coset per prime in $P$, a weighted measure of the uncovered set has mass at least $6488963246239707011893/42515280000000000000000$. Each further coset has mass at most $1/14000$. Consequently any finite one-coset-per-prime cover needs at least **2,137** further primes. This is independent of the common period. A surviving term may still be composite by other primes.

| Period | Primes | Sum of coset densities | Upper bound | With power classes |
|---:|---:|---:|---:|---:|
| 5040 | 31 | 143/140 | 537371/725760 | 1427135149/1658880000 |
| 720720 | 99 | 900149/720720 | 3976259/4633200 | 3195306072619/3344302080000 |
| 1441440 | 114 | 260399/205920 | 365797/421200 | 5977106054573/6193152000000 |

The last column permits a translate of $4\mathbb Z^2$ and one translate of $q\mathbb Z^2$ for each of any finite list of odd primes. At 5040 the explicit multiplier in the proof covers 18,217,229 of 25,401,600 pairs. None of 9,279 one-prime replacements improves it. The bound uses two distinct sharp intersection coefficients at $q=5$, $35/36$ and $25/18$, and incorporates 4,603,168 pairs over 82 charged layers.

166,625 checks, 162,325 cross-checks and 29/29 rejected mutations. Two independent computations recover the prime census, characters and distortion contributions. All three isolated Python modes reproduce the certificate. Prior work includes [the problem discussion][r143], [Veljjanoski's searches][r144], [the quotient calculation][r145], and Balister, Bollobás, Morris, Sahasrabudhe and Tiba's [distortion method][r146]. Existence of the desired multiplier is still open.

### [#1084][r20] · Contact numbers of unit-separated points

[incentre-lattices #134][r186] (OPEN), [branch][r187]. For $n\ge1$ and $d\in\{3,4,8,24\}$, put $D_d(n)=\tau_dn/2-f_d(n)$ and $p=1-1/d$. The submitted written arguments give the unconditional two-sided surface-order bound $c_dn^p<D_d(n)\le C_dn^p$ with the following constants.

| Dimension | Kissing number | $c_d$ | $C_d$ |
|---:|---:|---:|---:|
| 3 | 12 | 7/2 | 30 |
| 4 | 24 | 16/5 | 84 |
| 8 | 240 | 71667/10000 | 1440 |
| 24 | 196560 | 200841/10000 | 2948400 |

The three-dimensional bound improves the earlier unrestricted coefficient 926/1000 of [Bezdek and Reid][r197]. The spherical cap rotation argument proves the cap ratio in Bezdek's preprint; harmonic variance estimates give $\liminf D_d(n)/n^p\ge86016/10000$ at $d=8$ and $323570/10000$ at $d=24$. The lattice cuts bound the other side; root zonotope volumes are 16, 318 and 438191214480 for $A_3,D_4,E_8$, giving sharp *fixed-lattice* asymptotic coefficients $dV^{1/d}$ by Barber–Erde. The general surface-order estimate of [Bezdek and Khan][r198] and [Strachan][r199]'s FCC asymptotic coefficient $6\sqrt[3]2$ are prior work. Harborth's exact planar formula is $\lfloor3n-\sqrt{12n-3}\rfloor$ for $n\ge2$. The unrestricted sharp constants and the existence of their limits remain open.

The joint study reports **78,941** exact checks, **78,873** independent comparisons, **20** rejected mutations, and byte-identical certificates across three isolated Python runs. The geometric arguments are submitted for review. [contact3.md][r192], [surface.md][r188], [lattice.md][r193], [verify.py][r190], [CERT.json][r191].

The supporting kissing atlas is in [ground0 #48][r21] and [#49][r23] (15 and 22 dimensions respectively, sharp classical bounds 240 and 196,560 in dimensions 8 and 24), [#50][r25] (25 Lean theorems for dimensions 17–23, Schoenberg positivity as hypothesis) and [#51][r27] (33 Lean theorems, unconditional 336-vector lattice witness in dimension 10, degree-four and degree-six LP walls, geometric premises explicit). Their full exact files are in the source index.

### [#668][r30] · Incongruent maximizers of planar unit distances

[incentre-lattices #134][r186] (OPEN). Using the published extremal graph list of [Alexeev, Mixon and Parshall][r196], the exact lifting procedure classifies congruence classes through 21 points. Let $C(n)$ count maximizers up to all isometries and $\mathfrak c$ be the continuum cardinality. Then $C(n)=\mathfrak c$ for $n=6,8,9,10,11,12,21$. The counts at $n=14,17,18,19,20$ are 3, 14, 35, 6 and 2 respectively. The remaining orders through 21 each give one class. In particular the already-known unique four-point maximizer disproves the literal universal clause $C(n)>1$ for $n>3$; the asymptotic clause remains open.

At 18 points the 16 extremal graphs give 35 congruence classes and only 34 distinct distance multisets; per-site squared-distance sums distinguish the remaining pair. Every candidate realization in the table with at least two vertices has infinitesimal motion dimension four for the flexible rows or three otherwise, and the extra motion integrates. The computation takes the published graph list and its edge upper bounds as inputs, and does not re-enumerate the extremal graphs.

Exactly 45 incongruent 22-point sets have 60 unit pairs and a degree-three site (33 have one such site and 12 have two). The subsequent 23- and 24-point construction prefixes have 13 classes with 64 and nine classes with 68 pairs respectively. These are subclass and prefix classifications. Larger unrestricted upper bounds are external.

For any $w(n)\to\infty$, there are arbitrarily large $k$ and orders $n_k$ with $k$-vertex-connected graphs admitting $k$-parameter open families of realisations, finite-to-one even by distance multisets, with at least $u(n)(1-\min(w(n),2\sqrt n)/n)$ unit pairs, where $u(n)$ is the unrestricted maximum. This establishes flexible near-maximizers. The classification and constructions share the #1084 verification counts. [plane.md][r189], [extension.md][r194], [motion.md][r195], [verify.py][r190], [CERT.json][r191].

### [#142][r33] · Arithmetic-progression-free sets

Three contributions concern distinct formulations of this question.

- The two merged catalogue proofs refute the pinned $k$-independent asymptotic and $\Theta$ answer slots by the $k=1,2$ cases ($r_1(N)=N$, $r_2(N)\le1$). [math0 #73][r36] records the correction in [formal-conjectures #7990][r151]. The corrected conjectures allow dependence on $k$. Lean 142, notes 142, paper.tex 142.
- [quotient-lp-bounds #15][r37] (MERGED). Sherali–Adams level one gives $7r_3(N)\le4N$ with kernel-checked explicit instances at $N=11,12,14$ and a general certificate-soundness theorem, strictly within the axiom set $\{\texttt{propext},\texttt{Quot.sound}\}$. The exact rational certificate checks also cover $N=11,\ldots,18,21$ (nine bounds). Exhaustive maxima and witnesses cover $N\le18$ only. $N=10$ is a weak-duality control. Seven named exports were audited and the PR has nine successful CI checks. **Proofs and reproduction.** README.md, sa1_dual_certs.json, verify_erdos142_sa.py.
- [erdos142-z4-4-exact128-hadamard #1][r39] (OPEN). In $G=(\mathbb Z/4\mathbb Z)^n$ the correct distinct-four-term criterion is $2d\ne0$, as $d=2$ yields $(0,2,0,2)$. Elsholtz and Pach ([paper][r152]) already proved the criterion and exact maximum 128 in dimension four. With $L$ the largest odd integer at most $n+1$, the general odd-circuit bound is $\alpha_4/4^n\le1/2-1/(2L)+\min(2^n,(n+1)^2)/(2L\cdot2^n)+1/2^{n+1}$. This gives density $33/64$ in dimension five (528) and $55/112$ in dimension six. The stronger finite argument gives at most **476** elements in dimension five, or 474 when a fiber exceeds 16. The independent graph search enumerated 76,856 rooted maximal cliques, of which 616 have size 11. The exact computation records 165 independent checks and 12 rejected fiber mutations. The pre-existing oracle replayed 61,440 ordered progressions, the rank-five test and the 13-normal SAT refutation, and all 18 manifest entries passed locally. The new argument is written with a Python check. The finite-group bound leaves the general interval problem open. main.tex, verify_fiber_bound.py, CHECKSUMS.sha256.
- The related Rényi atlas already has the correct groups: $(16,3)$ and $(16,13)$ have maxima 12 and 10, with 8 and 768 maximizers, and 3 and 7 cuts respectively. Independent check count 8,208, upstream oracle 14 groups and 68 cuts. Across the two return contributions and Rényi recheck the total is 88,855 independent checks (165 + 80,397 + 8,208 + 85), with 30 rejected mutations. The counts are historical local replays at the published revisions. See the existing atlas.

### [#242][r48] · Erdős–Straus unit fractions

[ground0 #48][r21] (OPEN). For $4/n=1/x+1/y+1/z$, the formal study gives multiplicative closure, 12 parametric identities eliminating 834 of the 840 classes modulo 840, leaving the six classical Mordell classes $1,121,169,289,361,529$. The 25 public Lean theorems certify the reduction and five hard-prime witnesses. The C11 scan covers 5,761,455 primes through $10^8$, including 179,468 in those six classes, with zero failures. Digest `886c66e1936ee1b9`. The larger mixed study reports 130 audited theorems, 5/5 kernel replays and 14/14 rejected mutations.

ErdosStrausReductionCert.lean, VerifyAxioms.lean, axioms_manifest.txt.

[ground0 #49][r23] (OPEN). The exact segmented scan covers all 455,052,511 primes at most $10^{10}$, including 14,215,707 hard-residue primes, with zero failures and maximum offset 77. Digest `0x3f74560d6738247f`. The five hardest witnesses have arbitrary-precision Python and independent C11 256-bit parity. The mixed study reports 18/18 rejected mutations and identical Python output across three interpreter modes.

[ground0 #50][r25] (MERGED). The merged formal study proves the least-denominator lower bound $4x>n$ for a positive triple with $x$ the least denominator and constructive identities for $n\ge2$ with $n\not\equiv1\pmod4$ under its formal predicate. The integer divisor search at $p=526681$ gives the first feasible offset corresponding to $4x-p=47>40$. 

These counts establish the stated bounded scans and algebraic reductions. The problem asks for distinct denominators for $n>2$. The submitted formal predicate and scans certify positive denominators; distinctness must be checked against that stronger formulation. The public problem page records an earlier numerical verification through $10^{18}$ by Mi and Du, so these smaller scans are reproducible independent checks. The universal question remains open.

### [#2][r50] · Minimum modulus of distinct covering systems

[math0 #95][r51] (MERGED), [covering-min-modulus #7][r52] (MERGED), [covering-min-modulus #11][r54], [covering-min-modulus #12][r55]. Hough disproved the unbounded-minimum-modulus conjecture in 2015. Balister et al. improved the upper bound to 616,000. Owens’s construction with minimum modulus 42 and Nielsen’s 40 are prior results. Our project prepares independent verification and a search for minimum modulus 43. The historical congruence lists have yet to be transcribed and independently certified. Two separate exact checkers (bitmap and recursive residue classes) passed six toy controls and refuse to infer coverage on exceeding their resource caps. Public record: README.md, methods-40-42.md, transcription-status.md.

### [#30][r57] · Maximum size of a Sidon set

[math0 #59][r58] (MERGED); [ground0 #50][r25] (MERGED). Erdős–Turán ask whether $h(N)=\sqrt N+O_\epsilon(N^\epsilon)$. The elementary distinct-difference counting bound is $k(k-1)\le2N$, with $N$ denoting span in the difference count. The study checks the Singer modular difference sets for $q=2,3,4$ in Lean and $q=2,3,4,5,7$ by exact rational computation, plus the size-four witness $\{0,1,4,9,11\}$ and sharpness at span 11. The mixed study has 21/21 audited empty-axiom theorems and 20/20 rejected negative controls. The subsequent ground0 study proves elementary Sidon inequalities $k(k-1)\le2\,\mathrm{span}$, $k^2\le4\,\mathrm{span}$ and $2|A+A|\le3(\mathrm{span}+1)$ in its stated hypotheses, with 81 audited theorems across all topics and 21/21 mutations. Singer's and Erdős–Turán's classical results precede this work, and the current asymptotic upper bounds are stronger than the elementary estimate.

### [#10][r60] · Prime plus powers of two

This is Grechuk’s known single integer exclusion from prime-plus-at-most-three-power representations, with repetitions allowed. It leaves the larger question open.

### [#319][r63] · Minimal signed zero-sum reciprocal sets

The pinned answer slot lacked dependence on $N$. Croot’s result gives the known lower bound $(1-1/e+o(1))N$ via Adenwalla; the actual extremal question remains open. The corrected upstream statement is in [formal-conjectures #7990][r151] (merged).

### [#367][r66] · Products of higher-full parts

Formalizes the stated known variant. The $r$-full part multiplies exactly the prime-power factors with valuation at least $r$. The main question is distinct.

### [#409][r69] · Iteration of $\varphi(n)+1$

The pinned answer slot lacked dependence on $n$. The iteration counts at 2 and 4 are 0 and 1. The genuine growth question remains open. The corrected upstream statement is in [formal-conjectures #8015][r155] (merged).

### [#503][r72] · Largest isosceles set

The scope and relationship are recorded in README.md. This entry records the connection to #1088.

### [#723][r73] · Orders of projective planes

Formalizes the classical Desarguesian construction of Veblen and Bussey. The converse prime-power conjecture remains open.

### [#750][r76] · Infinite chromatic number and independent sets

Independent formal proof of the classical shift-graph variant of Erdős–Hajnal, using truncated subtraction in the formal statement.

### [#775][r79] · Distinct maximal-clique sizes

Formal proof of the known Moon–Moser graph bound, with Spencer’s matching-order construction. Gao’s hypergraph result addresses the main question.

### [#816][r82] · Equal-degree endpoints at distance three

Formal proof of the known extremal example. Chen and Ma proved the main theorem and eventual uniqueness.

### [#834][r85] · Critical 3-uniform hypergraphs

Li’s 2025 construction answers the chromatic version. The Lean proof checks the three-colouring, edge and vertex criticality, and degree condition. The transversal interpretation is a separate question.

### [#835][r88] · Johnson graph chromatic number

Formalizes the known constant-weight-code bound of Johnson. The existence question over other $k>2$ is still open.

### [#1000][r91] · Diophantine approximation density

Both variants are known theorems of Erdős (1964), one first formalization in this catalogue and one independent proof. Haight solved the main question about the averages.

### [#1008][r93] · Large $C_4$-free subgraphs

Independent formal proof of the elementary weaker lower bound. Conlon, Fox and Sudakov proved the stronger $m^{2/3}$ result.

### [#1010][r96] · Triangles above the Turán threshold

Independent formal proof of Rademacher’s classical one-extra-edge theorem. The many-extra-edge theorem is due to Lovász–Simonovits and Nikiforov–Khadzhiivanov.

### [#1026][r99] · Weighted monotone subsequence

Independent formal proof of Cambie’s construction. The admissible constant multiplies the total sum divided by $\sqrt n$. The weighted Erdős–Szekeres theorem of Tidor, Wang and Yang and Wagner supplies the other inequality.

### [#1048][r102] · Diameter of polynomial lemniscates

For $n\ge1$, the component of $\{|z^n|\le1\}$ containing zero has diameter 2. Formalizes the classical example attaining the Erdős–Herzog–Piranian bound.

### [#1089][r105] · Distinct distances in the whole set

The scope and relationship are recorded in README.md. This entry records the connection to #1088.

### [#1098][r106] · Noncommuting graph clique bound

Independent formal proof of Neumann’s centre-index bound, from his 1976 work.

### [#1119][r109] · Erdős–Wetzel interpolation

Independent formal proof of the stated implication of Erdős’s 1964 theorem. The continuum-hypothesis direction is separate.

### [#1121][r112] · Covering nonseparable balls

Formal proof of the higher-dimensional Goodman–Goodman theorem (1945). Nonseparability means any hyperplane avoiding all balls puts their centres on one side.

### [#1136][r115] · Sets avoiding power-of-two sums

Three formalizations of known facts. Müller’s set is $\{n:n\equiv3\cdot2^i\pmod{2^{i+2}}\text{ for some }i\ge0\}$. The avoidance condition includes equal summands. Müller (2011) proved sharpness.

### [#1148][r117] · Difference of three squares

Formal proof of the known relaxed statement (natural-number truncated subtraction). The tighter bound by $n$ is distinct.

### [#1180][r120] · Reciprocals modulo primes

Refutes the defective version requiring one bound for all primes. The intended asymptotic question concerns sufficiently large primes depending on epsilon. Prior bounds are due to Shparlinski and others. The corrected upstream statement is in [formal-conjectures #7217][r156] (merged).

### [#1193][r123] · Additive representation functions

Independent Lean proofs of both literal parts (ordered pairs, zero included). The intended nontrivial question is distinct.

### [#1202][r125] · Sieve by half of each prime’s residue classes

The construction uses the 1,000 primes from 20,011 through 30,161 and deletes the upper half of each residue system. It exploits the missing large-$N$ threshold; for $N\ge5^{10}$ the construction fails. Price’s large-$N$ disproof independently resolves the original problem negatively. The catalogue reclassified this entry in PR 73. See [upstream issue 6702][r157] and [formal-conjectures #8125][r158].

### [#1208][r128] · Rainbow subsets, fixed dimension

The scope and relationship are recorded in README.md. This entry records the connection to #1088.

## Cross-repository and upstream collaboration

These links establish the geometric, algebraic and exact-verification inputs to the numbered questions, along with joint public mathematical work. The linked source index gives the related proof documents.

- [incentre-lattices #119][r159] (OPEN). Signless incidence and crystal identities used in the #217 velocity calculation. 
- [incentre-lattices #126][r160] (OPEN). Triangular coordinates and hull predicates used in #217. 
- [incentre-lattices #128][r149] (OPEN). Paired deletion and boundary-leaf inequality, with geometric-certificate hypotheses, relevant to #1084. 
- [incentre-lattices #106][r148] (OPEN), [head revision][r161]. Golay and close-packing root construction relevant to #1088 and #1084. 
- [incentre-lattices #130][r162] (OPEN). Exact prime and affine-cover arithmetic, a structural input for #203. 
- [continuum #81][r163] (OPEN). Gale duality and complementary signs used by #217. 
- [continuum #84][r150] (OPEN). Leech covering-angle shell moments, a geometric input for #1084. 
- [continuum #83][r164] (OPEN). Reciprocal root confinement as a spectral input for #1150. 
- [continuum #85][r165] (OPEN). Reciprocal polynomial and inertia methods relevant to spectral certificates. 
- [math0 #158][r166] (OPEN). Finite abelian character separation, related to the kernel-covering formulation of #203. 
- [math0 #159][r167] (OPEN). Minimum-support Farkas certificates, related dual arithmetic for #203. 
- [gfq-codes #21][r168] (OPEN). Exact Delsarte polynomial LP sharpness, related to #1088. 
- [gfq-codes #24][r169] (OPEN). Exact MacWilliams and Farkas LP tools, related to #1088. 
- [gfq-codes #27][r170] (OPEN). Qudit MacWilliams LP soundness and involution, related certificate methods. 
- [fractals #69][r171] (OPEN). Signed rational carry and valuation identities, related arithmetic tools for #317/#287. 
- [bayt-al-hikma #39][r172] (OPEN). Exact quadratic-unit chord coordinates, a cross-domain algebraic method. 
- [bi0 #6][r173] (OPEN). Exact binomial-LCM arithmetic related to the prime-power arguments. 
- [rigid-realizations #28][r31] (OPEN). Exact rigidity and stress-matrix methods for #217/#668. 
- [math0 #155][r174] (OPEN). Independent trifferent-code puncture certification, related to the code-shortening methods of #1088. 
- [point-charges #26][r175] (MERGED). Related rigidity and geometric certificate methods. .
- [point-charges #43][r176] (OPEN). Related exact geometric calculations. 
- [point-charges #45][r177] (OPEN). Related exact geometric calculations. 
- [math0 #102][r45] (MERGED). Classical circulant and complex Hadamard proofs supporting the spectral comparison of #1150. 

### Joint and upstream contributions

- [math0 #146][r178] (OPEN) — joint work by Cinna Davis and Ahraz Arifuddin. For every $t\ge1$ and nonempty $H\subseteq\{7t-2,7t,7t+2\}$, the packing density avoiding $\{1,3,4\}\cup H$ is $2t/(7t+1)$. The winding theorem gives $(m-1)\lfloor m/2\rfloor$ exceptions at gap $2m$ and unbounded winning winding at odd gaps. The second permanental compound has variance coefficient at least $7/20$ under the stated hypotheses; the mixed-grid argument gives sharp minimal covers. The certificate records 6,483 gap cases, 66 graph certificates, 6,363 graph states, 199 matrices, 26,752 assignments and 27,136 coefficients. Three isolated modes reproduced both certificates, and four altered certificates were rejected. 
- [solved-conjectures #2574][r179] (MERGED). Three forbidden-distance windings, even/odd gap exceptions. 
- [solved-conjectures #2575][r180] (MERGED). Tight-period obstruction and exact density with extra forbidden distances. 
- [solved-conjectures #2576][r181] (MERGED). Permanental-compound norm inequality and variance coefficient. 
- [solved-conjectures #2577][r182] (MERGED). Saxton–Yu capacity theorem and mixed-grid covers. 
- [alpoge-lean-deobfuscated #594][r183] (MERGED) gives a reading guide to local concentration in the Erdős–Szemerédi argument, with source-line cross-references.  The related [math0 #97][r184] (OPEN) preserves 41 upstream unproved statements, including . They are reference statements and carry no proof claim.
- External [solved-conjectures #2580][r185] contains a submitted formal endpoint for #176. The submitted endpoint is an external claim pending review.

## Active / next open targets

- [#203][r16] — submitted obstruction in [math0 #166][r17]. Finite covering existence and the general compositeness question remain open.
- [#1084][r20] — [incentre-lattices #134][r186] gives explicit surface-order bounds. The unrestricted sharp constants remain open.
- [#668][r30] — [incentre-lattices #134][r186] gives finite congruence counts and flexible near-maximizers. The asymptotic number of exact maximizers remains open.
- [#1150][r42] — previously resolved negatively; the new work certifies finite order-16 cases.
- [#307][r47] — improved prime-count split bounds submitted for review.
- [#217][r6], [#1088][r2], [#317][r10] and [#287][r14] — continue beyond the precise scopes of the submitted theorems.
- [#142][r33] — dimension-five four-term progression-free maximum and interval asymptotics remain open. Extend the exact rational LP work and the kernel-checked finite cases.

When a result changes, update its row and subsection together, with the exact new theorem, scope, verification count, PR state and full revision pin. Record which counts are shared by multiple problems. A proof of a statement at a historical revision retains that revision's scope.

## Source and revision index

The [expanded proof, verifier and certificate index](https://github.com/Foundation-0/math0/issues/167#issuecomment-7832564055) and [public PR revision/check register](https://github.com/Foundation-0/math0/issues/167#issuecomment-7832565865) are attached below, including the historical covering-system preparation, formal-claims inventory and classical finite-colouring certificates. The primary links in the table and each mathematical account are pinned independently.


[r1]: https://www.erdosproblems.com/
[r2]: https://www.erdosproblems.com/1088
[r3]: https://github.com/Foundation-0/math0/pull/164
[r4]: https://github.com/Foundation-0/math0/tree/feat/erdos-1088-lattice-rainbow-k4
[r5]: https://github.com/Foundation-0/math0/blob/93cddbe684a9bcc852f4fc54916122fcab39f6da/studies/erdos_1088/README.md
[r6]: https://www.erdosproblems.com/217
[r7]: https://github.com/Foundation-0/incentre-lattices/pull/133
[r8]: https://github.com/Foundation-0/incentre-lattices/tree/feat/erdos-217-eisenstein-rigidity
[r9]: https://github.com/Foundation-0/incentre-lattices/blob/d2fd849051763d4aad03eb1f242739f82b3109a4/studies/erdos_217/README.md
[r10]: https://www.erdosproblems.com/317
[r11]: https://github.com/Foundation-0/math0/pull/165
[r12]: https://github.com/Foundation-0/math0/tree/feat/erdos-317-287-harmonic-obstructions
[r13]: https://github.com/Foundation-0/math0/blob/9b5eb44095085d281cb025e886f1e7b29e34d6e6/studies/erdos_317_287/SIGNED.md
[r14]: https://www.erdosproblems.com/287
[r15]: https://github.com/Foundation-0/math0/blob/9b5eb44095085d281cb025e886f1e7b29e34d6e6/studies/erdos_317_287/GAPS.md
[r16]: https://www.erdosproblems.com/203
[r17]: https://github.com/Foundation-0/math0/pull/166
[r18]: https://github.com/Foundation-0/math0/tree/feat/erdos-203-2d-kernel-covering
[r19]: https://github.com/Foundation-0/math0/blob/47e65815a665e98c7a766b9cf9d7eec0d9019972/erdos_203/README.md
[r20]: https://www.erdosproblems.com/1084
[r21]: https://github.com/Foundation-0/ground0/pull/48
[r22]: https://github.com/Foundation-0/ground0/tree/feat/frontier-math-certificates-w1
[r23]: https://github.com/Foundation-0/ground0/pull/49
[r24]: https://github.com/Foundation-0/ground0/tree/feat/frontier-math-certificates-w2
[r25]: https://github.com/Foundation-0/ground0/pull/50
[r26]: https://github.com/Foundation-0/ground0/tree/main
[r27]: https://github.com/Foundation-0/ground0/pull/51
[r30]: https://www.erdosproblems.com/668
[r31]: https://github.com/Foundation-0/rigid-realizations/pull/28
[r33]: https://www.erdosproblems.com/142
[r34]: https://github.com/Foundation-0/math0/pull/1
[r35]: https://github.com/Foundation-0/math0/tree/main
[r36]: https://github.com/Foundation-0/math0/pull/73
[r37]: https://github.com/Foundation-0/quotient-lp-bounds/pull/15
[r38]: https://github.com/Foundation-0/quotient-lp-bounds/tree/main
[r39]: https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1
[r40]: https://github.com/ahrazzle/erdos142-z4-4-exact128-hadamard/tree/fiber-density
[r41]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos142_erdos_142.lean
[r42]: https://www.erdosproblems.com/1150
[r43]: https://github.com/0thernes/barker-hadamard-frontier/pull/1
[r44]: https://github.com/ahrazzle/barker-hadamard-frontier/tree/order-16-row-energies
[r45]: https://github.com/Foundation-0/math0/pull/102
[r46]: https://github.com/0thernes/barker-hadamard-frontier/blob/060e401839d5fa35a0dc419d3f24be0975251179/examples/README.md
[r47]: https://www.erdosproblems.com/307
[r48]: https://www.erdosproblems.com/242
[r49]: https://github.com/Foundation-0/ground0/blob/ec2416562ec0fa8cfaa7a74afd22f287fc3a65e4/studies/frontier-math-certificates-w2/README.md
[r50]: https://www.erdosproblems.com/2
[r51]: https://github.com/Foundation-0/math0/pull/95
[r52]: https://github.com/Foundation-0/covering-min-modulus/pull/7
[r53]: https://github.com/Foundation-0/covering-min-modulus/tree/main
[r54]: https://github.com/Foundation-0/covering-min-modulus/pull/11
[r55]: https://github.com/Foundation-0/covering-min-modulus/pull/12
[r56]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/projects/covering-min-modulus/README.md
[r57]: https://www.erdosproblems.com/30
[r58]: https://github.com/Foundation-0/math0/pull/59
[r59]: https://github.com/Foundation-0/math0/blob/72b65e0ccd79ba246e37da29c311c2c77c338103/studies/sidon-gramian-heritage/ConjecturesAndHeritage.lean
[r60]: https://www.erdosproblems.com/10
[r61]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos10_erdos_10_variants_grechuk_example.lean
[r62]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos10-erdos-10-variants-grechuk-example/README.md
[r63]: https://www.erdosproblems.com/319
[r64]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos319_erdos_319.lean
[r65]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos319-erdos-319/README.md
[r66]: https://www.erdosproblems.com/367
[r67]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos367_erdos_367_variants_higher_full_parts.lean
[r68]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos367-erdos-367-variants-higher-full-parts/README.md
[r69]: https://www.erdosproblems.com/409
[r70]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos409_erdos_409_parts_i.lean
[r71]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos409-erdos-409-parts-i/README.md
[r72]: https://www.erdosproblems.com/503
[r73]: https://www.erdosproblems.com/723
[r74]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos723_erdos_723_variants_prime_power_is_projplane_order.lean
[r75]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos723-erdos-723-variants-prime-power-is-projplane-order/README.md
[r76]: https://www.erdosproblems.com/750
[r77]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos750_erdos_750_variants_c_gt_quarter.lean
[r78]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos750-erdos-750-variants-c-gt-quarter/README.md
[r79]: https://www.erdosproblems.com/775
[r80]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos775_erdos_775_variants_moon_moser.lean
[r81]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos775-erdos-775-variants-moon-moser/README.md
[r82]: https://www.erdosproblems.com/816
[r83]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos816_erdos_816_variants_complete_bipartite.lean
[r84]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos816-erdos-816-variants-complete-bipartite/README.md
[r85]: https://www.erdosproblems.com/834
[r86]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos834_erdos_834_parts_ii.lean
[r87]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos834-erdos-834-parts-ii/README.md
[r88]: https://www.erdosproblems.com/835
[r89]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos835_johnsonGraph_18_9_chromaticNumber.lean
[r90]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos835-johnsongraph-18-9-chromaticnumber/README.md
[r91]: https://www.erdosproblems.com/1000
[r92]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1000_erdos_1000_variants_limsup_eq_one.lean
[r93]: https://www.erdosproblems.com/1008
[r94]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1008_erdos_1008_variants_lower_bound.lean
[r95]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1008-erdos-1008-variants-lower-bound/README.md
[r96]: https://www.erdosproblems.com/1010
[r97]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1010_erdos_1010_variants_rademacher.lean
[r98]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1010-erdos-1010-variants-rademacher/README.md
[r99]: https://www.erdosproblems.com/1026
[r100]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1026_erdos_1026_variants_upper_bound.lean
[r101]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1026-erdos-1026-variants-upper-bound/README.md
[r102]: https://www.erdosproblems.com/1048
[r103]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1048_erdos_1048_variants_diam_ge_two_is_best.lean
[r104]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1048-erdos-1048-variants-diam-ge-two-is-best/README.md
[r105]: https://www.erdosproblems.com/1089
[r106]: https://www.erdosproblems.com/1098
[r107]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1098_erdos_1098_variants_upper_bound.lean
[r108]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1098-erdos-1098-variants-upper-bound/README.md
[r109]: https://www.erdosproblems.com/1119
[r110]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1119_erdos_1119_variants_erdos_wetzel.lean
[r111]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1119-erdos-1119-variants-erdos-wetzel/README.md
[r112]: https://www.erdosproblems.com/1121
[r113]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1121_erdos_1121_variants_higher_dimension.lean
[r114]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1121-erdos-1121-variants-higher-dimension/README.md
[r115]: https://www.erdosproblems.com/1136
[r116]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1136_erdos_1136_variants_mueller.lean
[r117]: https://www.erdosproblems.com/1148
[r118]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1148_erdos_1148_variants_weaker.lean
[r119]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1148-erdos-1148-variants-weaker/README.md
[r120]: https://www.erdosproblems.com/1180
[r121]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1180_erdos_1180_variants_optimal.lean
[r122]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/erdos1180-erdos-1180-variants-optimal/README.md
[r123]: https://www.erdosproblems.com/1193
[r124]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/ErdosProblems/Erdos1193_erdos_1193_parts_i.lean
[r125]: https://www.erdosproblems.com/1202
[r126]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/lean/Math0/GreensOpenProblems/Green44_green_44.lean
[r127]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/results/green44-green-44/README.md
[r128]: https://www.erdosproblems.com/1208
[r129]: https://github.com/Foundation-0/math0/pull/72
[r130]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/catalog.json
[r131]: https://github.com/Foundation-0/math0/blob/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/RESULTS.md
[r132]: https://github.com/Foundation-0/math0/actions/runs/40919245702
[r133]: https://hexagonmath.org/pdf/2611.00766v1
[r134]: https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex
[r135]: https://arxiv.org/abs/2510.10869
[r136]: https://arxiv.org/abs/1610.07836
[r137]: https://www.erdosproblems.com/forum/thread/217#post-8735
[r138]: https://arxiv.org/abs/2611.03688
[r139]: https://hexagonmath.org/2612.02041v1
[r140]: https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals
[r141]: https://doi.org/10.5281/zenodo.25079898
[r142]: https://hexagonmath.org/2612.00039v1
[r143]: https://www.erdosproblems.com/forum/discuss/203
[r144]: https://github.com/veljjanoski/erdos203
[r145]: https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools
[r146]: https://arxiv.org/abs/2211.01417
[r148]: https://github.com/Foundation-0/incentre-lattices/pull/106
[r149]: https://github.com/Foundation-0/incentre-lattices/pull/128
[r150]: https://github.com/Foundation-0/continuum/pull/84
[r151]: https://github.com/google-deepmind/formal-conjectures/pull/7990
[r152]: https://arxiv.org/pdf/1903.08266
[r153]: https://neilsloane.com/hadamard/
[r154]: https://github.com/KenWuqianghao/kenwu-lab/blob/colt-hadamard-boosting-gap-v1/results/colt-hadamard-boosting-gap/NUMBERS.md
[r155]: https://github.com/google-deepmind/formal-conjectures/pull/8015
[r156]: https://github.com/google-deepmind/formal-conjectures/pull/7217
[r157]: https://github.com/google-deepmind/formal-conjectures/issues/6702
[r158]: https://github.com/google-deepmind/formal-conjectures/pull/8125
[r159]: https://github.com/Foundation-0/incentre-lattices/pull/119
[r160]: https://github.com/Foundation-0/incentre-lattices/pull/126
[r161]: https://github.com/Foundation-0/incentre-lattices/commit/3675c28169109d184bf538853cbc730c5ab82a89
[r162]: https://github.com/Foundation-0/incentre-lattices/pull/130
[r163]: https://github.com/Foundation-0/continuum/pull/81
[r164]: https://github.com/Foundation-0/continuum/pull/83
[r165]: https://github.com/Foundation-0/continuum/pull/85
[r166]: https://github.com/Foundation-0/math0/pull/158
[r167]: https://github.com/Foundation-0/math0/pull/159
[r168]: https://github.com/Foundation-0/gfq-codes/pull/21
[r169]: https://github.com/Foundation-0/gfq-codes/pull/24
[r170]: https://github.com/Foundation-0/gfq-codes/pull/27
[r171]: https://github.com/Foundation-0/fractals/pull/69
[r172]: https://github.com/Foundation-0/bayt-al-hikma/pull/39
[r173]: https://github.com/Foundation-0/bi0/pull/6
[r174]: https://github.com/Foundation-0/math0/pull/155
[r175]: https://github.com/Foundation-0/point-charges/pull/26
[r176]: https://github.com/Foundation-0/point-charges/pull/43
[r177]: https://github.com/Foundation-0/point-charges/pull/45
[r178]: https://github.com/Foundation-0/math0/pull/146
[r179]: https://github.com/1337isnot1337/solved-conjectures/pull/2574
[r180]: https://github.com/1337isnot1337/solved-conjectures/pull/2575
[r181]: https://github.com/1337isnot1337/solved-conjectures/pull/2576
[r182]: https://github.com/1337isnot1337/solved-conjectures/pull/2577
[r183]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/594
[r184]: https://github.com/Foundation-0/math0/pull/97
[r185]: https://github.com/1337isnot1337/solved-conjectures/pull/2580
[r186]: https://github.com/Foundation-0/incentre-lattices/pull/134
[r187]: https://github.com/Foundation-0/incentre-lattices/tree/feat/erdos-1084-668-kissing-leaf-defect
[r188]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/surface.md
[r189]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/plane.md
[r190]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/verify.py
[r191]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/CERT.json
[r192]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/contact3.md
[r193]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/lattice.md
[r194]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/extension.md
[r195]: https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/motion.md
[r196]: https://arxiv.org/pdf/2412.11914v2
[r197]: https://arxiv.org/abs/1210.5756
[r198]: https://arxiv.org/pdf/1601.00145
[r199]: https://arxiv.org/abs/2609.31331
