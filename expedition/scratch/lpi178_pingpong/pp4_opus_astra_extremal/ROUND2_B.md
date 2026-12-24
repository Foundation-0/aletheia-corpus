# ROUND 2 B — Track 1B

## 1. What Round 3 can use immediately

**Ready for synthesis.** The standalone file passed Lean 4.36.0 with warnings as errors and both ordinary and fresh kernel replay. The 53-theorem audit found only subsets of `[propext, Classical.choice, Quot.sound]`. The three isolated Python runs produced byte-identical output. Logs and file hashes are in §7.

The main result is **the exact minimum for ten rows at every width and every target size at least two**, including a separate small-width law. We also have the exact minimum for twelve rows at every width at least twelve, a universal even-row lower bound, and a characterization of rectangle minimizers. For the two long-width ranges **every rectangle minimizer simultaneously minimizes every higher multiplicity**.

Use `work/EvenRowBipartiteRamsey.lean` and `work/verify_even_row_bipartite_ramsey.py` as the single-file pair. The Lean file has one import, `Init`. It combines the separately tested modules `EvenRows.lean`, `HingeIff.lean`, `TenExact.lean`, `TenAll.lean`, `TwelveExact.lean` and two optimality corollaries. It reuses basic list and binomial lemmas from the Wave 10 eight-row development. It supersedes the Round 1 Lean prototype. The parameter `t` in Lean denotes **target size t+2**. Grid entries are Boolean functions on row numbers, with only rows 0 through 2k−1 read. Repeated columns are allowed.

| Lean declaration under EvenRows | Scope |
|---|---|
| `oddBound` | All even row counts, odd width, arbitrary centre. Includes the parity increment. |
| `formulaBound` | All k,n,t. The computable anchor formula below is a lower bound, attained by every grid with the indicated profile. |
| `iffProfile`, `all_iff_rectangles` | For a positive anchor, rectangle equality is equivalent to the three-level profile and forces equality at all target sizes. |
| `nextBound` | For odd n, cost₂ + K ≤ 3 cost₃ + N. This closes the exceptional ten-by-nine case. |
| `Ten.exactTenAll` | All n ≥ 0, all target sizes ≥ 2. |
| `Twelve.exactTwelve` | All n ≥ 12, all target sizes ≥ 2. |
| `Ten.optimal_iff`, `Twelve.optimal_iff` | For n ≥ 10 and n ≥ 12 respectively, being a rectangle minimizer is equivalent to simultaneous optimality. |

The general constructive upper bound in §6 is a **paper proof with an exact implementation**. Keep it separate from the Lean-certified claims. In particular, exactness for all k at all n ≥ 2k remains open here. I have no evidence for a world record and make no priority claim.

## 2. Statement and numerical values

Use mathematical t ≥ 2 below. Write K = k(k−1), N = 2k(2k−1), P = 4k−2, nK = Nq+s, 0 ≤ s < N. Put F = N C(q,t) + s C(q,t−1).

For ten rows and n ≥ 10, add the following to F, taking the omitted residues as zero.

| n mod 18 | correction |
|---|---|
| 5 | 6 C(q−1,t−2) |
| 9 | 10 C(q−1,t−2) |
| 13 | 6 C(q,t−2) |

For **n = 0,…,9**, the ten-row rectangle minima are **0,0,0,4,8,20,30,54,72,104** in order. All higher minima vanish except **M₁₀(9,3) = 12**. One seed at each width realizes all these minima.

For twelve rows and n ≥ 12 the corrections are as follows.

| n mod 22 | correction |
|---|---|
| 5 | 6 C(q−1,t−2) |
| 9 | 12 C(q−1,t−2) |
| 13 | 12 C(q,t−2) |
| 17 | 6 C(q,t−2) |

The equivalent form used in Lean avoids negative binomial indices. Choose a = q−1 (truncated at zero) when n is odd and s < K, otherwise a = q. For odd n put

    e = max(0, (nK + K + 2 [k and a+1 odd] − N(a+1))/2).

Put e = 0 for even n. Then the lower bound is

    N C(a,t) + (nK − Na) C(a,t−1) + e C(a,t−2).

For k=5 the e values at residues 5,9,13 are 16,10,6. For k=6 they are 24,18,12,6. In particular e is generally different from the coefficient of the correction to F. The specific Lean specializations define their anchors and e by residue and prove the required inequalities directly for all n. Translation to F uses Pascal's identity. The algebraic translation to the general j-expression is given below.

## 3. Attack on L0–L5

L0, L1 and the convex support inequality are sound. In Lean, `balance` proves the strict equality case at every k by applying a one-sided sharpened tangent to the two class sizes. Summing over columns gives `mass`, with rigidity. There is no need for a finite cap on the row count. At q=0 use the anchor a=0. For k≥2, the condition q=0 and n odd and s<K is impossible, since positive n gives nK≥K. The binomial recursion handles t beyond the width.

Write Z(m) = Σ(x−m)⁺ over the N loads. For a pair R,B and d = R+B−2m, the exact maximum in L3 is correct. In particular 2((R−m)⁺+(B−m)⁺)−d = |R−m|+|B−m|. On an odd-width majority split a same-class pair contributes at least one to the right-hand side, even for highly unbalanced row degrees. On a cross pair the contribution vanishes **only** when R=B=m. Thus

    Nm + 2Z(m) ≥ nK + K.

Equality requires balanced columns, a split into two k-sets and cross values m. These three consequences suffice.

**Parity shortcut.** Total red codegree across the cut equals m k² in the equality case. A balanced column with u red rows on the first side contributes u(k−u), always even when k is odd. Thus equality is impossible for odd k and odd m. Both sides are even, so the right-hand side gains **two**. This is `cut_even`, `cut_odd`, `incompatible` and `oddBound` in Lean. No regular-graph machinery and no near-half row rigidity are required. The aggregate profile in isolation loses the cut information. For example at k=5,n=23 the unbumped counts are 5,70,15 at 4,5,6, satisfying both mass and the unbumped hinge equation. The cut rules out that pattern.

**Mirror correction.** For n = uP+4j+1, j=0,…,k−1, use a single centre m = (k−1)u+j. Then nK−Nm = k(k−1−2j). If 2j≤k−1 this is s, with m=q. Otherwise it is s−N, with m=q+1. At equality without the bump the within-class graph of high pairs has degree **k−1−j in both cases**. The low-pair graph has degree j. Reversing high and low in the mirror changes which graph is named. The cross codegree is always m. The parity test k,m odd is exactly k,j odd. This gives high count k(k−1−j)+ε and low count kj+ε around m, with ε=[k,j odd]. The smaller count gives the correction coefficient k min(j,k−1−j)+ε; the endpoints have no correction. For residues 4j+3 one has s/k=3k−3−2j with 0≤j≤k−2, strictly between K/k and (N−K)/k. Neither centre improves the ordinary bound. The first correction occurs at six rows. Eight rows is the first case with *two* classes. A positive coefficient need not give a positive correction if its binomial factor vanishes.

**Stronger equality test.** For t=2 the support inequality is strict outside [a,a+2]. Its mass slope is a and its hinge slope is 1. When a>0, equality forces exact mass, exact hinge and all loads in that interval. This is the converse missing in Round 1. Conversely the three conditions force equality for every t. The positivity condition matters, since for example the zero rectangle count at small n need not force balance.

## 4. Small-width obstruction and its resolution

Transposing the grid preserves the rectangle count. On the transposed side its load mass is at least T = 2k(C(⌊n/2⌋,2)+C(⌈n/2⌉,2)) over D=n(n−1) slots. For n≥2 let T=Dw+v. The transpose bound D C(w,2)+vw can strictly exceed the row formula.

| k,n | proposed row value at t=2 | transpose lower bound |
|---|---:|---:|
| 5,9 | 100 | 104 |
| 6,11 | 264 | 270 |
| 7,13 | 568 | 576 |
| 8,15 | 1080 | 1092 |
| 9,17 | 1872 | 1888 |

In fact **every k≥4 fails at n=2k−1**. There, T=2k(k−1)², D=2(k−1)(2k−1), w=⌊k(k−1)/(2k−1)⌋ and q=⌊(k−1)/2⌋. For k=2h both floors are h−1. For k=2h+1 both are h, and the row correction is kh+(h mod 2). Substituting into the two rectangle bounds, the transpose bound exceeds the row formula by h(h−1) for k=2h and by h²−(h mod 2) for k=2h+1. Hence a threshold of 2k, if true, would be best possible for every k≥4. This calculation is on paper. It does not refute n≥2k. At ten rows and n<10 it suffices to take max(0,T−D,2T−3D). This gives the rectangle values in §2.

**Second operator.** C(x,2)−3 C(x,3) ≤ [x=2]. At least K pairs on an odd-width grid have different red and blue codegrees, so at most N−K loads can equal 2. Thus at ten rows and width nine, 104+20 ≤ 3 cost₃ + 90, giving cost₃ ≥ 12. The masks

    [31,227,364,436,472,625,653,810,838]

have exactly two zeros, eight ones, 68 twos and twelve threes. This attains both 104 and 12 and gives zero for t≥4. In general C(x,t)−(t+1)C(x,t+1) ≤ [x=t] gives the analogous adjacent-size inequality on paper. Only the 2→3 case was needed in Lean.

## 5. Witness search and audit

`r2_search.py` fixes the red Gram data and recursively splits groups of identical column prefixes while extending rows. For k=6,n=17 take row weights 9 on A and 8 on B. The first six rows have red pair intersections 4 plus a perfect matching, the last six have 3 plus a perfect matching, all cross pairs have 4. The following 12-bit column masks close the remaining seed gap.

    [3760,1000,3412,828,3130,2278,1806,222,1241,437,2637,3117,1379,2835,627,2443,1671]

The histogram is 24 threes, 102 fours and 6 fives. Widths 14,16,20,21 come from the completed `scratch_r1/k6_small_free.log`. The remaining twelve-row data come from `k6_sym.json`. The ten-row long seeds come from `work/k5_seeds.json`. `r2_exact.py` checks all hinge values of every seed and writes the long-width modules. `r2_short.py` finds the short-width ten-row seeds by extending balanced masks under transpose intersection constraints. `r2_standalone.py` assembles the combined file. Seed searches are unnecessary for verification.

The original CP-SAT `bump` option ends in `pass` and never changes the profile. Its `INFEASIBLE` or `UNKNOWN` statuses cannot establish strict bounds on unrestricted colourings. The symmetric search simultaneously restricts targets and column orbits. In fact k=7,n=26 has a uniform Paley design with p=13 despite that search's reported infeasibility. I stopped a separate slow k=7,n=17 fixed-graph run without a conclusion. No assertion about nonexistence follows.

The two Round 1 implementations of the parity correction share the assumed residue rule. To avoid circular agreement, `r2_audit.py` instead takes second differences of the hinge envelope

    H(m) = max(0, nK−Nm, (nK−Nm+K)/2 + [k,m odd] if n odd).

For each actual load x, the second difference of (x−m)⁺ in m is the point mass at x. This independently recovers the predicted histogram, including the zero count. The script checks 54,264 pair/centre combinations, 230,211 formula comparisons for k=2,…,66 including q=0 and t>n, and 326,215 exhaustive column multisets (four rows through n=7, six through n=3, eight through n=2). All hinge inequalities pass. The separate standalone verifier reads the seed tables directly from Lean and checks 12,475 constructed (k,n,t) cases including five periods, the small widths, a damaged block, and bump controls. All new tests use integer arithmetic and explicit failures.

## 6. General upper bound with an explicit polynomial threshold

**Paper theorem.** For every k≥2 the row formula holds simultaneously for all t≥2 once n≥n₀(k), with the following entirely elementary O(k⁴) threshold. No signed-design theorem, conjectural Hadamard matrix, search oracle or prime hypothesis is needed. Write

    L = least power of two strictly exceeding k,   H = (2k−1)L,
    r = 2k−2,   M = C(r,2),   U = 2(M+r−1),   W = 6M(k+3),
    n₀(k) = H (U + ⌊W/(k−1)⌋).

The implementation is `work/r2_design.py`. This threshold is deliberately conservative. It is enough to construct the target for the width b = n mod H using signed columns and then to absorb the negative coefficients into at most ⌊n/H⌋ uniform blocks.

### 6.1. Degree-compatible targets without Havel–Hakimi

In this section use b in place of n in all parameters. Let A,B be the two k-sets. Prescribe red row weights dᵢ = ⌈b/2⌉ in A and ⌊b/2⌋ in B. We specify R. The blue values are b−dᵢ−dⱼ+Rᵢⱼ.

* **Even b.** Take R=q plus the edges of a β-regular graph on 2k vertices, β=((k−1)b/2) mod (2k−1). Use circular steps 1 through ⌊β/2⌋ in both directions, plus the diametrical matching for odd β.
* **b mod P = 4j+3.** Put R=q+1 within A, q within B, and q plus a g-regular bipartite graph across the cut, with g=k−1−j. Take g distinct cyclic shifts of the identity.
* **b mod P = 4j+1, endpoints included.** Put m=(k−1)⌊b/P⌋+j, h=k−1−j and ε=[kh odd]. Take the same graph on each half with degree sequence (h−ε,h,…,h). Start with circular steps 1 through ⌊h/2⌋. For odd h and even k add the opposite matching. For odd h and odd k add pairs (i,i+⌊k/2⌋), i=1,…,⌊k/2⌋, labelling vertices 0,…,k−1. This leaves vertex zero uncovered and uses a new distance since h≤k−2. Put R=m+edge within A, m−1+edge within B, and m across the cut except for an increment ε at (0,0). This one construction works on both sides of the mirror. In particular m=0 at b=1 is harmless because the within-half graph is complete.

In every case Σ dᵢ=kb and Σ_{j≠i}Rᵢⱼ=(k−1)dᵢ. For the third case the A sum is (2k−1)m+h=(k−1)(b+1)/2 and the B sum is smaller by k−1. Each within-half edge contributes one high and one centre load, each nonedge one low and one centre, and the exceptional cross pair contributes two highs instead of two centres. This gives exactly the high and low counts of §3. In the first two cases all loads are q or q+1 and the mass identity fixes their counts. The target at b+H is the target at b shifted by (k−1)L/2 on each pair in both colours. All graph decisions are unchanged since H is a multiple of P and (k−1)H/P is even for odd k.

### 6.2. Elementary saturation including the row and length coordinates

For any integral triple (R,d,b) satisfying the two displayed degree identities, start with b signed copies of a fixed k-set. Correct d by swaps (T∪{a})−(T∪{b'}) for a disjoint (k−1)-set T. The row errors sum to zero, so these swaps suffice. The remaining red edge error has zero sums at every vertex.

A square ab+cd−ac−bd on four distinct vertices is the pair projection of

    (T∪{a,b}) + (T∪{c,d}) − (T∪{a,c}) − (T∪{b,d}),

where |T|=k−2 and T avoids all four vertices. This move has zero length and row changes. Such T exists even for k=2. Fix pivots u,v. Eliminate each nonpivot edge ij once by ij+uv−iu−jv. All remaining nonpivot vertex equations say zᵢᵤ=−zᵢᵥ. Adding the two pivot equations yields 2zᵤᵥ=0, and then Σᵢ zᵢᵤ=0. With one nonpivot w fixed, use iu+wv−iv−wu to kill zᵢᵤ for every i≠w. The last errors vanish automatically. This proves saturation in the augmented coordinates. A single swap alone cannot isolate one edge difference because it changes every pair touching the common T.

### 6.3. A uniform block containing many copies of any prescribed column

Factor K₂ₖ into 2k−1 perfect matchings, at least k−1 of which run between A and B. Use the k−1 nonzero cyclic shifts across the cut. For even k use the zero shift too, then factor each Kₖ internally in parallel by the circle method (fix one vertex, rotate the other k−1). For odd k use one near-perfect matching on each side leaving the same label j unmatched, pair these leftover vertices, and let j range over all labels. The within-half pairs are j±s for 1≤s≤(k−1)/2. Each edge occurs exactly once.

For each matching, orient the pairs, giving the A endpoint first on cross matchings. Label the k pairs by distinct nonzero binary vectors of dimension log₂ L. For each index vector z take the transversal selecting the endpoint given by the dot product of z with the label, modulo two. The binary vectors give balanced bits. Two distinct nonzero labels are linearly independent, so all four joint values occur L/4 times. Thus each pair of rows occurs in red and in blue (2k−2)L/4 times, since the rows are matched together once. The resulting H-column block has at least k−1 copies of A at zero indices. Permuting rows gives this multiplicity for any requested k-set. This proves existence at period H, without claiming the minimal length P.

### 6.4. Quantifying cancellation

Write b=fL+t₀, 0≤t₀<L. Use f complete matching families of §6.3, then ⌊t₀/2⌋ pairs of complementary columns A,B and a final A when t₀ is odd. This has the required row weights. For each edge let μ(z)=z(k−1)/P. The f complete families give either fL/4 or (f−1)L/4 red occurrences, within L/4 of μ(fL). The tail gives between 0 and ⌈t₀/2⌉, within L/4+1 of μ(t₀) since t₀≤L−1≤2k−1. The target differs from μ(b) by at most 2. Thus the initial integer edge error has magnitude at most D=L/2+3≤k+3.

The M first-stage squares have coefficients of magnitude ≤D. Each remaining iu error has magnitude ≤rD by the triangle inequality over at most r−1 first-stage incident edges and its original error. There are r−1 second-stage squares and each uses the fixed w. Other second-stage operations do not touch the next iu. Each square subtracts at most two distinct column types with multiplicity the absolute coefficient. Therefore the total negative mass is at most 2D(M+r(r−1))≤W, supported on at most U types. For every negative coefficient −c add ⌈c/(k−1)⌉ uniform blocks containing that type with multiplicity ≥k−1. This uses at most U+⌊W/(k−1)⌋ blocks. Add arbitrary uniform blocks up to ⌊n/H⌋. The resulting nonnegative multiset has width n and the correct target, proving the theorem.

**Convex-order corollary on paper.** The same target minimizes the sum of any common nondecreasing discretely convex function of the loads. Indeed the three-level profile has all hinges equal to H(m) from §5. At the central hinge this is the sharp formula, and outside it the mass or zero bound is attained. For a two-level profile every integer hinge is already tight by mass or zero. Now write f(x) as f(0)+xΔf(0)+Σ_{m≥1}(x−m)⁺Δ²f(m−1). Every nonconstant coefficient is nonnegative. Together with §6 this is an eventual universal classification for all these costs. In particular for rectangles, at all n≥n₀(k) the ordinary two-level bound is sharp **iff** n mod P avoids 4j+1 for 1≤j≤k−2.

The standard-library implementation checks all H residues at k=2,…,7, including actual cancellation and recomputation of the entire resulting red pair matrix. For k=8,…,20 it checks seven signed examples and one full cancellation per k as well as each uniform block. See `r2_design.log`. The program can emit actual columns with `python3 r2_design.py --emit 7 84656`. This is a large witness, so redirect output when using it.

## 7. Reproduction and scope for Round 3

Run inside `work/` with the pinned toolchain.

```bash
export LEAN_PATH=.
lean --version
lean -j2 -DwarningAsError=true -o EvenRowBipartiteRamsey.olean EvenRowBipartiteRamsey.lean
leanchecker -v EvenRowBipartiteRamsey
leanchecker --fresh -v EvenRowBipartiteRamsey
python3 -I -B verify_even_row_bipartite_ramsey.py
python3 -I -O -B verify_even_row_bipartite_ramsey.py
python3 -I -B -W error verify_even_row_bipartite_ramsey.py
python3 -I -B r2_quality.py
python3 -B r2_audit.py
python3 -B r2_design.py
```

The audit `r2_quality.py` reads the compiled standalone module, checks all 53 axiom lists, checks the Round 2 Python ASTs for floats, true division and bare assertions, and compares three verifier runs. Results are in `r2_quality.log` and `r2_axioms.log`. SHA-256 from `r2_hashes.txt` follows.

```text
9f39ec3347d8ca7f93b481f5f76d1dc2f012e5ef39e2faca1e3fa33faf2896fc  EvenRowBipartiteRamsey.lean
1d5ed82c3f09847851d88b1cd10d44e003284464944612d6a2b10c5ecc2e09a7  verify_even_row_bipartite_ramsey.py
```

The standalone Python check has no data dependency except the adjacent Lean source. The modular path is `bash r2_recheck.sh`. See `r2_recheck.log`, `r2_standalone.log`, `r2_verify.log`, `r2_audit.log`, and `r2_design.log`. Avoid staging binary .olean files. The working handoff stays in the requested shared directory. The designated staging path and branch are reserved for the later synthesis round.

I checked the [live optimizationproblems index](https://github.com/teorth/optimizationproblems). The displayed Ramsey list at this check ends at 89d. There is no 89e comparison in this round. [Alm–Miller, Table 2](https://arxiv.org/pdf/2611.19635) covers exact rectangle values through eight rows and columns. That table alone does not settle novelty for ten or twelve. No external submission was made. Track 1B does not require a teorth draft.

**Recommendation.** Prioritize the single-file Lean result and the independently reproducible numerical verifier. The general constructive theorem can be included separately with its proof status explicit. The most valuable extension would be a formal construction at unbounded k or a counterexample at n≥2k. Neither is required for the ten-row classification.
