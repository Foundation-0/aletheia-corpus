# Door 18 · Arithmetic tensor prices and fast bilinear multiplication

**21 rational products for the compact Fano cross product, 24 with ternary coefficients, and 22 ternary products for split octonions.** The 21-product schedule saves half the variable-by-variable products in Door 16. It costs 161 additions or subtractions and seven final divisions by eight. These counts do not predict device time.

| Status | Finding |
|---|---|
| NEW_EXACT_SCHEME | F21, F24, Z22 and O29 are local constructions. The split formula improves the located 28-product comparison. Priority is unestablished. |
| PROVED | With a specified cyclic symmetry on the multiset of Fano summands, the exact minimum is 21 over ℚ and 29 for ternary factors. Below 28 even arbitrary integral coefficients fail in this class. |
| PROVED | Unrestricted lower bounds here are 15 for the compact cross product, 18 for compact multiplication and 14 for split multiplication over ℚ and ℝ. |
| FALSIFIED | A support union cannot price signed CP summands as if all their entries survived. The first strict matrix example is 2×2×2. |
| PROVED | Exact signed SWAP ladders admit cut prices. For the single exact ladder, one cut already gives a stronger sharp result. Weighted bipartition cuts of the three-leg matrix tensor give exactly the largest flattening bound. |
| FALSIFIED | The sum of the factor cubics distinguishes no two valid formulas for the same tensor. Independent factor Grams lose pairings. Indexed mixed traces separate a collision, and even their full support has a separate collision. |
| PROVED | The matched local searches returned identical solution lists on 144 blocks, using 1,188,864 versus 12,072 pair probes. |
| OBSTRUCTION | No new unrestricted matrix rank bound, no 18-product Fano witness, no 21-product ternary Fano witness, and no improvement on the reported rational compact-octonion upper bound 24. |

[Exact matrices](schemes.json) · [Verifier](verify_door18_tensor_fmm.py) · [Door 16 kernel](fano21.py) · [Replay](replay.sh) · [Manifest](SHA256SUMS)

## 1. What is exact

For each list of length \(r\) the columns satisfy
\[
  T_{ijk}=\sum_{s=1}^r U_{is}V_{js}W_{ks}/d_s .
\]
All three displayed matrices are integral. A nonunit divisor belongs to the output column. The proof over ℤ after clearing denominators is a proof of a rational algorithm. An integral bilinear algorithm requires no division. ZT means a list over ℤ with entries in \(\{-1,0,1\}\). Matrix coefficients use row-major inputs and row-major output with no implicit transpose. The appendix gives the columns.

| Tensor | Verified lengths | Unrestricted minimum or interval | Source of comparison |
|---|---|---|---|
| Compact Fano, 7 coordinates | F21 over ℚ, F24 and F29 ZT | ℚ and ℝ 15–21, ℤ and ZT 15–24 | 42 schoolbook products. F29 is symmetry constrained. |
| Compact octonions | O26 over ℚ, O29 ZT | ℚ and ℝ 18–24 using the external upper claim, 18–26 with the included lists alone. ℤ and ZT 18–29 | [Jain](https://arxiv.org/abs/2608.16649), [[REDACTED_EXCLUDED:recon_ref] D16](https://[REDACTED_EXCLUDED:recon_ref].foundation//discoveries/D16/), [Chen](https://github.com/bochencs/opb-p7-tensor-rank) |
| Split octonions in Zorn coordinates | Z22 ZT | ℚ, ℝ, ℤ and ZT 14–22 in this table | [Cariow and Cariowa](https://arxiv.org/abs/1503.01058) give 28 in split-unit coordinates. |
| ⟨2,2,2⟩ | M222 ZT | 7 | Strassen, with the classical matching lower bound |
| ⟨2,2,3⟩ | M223 ZT | 11 | Strassen plus four products, [Alekseyev as surveyed by Bläser](https://theoryofcomputing.org/articles/gs005/gs005.pdf) |
| ⟨2,3,3⟩ | M233 ZT | 15 | [Any-field bound](https://arxiv.org/abs/2609.22054) gives \(R>72/5\) after mode relabeling. |
| ⟨3,3,3⟩ | M333 ZT | 23 over 𝔽₂, ℤ and ZT by published preprint results, at most 23 over ℚ | [Tomar](https://arxiv.org/abs/2610.11823) and [Optimal 3×3 over ℤ](https://arxiv.org/abs/2612.19539) |

The first three matrix minima use the field lower bounds and the included integral witnesses. Reduction modulo two takes integral formulas to binary ones, possibly deleting zero terms. It does not apply freely to rational formulas. The cited matrix lower-bound computations were not rerun here. The [local49 sorted table](../../../astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/results/portal_tables.csv) gives 11, 15 and 23, with addition schedules at 17, 43 and 55 respectively. M223 only matches its length. M233 and M333 re-encode the local49 seed files m233.fac and m333.fac. Their SHA-256 digests are respectively
`9182bb4375b020ec3b97951cf0e6cdb156480b9983f119629b664e42b1a45262` and
`9ab1cf167e514a7c124e844ab8972aa49e7c4a629c6a4de84b6651ec4d331f1f`.
There is no new Laderman, Strassen or Karatsuba priority claim.

The supplied 22–30 interval for compact multiplication was not substantiated by the sources located. Jain proves 18–25 over ℝ. The 25 is a real existence certificate. [REDACTED_EXCLUDED:recon_ref] reports a separately checked rational 24. That list was not imported or certified here. O26 is a coordinate permutation and denominator clearing of the octonion section of [Chen's public file](https://github.com/bochencs/opb-p7-tensor-rank/blob/bdd2fd10197b6bd26310b799ffcdd67f421cdded/submission/decomp.json), blob `beab5cb3f683a5f2f7963cf3ae7a64907ead0f80`. Its column LCM is 300696. O29 is a separate integer result. I found no evidence justifying a global first claim for the ternary lists or the cyclic theorem. The older 30 and 28 comparisons concern rational or real products, not certified ternary minima. A change between Zorn and split-unit bases preserves field rank and can introduce halves. It need not preserve the ternary restriction.

## 2. The operator test

### Source and projection

The local [ladder definitions](../../astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/Ladders/Defs.lean), [price axioms](../../astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/FunctionalExistence.lean), [SWAP comparison](../../astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/FreeMerging.lean), [Door 8A](../door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md) and [Door 11](../door11_quotient_lp_presolver/DOOR11_QUOTIENT_LP_PRESOLVER_AND_CUT6_REPORT.md) distinguish three levels.

1. The underlying target is the four-leg Boolean permutation \((i,j)\mapsto(j,i)\). The claim asks for some \(c>0\), arbitrarily small positive \(\rho\), and every admissible excess \(x\) above \(2\log 2\) to satisfy \(x\ge c\rho^2\). Admissibility concerns tensor powers, integer matrices, spares and families of subexponential cardinality tested by annihilation against bounded integral probes. A member factors as \(OU\) through \(p,q\) with two-party factorization lengths \(s,s'\), height and size budgets, and logarithmic cost \(\log(pq)+\rho\log(ss')\). The eventual quantifiers include every probe exponent and every positive slack. A finite bilinear decomposition lacks this interface.
2. A stock price is nonnegative, additive on stock products and obeys the Builds implication. If the family builds a stock and every family member costs at most a common nonnegative bound, that bound also covers the stock. Subadditivity on a sum of simple tensors alone does not supply this maximum rule. The crossing branch supplies one \(\gamma>0\) for every grid size, with one price on the whole chosen grid. No crossing conjecture is proved here.
3. In the projection let \(N\) count steps, \(A,B\) be within-row pseudodistances and \(C_{ij}=d(A_i,B_j)\). Require all triangles, symmetry, zero diagonal and nonnegativity, together with
\[
 C_{0N}+C_{N0}\ge1+\gamma,\quad C_{00}+C_{NN}\le1,\quad
 A_{0i}+A_{iN}+B_{0j}+B_{jN}\le1,\quad A_{i,i+1},B_{j,j+1}\le1/N.
\]
Set \(M=C_{i,j+1}+C_{i+1,j}-C_{ij}-C_{i+1,j+1}\) and \(H=\min(C_{ij},C_{i+1,j+1})\) cellwise. For \(\rho=6/(\gamma N)\) the budgets give \(A_{i,i+1}+|C_{ij}-C_{i+1,j+1}|, B_{j,j+1}\le\rho H\). The essential additional comparison is \(M\le tH\) with one \(t=x/\log 2\). Door 8A then gives \(N^2t\ge8\gamma/7\), equivalently \(x\ge(2\gamma^3\log 2/63)\rho^2\). The 63/2 is a uniform denominator for this projection. No identification of \(N\) with a matrix dimension was used.

The verifier rebuilds the five Door 11 cuts on \(A_0,A_1,A_2,B_0,B_1,B_2\) and checks all cells. Their supports in zero-based order are 345, 25, 125, 245, 1245 with weights \((10,2,3,3,2)/20\). At \(\gamma=1\), \(\sum H=5/2\) and \(M=2H/5\) throughout. Bounding the corner minima by their endpoints and each flank by its two averaged routes gives \(\sum H\le2(C_{00}+C_{22})+\mathrm{broken}(1,1)/2\le5/2\). Telescoping forces \(t\ge2/5\), even without CUT membership. CUT does not improve this optimum.

### A typed signed transfer and its ceiling

There is a positive cut statement for **one exact ladder** over a field. Set \(h=2^k\), order the terminals as \(A_i,A_{i+1},B_{j+1},B_j\), and implement SWAP on two \(h\)-spaces. Write \(P,Q,S,S'\) for the base-two logs of \(p,q,s,s'\). Each cut of the four-terminal network upper-bounds log flattening rank by its crossing capacities, by expanding the cut indices. The target consists of two crossing identity links. Average with the nonnegative weights of a grid cut metric to obtain
\[
 k(C_{i,j+1}+C_{i+1,j})\le PC_{ij}+QC_{i+1,j+1}+S A_{i,i+1}+S' B_{j,j+1}.
\]
One may shrink each intermediate space to the span of the incoming local images and restrict the output maps accordingly. Thus \(P,Q\le k+S\) for the shrunk realization. Subtract the straight links. The excess above \(H(P+Q-2k)\) from the vertical terms is at most \(S|C_{ij}-C_{i+1,j+1}|\). The local budgets give \(M\le H(P+Q-2k+\rho(S+S'))/k\), still true with the original cost. This transfers the projected theorem for any such feasible grid. It works for signed coefficients and by scalar extension for ℤ.

In fact the input/output cut forces \(pq\ge h^2\) and the left/right cut forces \(ss'\ge h^2\). Taking the incoming map to be SWAP expanded in matrix units and the outgoing map to be identity attains both. The exact minimum normalized excess in bits is **\(2\rho\)** for this size-unconstrained exact ladder. This argument does not extend through the source's Near predicate by assumption. Nor does it turn CP length into ladder cost.

### Matrix multiplication and cancellation

For \(A\in K^{n\times m},B\in K^{m\times p}\), the CP equation is the three-leg identity on \(((i,j),(j,k),(i,k))\). Concatenation proves rank subadditivity over every ring in the question. Signed cancellation leaves that true. What fails is using support containment or monotone partial coverage as a proxy for the surviving tensor. In M222 the forbidden coefficient \(A_{00}B_{00}\to C_{11}\) receives \((1,0,0,0,0,-1,0)\). Even a single prefix increases its coverage before the final coefficient vanishes. Modulo two the two ones cancel. In particular the cover inequality “each admissible term pays for at most one desired triple” is false for these summands. No contradiction to the tariff follows.

If one dimension is 1, the largest flattening already has rank \(nmp\). Thus 2×2×2 is dimensionally minimal for a strict saving. In the other direction, two distinct supported triples cannot share two coordinates. Every support-contained Cartesian box is a singleton, since varying just one coordinate in any larger box would violate this fact. Nonnegative CP over an ordered scalar domain, monotone sums of rectangles and Boolean support union all have exact cost **\(nmp\)**. This strictly beats the largest flattening for all dimensions greater than one by a classical support argument. There is no room to strengthen it.

For ordinary field rank, a decomposition of length \(r\) is a local linear image of the diagonal three-party tensor of size \(r\). Across any nontrivial cut the latter has rank \(r\). The matrix tensor is the triangle of three identity links, so the three ranks are exactly \(nm,mp,pn\). Every nonnegative cut combination, after division by total separating weight, gives a weighted mean of their logarithms. Maximization recovers precisely \(\max(nm,mp,pn)\). This also proves redundancy for a fixed contraction topology when all individual cut-capacity inequalities are already imposed. It says nothing about a more powerful nonlinear network lower bound.

“Oblique” needs an operator. The support is an antichain under suitable local orders. Give the three coordinates distinct weights of the forms \(a_i-b_j,b_j-c_k,c_k-a_i\) using separate radix positions. Their sum is constant. This fact permits signed cancellation. A fixed invertible rational oblique basis preserves field rank, and a rational restriction of a larger tensor can only lower it. Neither preserves coordinatewise positivity or integrality in general. Arbitrarily weighted support rank still allows signed summands, and M222 is an admissible tensor. For slice decompositions a single slice can cover a whole coordinate fiber. The three single-mode flattening lower bounds for CP do not automatically lower-bound slice rank. No tariff strengthening follows in any of these models from the tested inequalities. The local49 oblique files, the [fixed 17-product t-core](../../../play2_open_frontier/fmm_tcore_attack/ASTRA_PLAY2_TCORE_REPORT.md) and the ternary search's 32-integral-term result concern particular schemes or remainders. None gives an unrestricted crossing margin.

## 3. Compact and split constructions

### Cyclic Fano formula

Use the [Door 9](../door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md) orientation and [Door 16](../door16_fano_toric_graph_layer/verify_door16_fano_toric_exact.py) zero-based coordinates. In cyclic order \((0,1,3,2,5,6,4)\) the positive triples are \((i,i+1,i+3)\) and their cyclic rotations modulo seven. Enumeration returns 168 line permutations and 1344 signed stabilizers. The cyclic generators below use a subgroup and the additional rotation of tensor slots.

Let \(D(a,b,c)\) sum the 21 outer products from translating all three vectors by the same amount and rotating the slots. Then
\[
 8\varphi=D((5,-1,0,0,1,2,-1),(0,-1,1,1,0,2,-1),(0,-1,1,-1,0,0,1)).
\]
[Discovery](discover21.py) solves 17 orbit equations using integer fixed-point proposals at scale \(2^{26}\), locks small coordinates, reconstructs candidate rational directions and accepts only exact proportionality. Seed 19 succeeds at zero-based trial 20. The full checker separately evaluates all 343 entries. Integer inputs always yield a numerator divisible by eight. Even denominators prevent a direct binary interpretation of these columns.

The [kernel](fano21.py) shares the three circular filters, using seven vector additions per input on length seven. The reversed circuit has 98 incoming contributions to 35 initially unfilled scalar positions, hence 63 additions after free first assignments. Total cost is \(49+49+63=161\) versus 35 direct additions, plus 21 versus 42 bilinear multiplications and seven divisions. With free sign changes, addition cost one and division cost \(d\), the product cost must exceed \(6+d/3\) to win this scalar accounting. The kernel handles flat width \(7B\) integer or rational blocks. The gate, non-Fano controls, device implementation and training code are unchanged.

### Exact symmetry-restricted minima

Consider decompositions whose **multiset of nonzero simple tensors** is invariant under \(C_7\times C_3\) above. A slot-fixed term is a scalar multiple of a cube. A translation-fixed term has each line fixed by a seven-cycle. Over ℚ these are constant vectors. Thus every orbit shorter than 21 consists of symmetric terms. Alternation and nonvanishing force an orbit of length 21. F21 is optimal here.

For integer length below 28 the only other terms are constant cubes. Modulo two they contribute zero or the all-ones tensor. In [symmetry.py](symmetry.py) quotient by simultaneous shifts of the seed, keep 19 possible nonzero binary necklaces in slot one and take all 127 nonzero masks in slot two. Slot three ranges over all 128 masks by linearity. The resulting 40,066 distinct 17-coordinate words contain neither target. A vanishing reduced factor also fails. This excludes all integral lists below 28 in this symmetry class.

At length 28 the only further case is a 21-orbit plus a translated cube. A ternary slot-fixed simple tensor is a signed cube with the sign absorbed. The 19 binary cube words are distinct. Matching the parity residual gives 384 cases before quotienting by translation and rotation of the seed triple, 72 after. The cube shifts independently. Fix the first nonzero signs of the first two seed factors by paired sign changes. Exhaust all remaining signs, including the cube sign. There are 5,337,088 assignments counted with multiplicity and zero matches. Packing at base 256 is exact since each residual coefficient has magnitude at most \(21+7+1\). The last necessary product is sufficient. Write \(J=\mathbf1^{\otimes3}\). Then
\[
 \varphi=D((0,0,0,1,0,0,1),(0,1,1,0,0,0,0),(-1,0,-1,-1,0,0,-1))
 -\sum_i e_i^{\otimes3}+J.
\]
This proves the ternary minimum 29 in the stated class. F24 is an explicit reason to retain the symmetry qualifier.

### Multiplication conventions and lower bounds

O29 uses \((a,u)(b,v)=(ab-u\cdot v,av+bu+u\times v)\). Its starting scheme shares the eight diagonal products. An off-diagonal difference uses \((x_i+x_j)(y_i-y_j)\) with diagonal correction. A scalar-imaginary sum uses the usual Karatsuba polarization. These 36 initial products reduce to 30, then a split and further flips give 29. F24 starts at the signed sparse tensor. The CPU walk for Z22 starts with 32 terms of \(\mathrm{tr}((XY)Z)\), then permutes the output pairing back to coordinates.

The split coordinates are \((a,b,u_1,v_1,u_2,v_2,u_3,v_3)\). For the second operand \((c,d,w,z)\), grouped by vector, the four components of the product are
\[
 (ac+u\cdot z,\ bd+v\cdot w,\ aw+du-v\times z,\ cv+bz+u\times w).
\]
The norm is \(ab-u\cdot v\). Hence 22 saves ten products over the 32 direct Zorn terms and six over the located 28-product algorithm. The often-quoted 64 counts a different dense basis. For the [Door 14 split blade table](../door14_split_g2_shtuka_tomography/SplitG2TorusShtukaTomography.lean#L680) use the embedding
\[
 (x,y,z,h,u,v,w)\longmapsto (h,-h,2x,-u,y,-2v,z,-2w).
\]
Half the trace of the left-associated product of three embedded elements gives precisely that form. All 343 entries agree. This checks the trilinear interface, without assuming equality of coordinates or a change to Door 14.

**Compact lower arguments.** The norm equations are biquadratic, so evaluation on basis vectors and all pair sums in each argument determines them by polarization. The verifier also checks \(L_x^2=xx^T-\|x\|^2 I\) for the cross operator. Over ℝ every nonzero cross slice has kernel the line through its input. Every nonzero octonion slice is invertible by norm composition. Both first modes are therefore concise. In a decomposition, annihilate respectively five or six independent first factors to leave a two-dimensional input plane. Take a real orthonormal basis \(x,y\) there. The residual pencil has a factorization \(U D(s,t)V^T\) with diagonal linear forms, after deleting identically vanishing terms. Both outside matrices have full row rank \(m=7\) or 8, by trivial common left and right kernels.

At \((1,\mathrm i)\) every surviving real linear form is nonzero. Put \(z=x+\mathrm i y\). For the cross product \(L_z^2=zz^T\), so \(2\operatorname{rank}L_z-7\le1\). For octonions, complexifying the polynomial identity gives \(L_z^T L_z=0\), hence rank at most four again. Sylvester's inequality forces at least \(2m-4\) surviving terms. Adding the killed terms gives **15 and 18**. This applies to rational lists by extension. The octonion argument follows the pencil principle of [Jain](https://arxiv.org/abs/2608.16649).

**Split lower argument.** Restrict the first slot to the unit and six vector directions. For its slices \(T_i\), take \(e_S\otimes y\mapsto\sum_i (e_i\wedge e_S)\otimes T_i y\) from exterior degree three to four in dimension seven. A simple tensor contributes rank at most \(\binom63=20\) by choosing a basis beginning with its nonzero first factor. The verifier finds 280 pivots modulo 101 on this 280-square integer map. Its determinant is therefore nonzero in characteristic zero, giving **14**. This is a Koszul bound, independent of the swap price.

## 4. Gram and cubic equivalence tests

An aligned list of full column Grams is a particularly strong test. If \(U^TU=U'^TU'\) and both have full row rank, then their kernels coincide because their transposes are injective. Thus \(U'=PU\) for an invertible isometry \(P\), by taking a right inverse. The same argument works over 𝔽₂ even with isotropic vectors. Apply this to all three concise modes with the **same** column alignment. The three maps together stabilize the tensor. Over ℤ this conclusion holds over ℚ. General GL changes need not preserve Euclidean Grams. It would be unsound to discard a GL match just because these Grams differ.

Independent column matching loses information. Here is an explicit pair at ⟨4,4,4⟩, length 64, with equal column multisets in every mode. In cell \((i,j)\), for each \(s\) take \(U=E_{ij}\), row \(j\) of \(V\) equal to row \(s\) of \(M\), and row \(i\) of \(W\) equal to column \(s\) of \(M^{-1}\), all else zero. Use identity except in colored cells, where
\[
 M=\begin{pmatrix}0&1&1&1\\1&0&1&1\\1&-1&0&1\\1&-1&-1&0\end{pmatrix},
\quad
 M^{-1}=\begin{pmatrix}0&1&-1&1\\1&0&-1&1\\-1&1&0&-1\\1&-1&1&0\end{pmatrix}.
\]
Color by \(i-j\bmod4\in\{0,1\}\) or by \(\lfloor i/2\rfloor=\lfloor j/2\rfloor\). Each row and column has two colored cells. The paired matrices multiply to identity, proving both formulas. Row Grams agree exactly and column Grams agree up to independent permutations.

The raw cubic sum is the prescribed Brent tensor. Instead keep \(C_{rst}=\mathrm{tr}(U_r V_s W_t^T)\) with its term labels. Under cyclic gauges each adjacent basis cancels. Term rescalings preserve zeros. For each slot form a graph on terms using the product of the two traces with that slot switched between a pair of terms and the other two slots kept together, for instance \(C_{baa}C_{abb}\). Rescalings cancel in the product. Slot permutations including transposed reversal permute the three graphs. These traces also relate to the pair-word tests of the [prior ternary study](../../../play2_open_frontier/fmm_ternary_search/ASTRA_PLAY2_FMM_REPORT.md).

In the nonzero graphs the degrees counting self are 4, 8, 8. The first graph partitions terms into 16 four-element blocks. Join two distinct blocks when the other graphs together give four ordered incidences from the first block to the second. The possible counts are 0, 4 and 12. The component sizes are \((8,8)\) versus \((4,4,4,4)\), both over ℚ and 𝔽₂. Thus even the full stated matrix gauge, slot permutations, term permutations and allowed nonzero rescalings cannot identify the pair. No minimality is claimed for these length-64 examples.

**Falsification of completeness.** Use the same recipe for ⟨2,2,2⟩ with diagonal cells colored and \(M=((1,1),(1,t))\) there, inverse \(((t,-1),(-1,1))/(t-1)\). For \(t=2,3\) the entire ordered mixed trace support is identical, with 96 triples. The switched products have respective sets \(\{-1,0,1,2\}\) and \(\{-1/2,0,1,3/2\}\). Support alone misses this pair. Use an invariant discrepancy to reject equivalence and require an actual gauge witness before merging nodes. [gram.py](gram.py) constructs the four control matrices from these exact formulas.

## 5. Search and matched measurements

[search.py](search.py) normalizes signs and indexes pairs sharing a factor. For fixed first factor the move is
\[
 s u\otimes v+t w\otimes z
 =s(u+q w)\otimes v+t w\otimes(z-stqv),\qquad s,t,q\in\{\pm1\}.
\]
The binary version uses XOR. Zero terms are handled by mergers, and coefficients outside the allowed alphabet are rejected. The walk favors preserving repeated factors. In particular M233 starts with no repeated factor in any mode. A split move creates a new neighbor by replacing one factor with its difference and a compensating copy. The deterministic replay uses restart 38 for F24, 17 for Z22 and 0 followed by perturbation seed 18 for O29. No exhaustive claim attaches to these walks.

For each format and alphabet, seeds 18, 63 and 1344 each fund eight restarts, each with one split and two passes of at most 80 iterations, up to eight proposals per iteration. A successful merge ends a pass early. The logs record actual accepted flips. No best length improved. Each seed supplies eight sampled three-term blocks and the same 128 distinct signed or binary atoms to both solvers. These include the seed, walk terms and random recombinations. Both enumerate all replacement multisets of size at most three, with repetition. The baseline indexes one atom by its full tensor and queries a complement for each pair. The packed signed digits have base 16, exceeding any possible absolute difference of coefficient sums in this test. Binary digits use disjoint bits. Signed walk endpoint checks use base 64 and verify that the sum of the two lengths is strictly below 64, ruling out carries. The release witnesses additionally undergo direct unpacked checks.

**Sound cutoff.** In a binary unfolding \(S=\sum_{i=1}^3 a_i b_i^T\), test independence of both triples. If both are independent, rank is three. For any proposed replacement into at most three atoms, group any subset and its complement. Then
\[
 3\le \operatorname{rk}S_I+\operatorname{rk}S_{I^c}\le |I|+|I^c|=3.
\]
This is precisely the [complementary-cap squeeze](../door11_quotient_lp_presolver/complementary_cap_presolve.py). The three left vectors must span the column space of \(S\), so reject every atom outside it. Intersect these tests across tight modes. Reduction modulo two makes this necessary for integer candidates as well. Loose modes are ignored. This is ordinary flattening saturation. No independent speed advantage over an implementation of the identical span test is claimed. No cubic signature was used to merge states in this benchmark.

Each row has 24 block searches and 198,144 baseline pair probes. Signed and binary use the same proposal ceilings, with paired comparisons made within each alphabet. Times include cap construction and solution enumeration, exclude shared walk, dictionary construction and packing, and use the median of seven alternating-order trials. The last column truncates ratios to hundredths. [Timing record](benchmark.txt) · [Deterministic counts](r4-default.txt)

| Format | Domain | Flips | Merges | Surviving atom slots of 3072 | Pair probes after | Solutions | Base ns | Filtered ns | Speed |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 223 | ZT | 2113 | 22 | 389 | 5448 | 28 | 24909554 | 1415103 | 17.60× |
| 223 | 𝔽₂ | 2416 | 19 | 316 | 4608 | 24 | 18494762 | 1114138 | 16.60× |
| 233 | ZT | 93 | 24 | 112 | 354 | 24 | 31340939 | 744910 | 42.07× |
| 233 | 𝔽₂ | 478 | 22 | 108 | 324 | 24 | 19633365 | 705950 | 27.81× |
| 333 | ZT | 1970 | 24 | 152 | 1090 | 29 | 47636352 | 935134 | 50.94× |
| 333 | 𝔽₂ | 2290 | 21 | 93 | 248 | 24 | 24534714 | 725396 | 33.82× |

There were 153 solutions, all of size three, including the 144 starting blocks. The ordered lists matched exactly. The experiment measures the inner replacement search on small dictionaries. It gives no end-to-end speed estimate for either upstream project, and it cannot exclude replacements outside the dictionaries.

## 6. Replay and limits

Run `bash replay.sh` here. The three verifier modes are `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, each followed by `verify_door18_tensor_fmm.py`. Python 3.14.8 produced byte-identical receipts for 12,146 tensor coefficients including the four controls, with further kernel, polarization, group, cut, symmetry, search and pruning checks. Exact arithmetic uses Python integers and Fraction. There are no bare assertions. The timing run is separate and reproducible with `python3 -I -B search.py` up to machine timing variation.

R4 passed 3/3. The common SHA-256 of [default](r4-default.txt), [optimized](r4-optimized.txt) and [warnings](r4-warnings.txt) is `f47293e7aa55f30219e21f0dd69e9dda7a419e55e7ccd643f27cf4a8d863b461`. The manifest covers the fixed package and omits itself and the pre-existing live session log. No Lean invocation, GPU, clone, remote publication or change to other doors was used.

The partial verdict reflects the unresolved unrestricted ranks and the compact-octonion record target. The exact identities and restricted optima stand independently of those open parts.

## Appendix · Integer factor matrices

One line per product gives \(d_s\), then column \(s\) of \(U,V,W\), separated by vertical bars. The output combines the products with weights \(W_{ks}/d_s\). The four additional Gram controls have entrywise generating formulas in Section 4. [schemes.json](schemes.json) is the machine-readable version of the lists below.

### F21 

```text
8 | 5 -1 0 0 -1 1 2 | 0 -1 1 1 -1 0 2 | 0 -1 -1 1 1 0 0
8 | 0 -1 1 1 -1 0 2 | 0 -1 -1 1 1 0 0 | 5 -1 0 0 -1 1 2
8 | 0 -1 -1 1 1 0 0 | 5 -1 0 0 -1 1 2 | 0 -1 1 1 -1 0 2
8 | -1 5 0 -1 2 0 1 | -1 0 1 -1 2 1 0 | 1 0 1 -1 0 -1 0
8 | -1 0 1 -1 2 1 0 | 1 0 1 -1 0 -1 0 | -1 5 0 -1 2 0 1
8 | 1 0 1 -1 0 -1 0 | -1 5 0 -1 2 0 1 | -1 0 1 -1 2 1 0
8 | 2 -1 -1 5 1 0 0 | 2 -1 -1 0 0 1 1 | 0 1 -1 0 0 1 -1
8 | 2 -1 -1 0 0 1 1 | 0 1 -1 0 0 1 -1 | 2 -1 -1 5 1 0 0
8 | 0 1 -1 0 0 1 -1 | 2 -1 -1 5 1 0 0 | 2 -1 -1 0 0 1 1
8 | 1 2 5 -1 0 -1 0 | 0 2 0 -1 1 -1 1 | 0 0 0 1 -1 -1 1
8 | 0 2 0 -1 1 -1 1 | 0 0 0 1 -1 -1 1 | 1 2 5 -1 0 -1 0
8 | 0 0 0 1 -1 -1 1 | 1 2 5 -1 0 -1 0 | 0 2 0 -1 1 -1 1
8 | 0 1 -1 2 0 5 -1 | 1 0 -1 2 1 0 -1 | -1 0 1 0 1 0 -1
8 | 1 0 -1 2 1 0 -1 | -1 0 1 0 1 0 -1 | 0 1 -1 2 0 5 -1
8 | -1 0 1 0 1 0 -1 | 0 1 -1 2 0 5 -1 | 1 0 -1 2 1 0 -1
8 | 0 0 2 1 -1 -1 5 | 1 1 2 0 -1 -1 0 | 1 -1 0 0 -1 1 0
8 | 1 1 2 0 -1 -1 0 | 1 -1 0 0 -1 1 0 | 0 0 2 1 -1 -1 5
8 | 1 -1 0 0 -1 1 0 | 0 0 2 1 -1 -1 5 | 1 1 2 0 -1 -1 0
8 | -1 0 1 0 5 2 -1 | -1 1 0 1 0 2 -1 | -1 1 0 -1 0 0 1
8 | -1 1 0 1 0 2 -1 | -1 1 0 -1 0 0 1 | -1 0 1 0 5 2 -1
8 | -1 1 0 -1 0 0 1 | -1 0 1 0 5 2 -1 | -1 1 0 1 0 2 -1
```

### F24 

```text
1 | 1 0 -1 0 0 1 1 | 0 1 0 0 1 0 0 | 0 1 0 0 0 1 0
1 | 0 1 0 1 1 1 -1 | 0 0 1 0 0 0 1 | 1 0 0 0 0 0 0
1 | 0 0 0 1 0 1 0 | 0 1 1 0 -1 0 0 | -1 0 0 0 -1 0 0
1 | 1 0 0 1 0 0 0 | 1 1 -1 -1 1 1 1 | 0 1 0 0 0 0 0
1 | 0 0 1 -1 1 -1 1 | 0 1 0 0 0 0 0 | 0 0 -1 0 0 0 0
1 | 0 0 0 1 0 0 0 | 1 1 -1 0 1 0 0 | 0 -1 0 0 -1 0 -1
1 | 1 1 1 0 0 0 1 | 0 0 0 0 0 1 -1 | 0 0 0 -1 0 0 0
1 | 0 0 0 0 1 0 0 | 1 1 -1 -1 0 0 0 | 0 0 0 1 0 0 0
1 | 0 0 0 0 0 1 0 | 0 0 0 0 1 0 0 | -1 -1 1 0 -1 -1 1
1 | 0 0 0 1 1 0 0 | 0 1 0 0 0 0 -1 | 0 1 0 -1 1 0 1
1 | 1 0 0 0 1 0 1 | 0 1 0 0 0 0 0 | 0 -1 1 0 -1 0 0
1 | 1 0 0 0 0 0 0 | 0 1 0 0 1 0 1 | 0 0 0 -1 1 -1 -1
1 | 0 0 0 0 1 0 -1 | 0 0 1 0 0 -1 1 | -1 0 0 1 0 1 0
1 | 0 1 0 0 -1 0 -1 | 0 0 0 1 0 0 0 | 0 0 -1 0 0 1 0
1 | 0 0 0 0 1 0 0 | 0 0 0 1 0 1 -1 | -1 0 -1 1 0 1 0
1 | 1 0 0 0 0 0 0 | 0 1 0 -1 1 1 1 | 0 -1 0 0 -1 0 1
1 | 1 0 1 0 0 0 0 | 0 1 0 0 0 1 0 | 0 0 0 1 1 0 0
1 | 0 0 0 0 0 0 1 | 1 -1 1 1 -1 -1 1 | 0 0 0 0 0 1 0
1 | 1 0 -1 0 0 0 0 | 1 0 0 1 1 0 0 | 0 -1 0 0 0 0 0
1 | 0 1 0 0 0 0 0 | 1 0 0 -1 0 0 -1 | 0 0 -1 0 0 0 1
1 | 0 1 0 -1 0 1 0 | 1 0 0 -1 1 0 0 | 0 0 0 0 0 0 -1
1 | 1 0 -1 1 0 -1 0 | 0 0 0 1 0 0 0 | 0 1 0 0 0 0 1
1 | 0 0 1 -1 0 -1 0 | 0 1 0 0 0 0 0 | -1 1 1 -1 -1 1 0
1 | 0 1 0 1 1 0 0 | 0 0 0 0 0 0 1 | -1 0 -1 -1 1 0 1
```

### F29 

```text
1 | 0 0 1 0 1 0 0 | 0 1 0 1 0 0 0 | -1 0 -1 -1 -1 0 0
1 | 0 1 0 1 0 0 0 | -1 0 -1 -1 -1 0 0 | 0 0 1 0 1 0 0
1 | -1 0 -1 -1 -1 0 0 | 0 0 1 0 1 0 0 | 0 1 0 1 0 0 0
1 | 1 0 0 0 0 1 0 | 0 0 1 1 0 0 0 | -1 -1 -1 0 0 -1 0
1 | 0 0 1 1 0 0 0 | -1 -1 -1 0 0 -1 0 | 1 0 0 0 0 1 0
1 | -1 -1 -1 0 0 -1 0 | 1 0 0 0 0 1 0 | 0 0 1 1 0 0 0
1 | 0 1 0 0 0 0 1 | 0 0 1 0 0 1 0 | 0 -1 0 -1 0 -1 -1
1 | 0 0 1 0 0 1 0 | 0 -1 0 -1 0 -1 -1 | 0 1 0 0 0 0 1
1 | 0 -1 0 -1 0 -1 -1 | 0 1 0 0 0 0 1 | 0 0 1 0 0 1 0
1 | 0 0 0 1 1 0 0 | 0 0 0 0 0 1 1 | 0 0 -1 -1 -1 0 -1
1 | 0 0 0 0 0 1 1 | 0 0 -1 -1 -1 0 -1 | 0 0 0 1 1 0 0
1 | 0 0 -1 -1 -1 0 -1 | 0 0 0 1 1 0 0 | 0 0 0 0 0 1 1
1 | 1 0 1 0 0 0 0 | 0 0 0 0 1 0 1 | -1 0 -1 0 -1 -1 0
1 | 0 0 0 0 1 0 1 | -1 0 -1 0 -1 -1 0 | 1 0 1 0 0 0 0
1 | -1 0 -1 0 -1 -1 0 | 1 0 1 0 0 0 0 | 0 0 0 0 1 0 1
1 | 0 1 0 0 0 1 0 | 1 0 0 0 1 0 0 | -1 -1 0 0 0 -1 -1
1 | 1 0 0 0 1 0 0 | -1 -1 0 0 0 -1 -1 | 0 1 0 0 0 1 0
1 | -1 -1 0 0 0 -1 -1 | 0 1 0 0 0 1 0 | 1 0 0 0 1 0 0
1 | 0 0 0 1 0 0 1 | 1 1 0 0 0 0 0 | 0 -1 0 -1 -1 0 -1
1 | 1 1 0 0 0 0 0 | 0 -1 0 -1 -1 0 -1 | 0 0 0 1 0 0 1
1 | 0 -1 0 -1 -1 0 -1 | 0 0 0 1 0 0 1 | 1 1 0 0 0 0 0
1 | -1 0 0 0 0 0 0 | -1 0 0 0 0 0 0 | -1 0 0 0 0 0 0
1 | 0 -1 0 0 0 0 0 | 0 -1 0 0 0 0 0 | 0 -1 0 0 0 0 0
1 | 0 0 -1 0 0 0 0 | 0 0 -1 0 0 0 0 | 0 0 -1 0 0 0 0
1 | 0 0 0 -1 0 0 0 | 0 0 0 -1 0 0 0 | 0 0 0 -1 0 0 0
1 | 0 0 0 0 -1 0 0 | 0 0 0 0 -1 0 0 | 0 0 0 0 -1 0 0
1 | 0 0 0 0 0 -1 0 | 0 0 0 0 0 -1 0 | 0 0 0 0 0 -1 0
1 | 0 0 0 0 0 0 -1 | 0 0 0 0 0 0 -1 | 0 0 0 0 0 0 -1
1 | 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1
```

### M222 

```text
1 | 1 0 0 1 | 1 0 0 1 | 1 0 0 1
1 | 0 0 1 1 | 1 0 0 0 | 0 0 1 -1
1 | 1 0 0 0 | 0 1 0 -1 | 0 1 0 1
1 | 0 0 0 1 | -1 0 1 0 | 1 0 1 0
1 | 1 1 0 0 | 0 0 0 1 | -1 1 0 0
1 | -1 0 1 0 | 1 1 0 0 | 0 0 0 1
1 | 0 1 0 -1 | 0 0 1 1 | 1 0 0 0
```

### M223 

```text
1 | 1 0 0 1 | 1 0 0 0 1 0 | 1 0 0 0 1 0
1 | 0 0 1 1 | 1 0 0 0 0 0 | 0 0 0 1 -1 0
1 | 1 0 0 0 | 0 1 0 0 -1 0 | 0 1 0 0 1 0
1 | 0 0 0 1 | -1 0 0 1 0 0 | 1 0 0 1 0 0
1 | 1 1 0 0 | 0 0 0 0 1 0 | -1 1 0 0 0 0
1 | -1 0 1 0 | 1 1 0 0 0 0 | 0 0 0 0 1 0
1 | 0 1 0 -1 | 0 0 0 1 1 0 | 1 0 0 0 0 0
1 | 1 0 0 0 | 0 0 1 0 0 0 | 0 0 1 0 0 0
1 | 0 1 0 0 | 0 0 0 0 0 1 | 0 0 1 0 0 0
1 | 0 0 1 0 | 0 0 1 0 0 0 | 0 0 0 0 0 1
1 | 0 0 0 1 | 0 0 0 0 0 1 | 0 0 0 0 0 1
```

### M233 

```text
1 | 0 0 0 0 -1 0 | 0 0 0 -1 0 0 0 0 0 | 0 0 0 1 1 -1
1 | -1 0 -1 0 0 -1 | 0 0 1 0 0 0 -1 0 -1 | 1 0 -1 0 0 1
1 | 0 1 0 0 0 0 | 0 0 0 -1 1 -1 0 -1 0 | 1 1 -1 0 0 0
1 | 0 0 0 -1 0 0 | 1 0 0 0 0 0 0 0 0 | 0 0 0 -1 0 0
1 | 1 0 1 1 0 1 | 0 0 1 -1 0 -1 0 0 0 | 0 0 0 0 0 1
1 | -1 0 0 0 0 0 | -1 1 -1 0 0 0 1 0 1 | 1 0 0 0 0 0
1 | -1 -1 -1 -1 -1 -1 | 0 1 0 1 0 1 0 0 0 | -1 -1 0 0 0 0
1 | 0 -1 -1 0 0 0 | 0 0 0 0 0 0 0 -1 0 | 0 1 0 0 -1 0
1 | 0 -1 -1 0 0 -1 | 0 0 0 1 -1 0 0 1 0 | -1 0 1 0 -1 0
1 | 1 0 1 1 1 1 | 0 0 0 1 0 1 0 0 0 | -1 -1 0 0 0 1
1 | 0 1 1 0 1 1 | 0 1 0 1 -1 0 0 0 0 | 0 0 0 0 -1 0
1 | 0 0 1 0 0 1 | 0 0 -1 1 -1 0 0 1 1 | -1 0 1 0 0 0
1 | 0 1 1 1 1 1 | 0 1 0 0 0 0 0 0 0 | -1 -1 0 0 1 0
1 | -1 0 -1 0 0 0 | 0 0 0 0 0 0 1 0 1 | 0 0 -1 0 0 1
1 | 0 0 0 0 0 -1 | 0 0 0 0 0 0 -1 0 0 | -1 0 1 1 0 -1
```

### M333 

```text
1 | 1 1 -1 0 0 1 0 0 0 | 0 0 0 1 0 1 1 1 1 | 1 -1 0 1 0 0 0 0 0
1 | 1 1 -1 -1 -1 1 -1 0 0 | 1 0 1 -1 0 0 0 0 0 | 0 0 0 1 0 -1 -1 0 0
1 | 1 0 0 0 0 0 0 0 0 | 0 0 1 0 0 0 0 0 1 | 0 0 1 0 0 0 0 0 0
1 | 0 0 0 0 0 0 0 1 0 | 0 0 0 0 1 0 0 0 0 | 0 0 0 0 0 0 0 1 0
1 | 1 0 0 0 0 0 0 0 0 | 1 1 0 0 0 0 1 1 0 | 0 1 0 0 0 0 0 0 0
1 | 1 0 -1 0 0 0 0 0 -1 | 0 0 0 0 0 1 0 0 1 | 1 0 -1 1 0 -1 0 0 0
1 | 1 1 -1 0 0 0 0 1 -1 | 0 0 0 0 0 1 0 0 0 | 0 0 0 0 0 0 0 0 1
1 | 0 0 0 0 0 0 0 0 1 | 0 0 0 0 0 0 1 0 0 | -1 0 1 -1 0 1 1 0 -1
1 | 1 1 -1 -1 -1 1 -1 -1 0 | 0 0 0 1 0 0 0 0 0 | 0 0 0 0 0 0 -1 0 0
1 | 1 0 -1 0 0 1 0 0 0 | 1 0 0 -1 0 -1 0 0 -1 | 1 -1 0 1 0 -1 0 0 0
1 | 0 0 0 0 0 0 0 0 1 | 0 0 0 0 0 0 0 1 0 | -1 0 1 -1 0 1 0 1 -1
1 | 1 1 -1 0 0 0 0 0 0 | 0 0 0 0 0 0 1 1 1 | 0 0 -1 0 0 -1 0 0 1
1 | 0 0 0 0 0 1 0 0 0 | 0 0 0 0 0 0 0 1 0 | -1 1 0 -1 1 0 0 0 0
1 | 1 1 -1 -1 -1 1 0 0 0 | 1 0 1 0 0 0 0 0 0 | 0 0 0 -1 0 0 1 0 0
1 | 0 0 0 1 0 0 0 0 0 | 0 1 0 0 0 0 0 0 0 | 0 0 0 0 1 0 0 0 0
1 | 0 0 0 0 0 0 1 0 0 | 0 1 0 0 0 0 0 0 0 | 0 0 0 0 0 0 0 1 0
1 | 0 0 0 0 0 0 1 0 0 | 0 0 1 0 0 0 0 0 0 | 0 0 0 1 0 -1 -1 0 1
1 | 0 0 1 0 0 -1 0 0 0 | 1 0 0 0 0 0 1 0 0 | 1 -1 0 0 0 0 0 0 0
1 | 1 1 -1 0 0 0 0 0 -1 | 0 0 0 0 0 1 1 1 1 | -1 0 1 -1 0 1 0 0 -1
1 | 1 0 -1 -1 0 1 -1 0 0 | 1 0 0 -1 0 0 0 0 0 | 0 0 0 -1 0 1 0 0 0
1 | 0 1 0 0 0 0 0 0 0 | 0 0 0 1 1 1 1 1 1 | 0 1 0 0 0 0 0 0 0
1 | 0 0 0 0 1 0 0 0 0 | 0 0 0 0 1 0 0 0 0 | 0 0 0 0 1 0 0 0 0
1 | 1 1 -1 0 -1 1 0 0 0 | 1 0 1 -1 0 -1 0 0 0 | 0 0 0 0 0 1 0 0 0
```

### O26 

```text
8 | 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 | -1 1 1 1 1 1 1 1
8 | 1 -1 1 -1 1 -1 1 -1 | 1 -1 1 -1 1 -1 1 -1 | -1 -1 1 -1 1 -1 1 -1
8 | 1 1 -1 -1 1 1 -1 -1 | 1 1 -1 -1 1 1 -1 -1 | -1 1 -1 -1 1 1 -1 -1
8 | 1 -1 -1 1 1 -1 -1 1 | 1 -1 -1 1 1 -1 -1 1 | -1 -1 -1 1 1 -1 -1 1
8 | 1 1 1 1 -1 -1 -1 -1 | 1 1 1 1 -1 -1 -1 -1 | -1 1 1 1 -1 -1 -1 -1
8 | 1 -1 1 -1 -1 1 -1 1 | 1 -1 1 -1 -1 1 -1 1 | -1 -1 1 -1 -1 1 -1 1
8 | 1 1 -1 -1 -1 -1 1 1 | 1 1 -1 -1 -1 -1 1 1 | -1 1 -1 -1 -1 -1 1 1
8 | 1 -1 -1 1 -1 1 1 -1 | 1 -1 -1 1 -1 1 1 -1 | -1 -1 -1 1 -1 1 1 -1
1 | 1 0 0 0 0 0 0 0 | 1 0 0 0 0 0 0 0 | 2 0 0 0 0 0 0 0
1 | 0 2 0 0 1 0 0 0 | 0 0 0 0 0 0 0 1 | 0 0 0 0 0 0 -1 0
2278 | 0 33 -17 0 17 0 0 4 | 0 0 0 1 0 8 -8 0 | 0 0 -4 0 -17 0 0 0
8 | 0 0 0 0 1 2 0 0 | 0 0 0 0 0 0 1 2 | 0 1 -2 -4 0 0 0 0
1 | 0 0 0 0 0 0 0 1 | 0 0 1 0 0 0 0 0 | 0 0 0 0 0 -2 0 0
8844 | 0 -2 -1 0 1 0 0 16 | 0 0 0 -33 0 4 264 0 | 0 0 -8 0 33 0 0 0
8 | 0 0 0 0 -1 2 0 0 | 0 0 0 0 0 0 -1 2 | 0 1 -2 4 0 0 0 0
2 | 0 0 0 1 1 0 0 0 | 0 0 2 0 0 2 0 -1 | 0 0 0 0 0 0 -1 -1
132 | 0 0 1 0 -1 0 0 0 | 0 0 0 1 0 4 0 0 | 0 0 -8 0 -33 0 0 -66
2 | 0 0 0 1 -1 0 0 0 | 0 0 2 0 0 -2 0 -1 | 0 0 0 0 0 0 1 -1
132 | 0 0 -1 0 1 0 2 0 | 0 2 0 1 0 0 0 0 | 0 0 -4 0 0 -66 0 -33
561 | 0 4 0 0 0 0 0 1 | 0 0 0 66 0 -16 33 0 | 0 0 -4 0 0 0 0 0
33 | 0 0 0 0 0 0 1 0 | 0 -4 0 0 33 0 0 0 | 0 0 -2 0 0 0 0 0
1 | 0 0 0 1 0 1 0 0 | 0 0 0 0 2 0 0 1 | 0 -1 0 0 0 0 0 0
1 | 0 0 1 0 0 0 0 0 | 0 1 0 0 0 0 0 0 | 0 0 0 -2 0 -2 0 0
4 | 0 0 0 0 1 0 0 8 | 0 0 0 0 0 0 1 0 | 0 -1 2 0 -8 0 0 0
132 | 0 0 1 0 -1 0 2 0 | 0 2 0 -1 0 0 0 0 | 0 0 -4 0 0 66 0 -33
1 | 0 0 0 1 0 0 0 0 | 0 0 2 0 -2 0 0 -1 | 0 -1 0 0 0 0 0 1
```

### O29 

```text
1 | 1 1 0 0 1 1 0 0 | 1 0 0 1 1 0 0 -1 | 0 0 0 0 1 0 0 0
1 | 0 1 1 0 0 1 1 0 | 0 0 0 0 1 -1 1 -1 | 0 0 0 -1 0 0 0 1
1 | 1 1 1 1 1 1 1 1 | 0 0 0 0 1 0 0 -1 | 0 0 1 1 0 0 1 -1
1 | 1 0 0 1 0 1 1 0 | 0 0 0 1 -1 -1 0 1 | 0 0 0 0 0 -1 1 0
1 | 1 1 0 0 0 0 1 1 | 0 1 1 0 -1 0 0 -1 | 0 1 0 0 0 0 1 0
1 | 1 1 0 0 0 0 1 1 | 1 0 0 -1 1 0 0 1 | 0 1 0 0 0 0 0 1
1 | 0 1 1 0 0 0 0 0 | 1 1 -1 1 -1 1 -1 1 | 0 0 0 -1 0 0 0 0
1 | 1 1 1 1 0 0 0 0 | 1 0 0 1 -1 0 0 1 | 0 1 0 1 0 0 0 0
1 | 1 1 1 1 0 0 0 0 | 1 0 1 0 -1 0 0 1 | 0 -1 1 0 0 0 0 0
1 | 0 1 0 0 0 0 0 0 | 0 1 0 0 0 0 0 0 | -1 -1 -1 1 -1 1 -1 1
1 | 0 0 1 0 0 0 0 0 | 0 0 1 0 0 0 0 0 | -1 1 -1 -1 -1 1 1 -1
1 | 0 0 0 1 0 0 0 0 | 0 0 0 1 0 0 0 0 | -1 -1 1 -1 1 1 -1 -1
1 | 0 0 0 0 1 0 0 0 | 0 0 0 0 1 0 0 0 | -1 1 1 -1 -1 -1 -1 1
1 | 0 0 0 0 0 1 0 0 | 0 0 0 0 0 1 0 0 | -1 -1 -1 -1 1 -1 1 1
1 | 0 0 0 0 0 0 1 0 | 0 0 0 0 0 0 1 0 | -1 1 -1 1 1 -1 -1 -1
1 | 0 0 0 0 0 0 0 1 | 0 0 0 0 0 0 0 1 | -1 -1 1 1 -1 -1 1 -1
1 | 1 -1 0 0 -1 1 0 0 | 1 0 0 1 -1 0 0 1 | 0 0 0 0 0 1 0 0
1 | 0 0 0 0 0 0 1 1 | 1 1 1 -1 -1 1 1 -1 | 0 -1 0 0 0 0 0 0
1 | 0 1 0 1 1 0 1 0 | 1 -1 1 1 0 0 0 0 | 0 0 -1 0 0 1 0 0
1 | 0 1 1 0 0 1 1 0 | 0 0 1 0 0 0 -1 0 | 0 0 0 0 1 0 0 1
1 | 1 0 0 0 0 0 0 0 | 1 0 0 0 0 0 0 0 | 1 -1 -1 -1 -1 -1 -1 -1
1 | 0 1 0 -1 0 1 -1 0 | 1 -1 1 1 1 1 -1 -1 | 0 0 0 0 -1 0 0 0
1 | 1 0 0 0 0 0 1 0 | 1 -1 -1 -1 1 1 1 1 | 0 0 0 0 0 0 1 0
1 | 1 0 0 1 1 0 0 1 | 0 0 0 1 0 0 0 -1 | 0 0 0 0 -1 0 0 1
1 | 0 0 0 0 1 1 1 1 | 0 0 0 0 1 -1 0 0 | 0 -1 -1 0 0 0 0 0
1 | 0 1 0 0 0 0 1 0 | 1 1 1 -1 1 -1 -1 1 | 0 0 0 0 0 0 0 -1
1 | 0 0 0 1 0 0 1 0 | 1 -1 1 1 1 1 -1 -1 | 0 0 0 0 -1 -1 0 0
1 | 0 1 1 0 1 0 0 1 | 0 0 1 0 0 0 0 -1 | 0 0 0 0 0 -1 -1 0
1 | 0 0 0 0 1 0 1 0 | 1 -1 1 1 -1 -1 1 1 | 0 0 1 0 0 0 0 0
```

### Z22 

```text
1 | 1 0 0 0 0 0 0 0 | 0 0 1 0 -1 0 0 1 | 0 0 0 0 -1 0 0 1
1 | 1 0 0 0 1 0 0 -1 | 0 0 0 0 0 1 1 0 | 0 0 -1 0 -1 1 1 1
1 | 0 0 0 1 0 0 1 0 | 1 0 -1 0 0 0 0 0 | 0 0 0 1 0 -1 0 0
1 | 0 0 0 0 0 0 1 0 | 1 0 -1 -1 1 0 0 0 | 0 0 0 -1 0 0 0 0
1 | 0 1 1 0 0 0 0 0 | 0 0 0 0 0 0 0 1 | 1 0 -1 0 1 0 0 1
1 | 0 1 0 0 1 -1 0 -1 | 0 1 0 0 0 0 0 0 | 0 1 -1 0 0 0 1 0
1 | 0 0 0 0 1 0 0 0 | 0 0 1 0 0 0 1 0 | -1 1 -1 1 -1 -1 0 0
1 | 0 1 1 0 0 0 -1 0 | 1 0 -1 1 0 -1 -1 -1 | 1 0 0 0 0 0 0 0
1 | 0 0 0 0 0 0 0 1 | 0 1 0 -1 0 -1 0 0 | 0 0 0 0 1 0 0 0
1 | 0 0 0 0 1 0 0 -1 | 0 1 0 0 0 0 1 0 | 0 -1 1 0 1 0 -1 0
1 | 1 0 1 0 0 0 0 -1 | 1 0 0 0 0 1 1 0 | 0 0 0 0 0 -1 0 -1
1 | 1 0 1 1 0 1 1 -1 | 1 0 0 0 0 1 0 0 | 0 0 0 0 0 1 0 0
1 | 0 1 0 0 0 0 -1 0 | 0 0 0 1 0 0 0 0 | -1 0 0 1 0 0 1 0
1 | 1 -1 0 1 1 1 1 -1 | 0 0 0 0 0 1 0 0 | 0 0 0 0 0 -1 -1 0
1 | 0 0 0 1 -1 0 0 0 | 0 0 1 0 0 0 0 0 | 0 1 0 1 0 -1 0 0
1 | 1 0 0 0 1 0 0 0 | 0 0 1 0 0 1 1 0 | 1 0 1 0 1 0 0 -1
1 | 0 1 0 0 0 -1 -1 0 | 0 1 0 1 0 1 0 0 | 0 0 0 0 0 0 -1 0
1 | 1 -1 -1 0 0 0 1 0 | 1 0 -1 0 0 -1 -1 0 | 1 0 0 0 0 0 0 0
1 | 0 0 0 0 0 1 0 0 | 0 1 0 0 1 0 0 0 | 0 1 0 0 0 0 0 0
1 | 1 -1 -1 1 0 0 0 0 | 0 0 0 0 0 0 0 1 | 0 0 0 0 1 0 0 0
1 | 0 1 1 0 0 -1 0 0 | 0 1 0 0 0 0 0 1 | 0 0 1 0 0 0 0 0
1 | 1 0 1 0 0 0 0 0 | 1 0 0 0 1 1 1 -1 | 0 0 0 0 0 0 0 1
```

# VERDICT: DOOR18_PARTIAL_OBSTRUCTION
