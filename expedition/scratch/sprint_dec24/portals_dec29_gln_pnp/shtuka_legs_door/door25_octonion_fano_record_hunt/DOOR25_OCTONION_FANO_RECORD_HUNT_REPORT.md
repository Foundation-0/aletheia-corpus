# Door 25 · Exact bilinear algorithms for split and compact octonions

29 December 2026 · CPU only · **N1 local advances, no N2 or world-priority claim**

**Split multiplication takes at most 21 ternary products in Zorn coordinates. The compact Fano cross product takes at most 20 rational or 21 ternary products. Compact multiplication takes at most 24 rational or 28 ternary products.** The split lower bound rises from 14 to **17**. The compact 24 is a reproduction of an existing bound. All three unrestricted ranks remain open.

[Coefficient lists and addition schedules](schemes_door25.json) · [Independent checker](verify_door25_tensor_records.py) · [Exact output](verify_stdout.txt) · [Verification receipt](verify_receipt.txt) · [Hashes](SHA256SUMS)

## Scoreboard and Law 4

The first column of figures is a baseline available before Door 18. It mixes direct formulas and earlier reports, identified below. The last comparison column includes preprints and public certificates as well as journal literature. A witness of length r proves an upper bound. The symbol ZT means every coefficient is in {−1,0,1} and every divisor is 1.

| Problem | Before Door 18 | Door 18 local | Door 25 local | Published literature and public evidence | Status |
|---|---:|---:|---:|---|---|
| Split, field upper | 32 direct Zorn, 28 split units | 22 | **21** in both bases | 28 in [Cariow, Cariowa and Kubsik](https://arxiv.org/abs/1503.01058) | N1 |
| Split, ZT in Zorn | 32 | 22 | **21** | No comparable shorter ternary list located | N1 |
| Split, unrestricted lower | 8 from conciseness | 14 | **17** | No sharper split bound substantiated in this audit | N1 |
| Fano, rational | 42 direct | 21 | **20** | No smaller or matching rational list located externally | N1 |
| Fano, ZT | 42 direct | 24 | **21** | No smaller or matching ternary list located externally | N1 |
| Compact, rational | 64 direct, 30 historical, 24 publicly reported | 26 in hand, 24 cited | **24** | [[REDACTED_EXCLUDED:recon_ref] D16](https://[REDACTED_EXCLUDED:recon_ref].foundation//discoveries/D16/) and [Chen L4](https://github.com/[REDACTED_EXCLUDED:recon_ref]/physics-commons/issues/992) | N0 bound, N1 local coefficient reduction |
| Compact, ZT | 64 direct, 36 by diagonal sharing | 29 | **28** | No comparable shorter ternary list located | N1 |
| Compact Fano and octonion lower | 7 by conciseness and 18 from Jain | 15 and 18 | **15 and 18** | [Jain](https://arxiv.org/abs/2608.16649) gives 18–25 over the reals for octonions | N0 |

For clarity, the field intervals proved here over **both ℚ and ℝ** are **[17,21]**, **[15,20]**, **[18,24]** in split, Fano, compact order. Over ℤ and ZT the corresponding intervals in the stored Zorn, imaginary and compact coordinates are [17,21], [15,21], [18,28]. The lower ends follow by extension of scalars. ZT is basis dependent. No division-free 21-term split-*unit* claim is made.

The search did not reach split 20, Fano 19 rational or 20 ternary, compact 23 rational, or compact 27 ternary. It supplies no impossibility result for those targets. The local results use the [expedition novelty definitions](../../../../../verification/PROTOCOL.md). Known formulas, standard techniques and retained bounds are N0. The explicit local improvements and the new obstruction certificates below are N1. The audit and replay do not establish global priority or satisfy all N2 gates.

## Reproduce the certificates

Run `./verify.sh` and `sha256sum -c SHA256SUMS` in this directory. The independent verifier uses the Python standard library and the JSON alone. It rebuilds all targets, enforces the inventory, checks each rational residual as 0/1 and expands each addition schedule. It never imports discovery or Door 18 code. There are 14 lists and 6,899 entry comparisons including two additional transported lists. The group identities, proof certificates and local rank checks are additional. The hash manifest covers the release files. It excludes itself and the pre-existing live session log. The shell runs AST checks, three isolated Python modes and two byte comparisons, then tests sign corruption, invalid divisors, accounting, wires, lift seeds and elimination pivots. All three outputs matched. No Lean or GPU was used.

The optional `replay_discovery.sh /path/to/submission/decomp.json` rebuilds the complete JSON from Door 18 and [the pinned public Chen L4 file](https://github.com/bochencs/opb-p7-tensor-rank-l4/blob/ac3d722cd420d3e909f460ceb7ae23178cfe00d7/submission/decomp.json). It checks both input digests, compiles the walk engine, stops at the winning events and compares bytes. Tested with Python 3.13.18, NumPy 2.6.0, python-flint 0.9.0 and GCC 16.2.1. The [reconstruction output](discovery_receipt.txt) records the match. Discovery needs these extra inputs. Ordinary verification is offline and self-contained.

## Exact costs

U, V, W are n by r, with one term per column. Product s is the product of the two input forms, scaled by 1/d[s] before W. Naive additions are the number of nonzeros in the three matrices minus 2r+n. A subtraction costs one addition, sign changes and copies are free. The three CSE columns give left, right and output costs. A stored wire [i,j,s] computes wire i plus s times wire j. Equal-magnitude signed pairs are replaced wherever both occur. Each wire costs one addition. The checker reconstructs every original form. These are achieved schedules, with no minimality claim.

H is the largest absolute integer entry. D is the common denominator. The last column gives counts of entries of magnitude greater than one and nonunit term divisors. In the indicated evaluation order these are separate constant scalings and divisions, outside the variable-by-variable product and addition counts. They can often be reorganized. The figures do not predict running time.

| List | r | Class | H | D | Naive | CSE left + right + output | CSE total | Scales / divisions |
|---|---:|---|---:|---:|---:|---|---:|---:|
| Z21 | 21 | ZT | 1 | 1 | 112 | 20 + 19 + 32 | **71** | 0 / 0 |
| S21 | 21 | ℚ | 2 | 2 | 211 | 30 + 31 + 47 | 108 | 19 / 20 |
| Z21lift | 21 | ℚ | 696 | 356265 | 323 | 75 + 87 + 90 | 252 | 291 / 18 |
| F20 | 20 | ℚ | 4 | 24 | 211 | 34 + 34 + 54 | **122** | 88 / 16 |
| F20projection | 20 | ℚ | 4 | 240 | 257 | 45 + 45 + 62 | 152 | 136 / 18 |
| F21T | 21 | ZT | 1 | 1 | 134 | 27 + 20 + 37 | **84** | 0 / 0 |
| F22T | 22 | ZT | 1 | 1 | 117 | 22 + 22 + 38 | 82 | 0 / 0 |
| F23T | 23 | ZT | 1 | 1 | 128 | 24 + 18 + 39 | 81 | 0 / 0 |
| O24 | 24 | ℚ | 8 | 24 | 282 | 48 + 48 + 53 | **149** | 122 / 24 |
| O24source | 24 | ℚ | 25 | 1200 | 296 | 64 + 64 + 57 | 185 | 204 / 24 |
| O28T | 28 | ZT | 1 | 1 | 206 | 24 + 29 + 56 | **109** | 0 / 0 |
| O28spin | 28 | ZT | 1 | 1 | 176 | 24 + 31 + 59 | 114 | 0 / 0 |
| O28lift | 28 | ℤ | 2 | 1 | 227 | 26 + 36 + 59 | 121 | 11 / 0 |
| H8 control | 8 | ℚ | 2 | 4 | 40 | 8 + 8 + 12 | 28 | 4 / 4 |

## Coordinates and constructions

The Zorn order is (a,b,u₁,v₁,u₂,v₂,u₃,v₃). For the second input (c,d,x,y) grouped by vectors, use
\[
(ac+u\cdot y,\quad bd+v\cdot x,\quad ax+du-v\times y,\quad cv+by+u\times x).
\]
The prompt paired u with x and v with y on the diagonal. Door 18, the isomorphism and norm composition all use the crossed pairing above. For instance, the product of two identical upper vector units vanishes.

Write H for Hamilton's quaternions. Double H by
\((a,b)(c,d)=(ac+t\bar d b, da+b\bar c)\)
with t=+1 for split and −1 for compact. The basis is (1,i,j,k,l,il,jl,−kl), so the last coordinate is negated in the second quaternion. The imaginary compact part has positive triples 123,145,167,246,275,374,365. For split unit coordinates (a,i,j,k,h,p,q,r) the matrix P sends them to
\[
(a+h,a-h,i-p,-i-p,j-q,-j-q,-k-r,k-r).
\]
The verifier checks \(P^tP=2I\) and all 64 basis products with eight outputs each. Thus the inverse is \(P^t/2\). Apply \(P^t\) to each input form and \(P^t/2\) to its output vector. Both Z lists pass again. Over ℚ(√−1), multiplying the last four coordinates by √−1 identifies the compact table with the split one. The checker verifies all powers of √−1 by parity. This complexification alone gives no real descent.

**F20 from four deletions.** Reorder Chen's three slots by old indices (0,1,2,4,3,7,5,6) and clear the output denominators. In O24source, take x equal to half the first factor of zero-based term 2 and y half the second factor of term 21. Both have norm one and xy=e₃. Use f(t)=tȳ and g(t)=x̄t. Begin a frame H with xy. For each a in the sequence e₀,e₁,e₂, append f(b)g(a) for every b present at the start of that round. Negate the final frame vector after all three rounds. The three frames A=f(H), B=g(H), H are orthonormal and
\[
 A_i B_j=\sum_k O_{ijk}H_k.
\]
This identity is checked entrywise. Retaining only the last seven rows of each frame on its corresponding factor projects the table onto Fano. Terms 2 and 21 die in the inputs, 4 and 12 in the output. The other 20 agree individually with F20projection up to scalar allocation.

Two further compact searches used automorphisms fixing a quaternion subalgebra pointwise (112 choices in the Fano scan) and the Moufang identity \((tx)(yt)=t(xy)t\) with cyclic rotation of the trace pairing (504 choices for compact multiplication). Within pairs sharing an output line, [shorten.py](shorten.py) searches exact two-dimensional changes of basis and compensates by the inverse transpose. This gives F20 and O24. The O24 denominator LCM drops from 1200 to 24. Separately, [orbit_scan.py](orbit_scan.py) tests 322 products of two imaginary reflections with their spin actions. The O28spin transport is checked independently in the verifier.

**Ternary searches.** The winning Z21 and F21T trajectories restarted from 32 and 42 sparse atoms respectively. The direct Door 18 list starts were also searched. Integer triality transformations of Z21 lowered its total nonzero count from 176 to 162. O28T descended directly from Door 18 O29. The signed-pair schedules were selected from 32 deterministic tie breaks per stage. The [Door 18 proof](../door18_tensor_complexity_fmm/DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md) assumes invariance of the summand multiset under **both** simultaneous seven-cycle shifts and cyclic slot rotation. Its 21 rational and 29 ternary minima have that scope. The new Fano lists are unconstrained.

## Proof of the unrestricted split lower bound 17

Work over ℂ. A rational or real algorithm extends there. Only the norm form and the identities below are needed, so associativity is never assumed. In split units let \(L_x y=xy\), \(L_x^\#=L_{\bar x}\), and let q have diagonal (+,+,+,+,−,−,−,−). The checker verifies
\[
 L_x^\# L_x=L_x L_x^\#=q(x)I.
\]
These identities are quadratic in x. Testing the eight basis vectors and their 28 pair sums determines every coefficient. We use the symmetric bilinear form with diagonal q, so polarizing the equation for two vectors gives twice their pairing on the right.

### Three nondegenerate directions cost at least 12

Choose an orthonormal triple \(x_0,x_1,x_2\) for q and normalize the output by \(A^{-1}\), where \(A=L_{x_0}\). The slices become I, \(B=A^{-1}L_{x_1}\), \(C=A^{-1}L_{x_2}\). The normalized adjoints \(L_{x_i}^\#A\) are I, −B, −C by polarization. Consequently \(B^2=C^2=-I\) and \(BC=-CB\). Form the three-slice exterior flattening K and the matrix R
\[
 K=\begin{pmatrix}0&C&-B\\-C&0&I\\B&-I&0\end{pmatrix},
 \qquad R=\begin{pmatrix}BC&C&-B\\-C&BC&-I\\B&I&BC\end{pmatrix}.
\]
Multiplication in the four-monomial algebra 1,B,C,BC gives \(RK=KR=2I_{24}\). The verifier performs both products symbolically in this algebra. A simple summand with first form a, second form b and output c contributes the three-by-three skew matrix of the three a-coordinates tensored with \(A^{-1}cb^t\). Its rank is at most two. Thus the price is at least 12.

### Four nondegenerate directions cost at least 13

Suppose 12 terms suffice on a nondegenerate four-space E. On every nondegenerate three-plane in E the preceding lower bound is saturated. If \(K_s\) is any summand of K then \(K^{-1}K_s\) has rank two and these twelve operators sum to the identity. Their images span a 24-space and their ranks sum to 24, hence the images form a direct sum. Uniqueness of the component decomposition makes each operator the projector onto its image. Its trace is 2.

Fix one term (a,b,c) of the original four-space algorithm. In an orthonormal basis of E write a as a column of values and define the linear form \(f(x)=b^t L_x^\# c\) in the same way. For an orthonormal triple spanning a plane with orthogonal projection P, block multiplication under the trace gives
\[
 2=\operatorname{tr}(RK_s/2)
 = b^t(a(x_0) I-a(x_1) B-a(x_2) C)A^{-1}c
 = \sum_{i=0}^2 a(x_i) f(x_i)=f^t P a .
\]
The second equality uses the three block coefficients I,−B,−C checked by the verifier. The third uses \(L_{x_i}^\#A\) above. In particular the same a and f must work for every plane, even as the normalizing A changes.

Put \(H=(af^t+fa^t)/2\). Then \(\operatorname{tr}(PH)=2\). Take the ten planes with normals \(u=e_i\) or \(u=e_i+e_j\) for i<j in the orthonormal four-frame. These are all nonisotropic. The projectors \(P=I-uu^t/(u^tu)\) give a ten-by-ten system on symmetric H. Exact elimination gives full rank and the verifier checks the solution \(H=(2/3)I_4\). Its rank four contradicts the rank at most two of a symmetrized outer product. This excludes 12.

### Substitution

The first forms span the dual eight-space since a slice vanishing on every right input also vanishes on the unit, forcing its left input to be zero. Select a basis among them. The Gram matrix for the dual norm in this basis is nonsingular and symmetric. Pivot on any nonzero diagonal or, if all diagonals vanish, on a nonzero off-diagonal and the corresponding two principal indices. The latter two-by-two determinant is the negative square of that entry. The Schur complement stays nonsingular by the block determinant identity. The chosen principal submatrix stays nonsingular by the same identity. Stop on first reaching at least four indices. The only possible sizes are four and five.

The common annihilator of the selected forms is nondegenerate because under the norm identification it is the orthogonal complement of a nondegenerate span. Restriction kills at least that many terms. Four killed leave a four-space costing 13. Five killed leave a three-space costing 12. Hence **r ≥ min(4+13,5+12) = 17**, also for complex rank. The verifier checks the pivot-size paths, the algebraic identities, the trace system and the final prices. The general linear-algebra deductions are given here as a mathematical proof. This is a rank argument and gives no border-rank claim.

### Compact pencil checks

For compact multiplication the checker verifies the analogous norm identities and transpose relation. For Fano it verifies skewness and \(L_x^2=xx^t-(x^tx)I\) by polarization. Nonzero real slices are respectively invertible or have kernel exactly the input line. In dimension n annihilate n−2 independent first forms, leaving a real plane with orthonormal basis x,y. Delete identically zero terms. The remaining pencil has a factorization \(U D(s,t) V^t\) with both outer factors of full row rank n by trivial common left and right kernels. Every nonzero real diagonal form survives at (1,i). For \(z=x+iy\), the compact identity \(L_z^t L_z=0\) implies rank at most four. For Fano, \(L_z^2=zz^t\) gives the same upper bound by Sylvester's inequality. If m terms survive, \(2n-m\le4\), hence \(r\ge n-2+2n-4\). This retains 18 and 15. Plain associative Alder–Strassen hypotheses do not hold here. The three-slice and pencil tests supplied no further compact improvement. No exhaustive search of Young flattenings or pencil types is claimed.

## What local changes can and cannot do

**Ordinary flips.** Group terms by a projective line in a designated slot. In each other slot the verifier checks that the concatenation of any two different groups has independent columns. Thus within-group columns are independent, and the spans of different groups intersect only at zero. The only possible shared factors are in the designated slot within a group. A flip there changes two bases of the same matrix factorization contragrediently, preserving these conditions. No sequence of such flips can create the dependencies needed for a merge or a common-factor linear-dependence reduction. Invertible changes in any slot preserve the argument. This applies to Z21 (21 first-slot groups), F20 (19 output groups), O24 (20 output groups), and O28T (26 first-slot groups). It makes no assertion about a walk allowed to add terms.

**Any replacement of up to six original summands.** The checker verifies independence of all paired columns in each mode modulo 101. Thus six independent single columns in any mode suffice for unfolding rank six. In each remaining case it projects one slot to three dimensions and computes the rank of the exterior-degree-one flattening modulo 101 with the actual term weights. Rank at least 11 forces at least six terms since a simple tensor contributes at most two. Denominators here are units modulo 101. The nonzero minors lift to characteristic zero. Enumerating in increasing index order covers all six-subsets. The existing six terms give the matching upper bound.

| List | Ordinary flattening | Exterior test | Exact rank-six blocks |
|---|---:|---:|---:|
| Z21 | 53,893 | 371 | 54,264 |
| F20 | 38,552 | 208 | 38,760 |
| F21T | 53,624 | 640 | 54,264 |
| O24 | 134,517 | 79 | 134,596 |
| O28T | 373,246 | 3,494 | 376,740 |
| **Total** | **653,832** | **4,792** | **658,624** |

A shorter replacement for a smaller subset would also shorten a six-subset containing it. This proves the stated obstruction even with an unrestricted dictionary over ℂ. It concerns these lists at their current positions. It allows equal-length replacements, moves involving more terms and unrelated shorter schemes.

## Search record and failed lifts

[walk.cpp](walk.cpp) implements integer or finite-field flips, merges and temporary expansions. This is the [Kauers–Moosbauer flip graph](https://arxiv.org/abs/2212.01175) idea applied to these tensors. With one common factor suppressed, a typical move is
\[
 a\otimes b+c\otimes d=(a+q c)\otimes b+c\otimes(d-q b).
\]
The signed implementation normalizes signs and rejects coefficients outside the requested alphabet. Binary and ternary fields use their own addition. The separate [rational engine](rational.py) performs exact weighted flips with primitive column normalization, including integral runs. Height cutoffs, a preference for repeated factors and random restarts make these searches heuristic.

[The 64 recorded C++ runs](search_runs.tsv) include 49 ZT runs with 159,776,165,980 proposals and 52,819,243,815 accepted flips, seven binary runs and eight mod-three runs. Repeated states and moves count. Reductions include undoing a temporary expansion. The independent binary batch below is separate. [The ℚ and ℤ walks](rational_runs.txt) used 450 starts of 80 steps per row, seed 142503. They included the five named Door 18 starts, O24, the new best lists, a 31-term Zorn start with Strassen on the first split quaternion block, four H8 blocks via Cayley–Dickson, and scalar extensions of F20, F21 and F21T. H8 uses the four C₂² Walsh characters and four signed corrections. It realizes the classical eight-product count. No identification of its coefficients with a particular de Groote listing is assumed. Its 64 equations are checked. The direct extension of Fano uses eight diagonal products and seven scalar/imaginary pair polarizations. The structured starts did not improve a frontier.

For individual runs, invoke `walk modulus seed tag steps radius stop restarts < input`. Modulus zero means signed ternary. Negative radius forces a fresh start and longer reduction chains. Output names append the new length to the tag. [prepare.py](prepare.py) makes the Door 18, sparse and polarization starts. [extra_inputs.py](extra_inputs.py) makes the other polarizations, compact extensions and spin starts after the corresponding base walks. Inputs named after a previous tag use its saved list. The full walk logs are summarized by deterministic counts. For the O28-based continuation rows prefixed by y, the input is the preceding O29 descent with the specified suffix. The receipt for the winning paths stops early, unlike the full budget rows.

| Winning path | Initial list | Zero-based restart, round | Flips at first hit |
|---|---|---|---:|
| sZ22-2 | sparse Zorn | 2562, 22 | 223,779,434 |
| sF24-5 | sparse Fano | 32792, 40 | 899,684,142 |
| O29-2 | Door 18 O29 | 908, 31 | 157,086,488 |

**Lifting.** For the list B and its tensor map T, solve
\[
 J_T(B)\Delta=(T_{\rm target}-T(B))/p^e\pmod p
\]
before adding \(p^e\Delta\). [lifting.py](lifting.py) tries fixed support then unrestricted support at the first step, freezes free variables, solves a nonsingular minor and checks the dependent rows. It attempts centered integer and bounded rational recovery, with full equality required. A failed later branch does not exclude other choices. Both successful seeds are stored, and exact term reduction back to the seeds is checked.

* **Z21lift** came from binary restart 1151, seed 5802, with rational reconstruction at exponent 22. The initial Door 18 binary descent mZ222.21 had no lift even to modulus four. The deeper binary 20-term candidate failed there too.
* **O28lift** came from mO293.28 at modulus nine and uses height two. The binary 27-term candidates tested did not lift to modulus four.
* A 19-term Fano candidate over the three-element field passed the first unrestricted system, then the chosen branch failed at modulus 27. The 19-term binary candidate failed at modulus four. Neither gives a characteristic-zero improvement.

[Modular log](modular_runs.txt) records the individual linear systems. The extra binary batch used 1,400 seeds per problem, alternating Door 18 and fresh starts, with seed 4651+s, steps 1000, radius −2 and ten restarts. Of 1,302 split 21-term hits, 1,301 failed at modulus four and one became Z21lift. Of 1,399 Fano 23-term hits, eight reached modulus four and those branches failed at eight. All 1,399 compact 27-term hits failed at four. Counts describe these runs, with possible duplicates. The product lists and the proved bounds are independent of these search statistics.

## Prior-art audit and its limits

**Local, read directly.** Checked the [Door 18 report](../door18_tensor_complexity_fmm/DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md), [coefficient file](../door18_tensor_complexity_fmm/schemes.json), verifier, search and replay output. The input digest is pinned in prepare.py. Door 18's 1,188,864 to 12,072 comparison concerns restricted replacement probes on small matrix multiplication dictionaries. It is separate from the six-term proof here.

Under the expedition scratch root, a bounded ripgrep filename pass to depth 12 excluding log files and Lean sources found 425 names, with 0 matching opb-p7, 2 [REDACTED_EXCLUDED:recon_ref], 248 octonion, 2 fmm-oblique and 173 local49. A second case-insensitive pass to depth 10 over Markdown, text, Python and JSON at most 2 MiB found 607 files mentioning at least one key. This was a snapshot before the new outputs. Relevant checks included the following.

* `portal_receipts/[REDACTED_EXCLUDED:recon_ref]__[REDACTED_EXCLUDED:recon_ref]-bench.json` contains repository metadata. `[REDACTED_EXCLUDED:recon_ref]_SPEC.md` covers redaction. Neither is a multiplication witness.
* The Door 7 fmm-oblique snapshot, `sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/README.md` and `sprint_dec24/opus56_v26_unrestricted_mod4_lift/data/seeds/local49_lift.tsv` led to matrix-product circuits and lift diagnostics. No competing octonion list was identified there.
* `sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/exploration/refs/24760753.json` contains a [Machina Mundi release record](https://doi.org/10.5281/zenodo.24760753) for a real 24-term existence result with signed symmetry. Only the local metadata was inspected. No certificate from that release was run.

**Public evidence, read directly.** The [2015 split preprint abstract](https://arxiv.org/abs/1503.01058) credits three authors including Bartosz Kubsik and reports 28 real multiplications and 92 additions. Its arithmetic was not independently reproduced. The [Cariow–Cariowa compact article page](https://radioelektronika.org/article/view/S0735272712100056) and [Jain abstract](https://arxiv.org/abs/2608.16649) were checked. The historical 30 and Jain real interval are literature figures. The [D16 page](https://[REDACTED_EXCLUDED:recon_ref].foundation//discoveries/D16/) reports rational 24 and no expert sign-off for that result. The gated run archive was not accessed.

The public [Problem 7 page](https://[REDACTED_EXCLUDED:recon_ref].foundation//tasks/physics-algebra-tensor-rank/) led to [accepted submission 992](https://github.com/[REDACTED_EXCLUDED:recon_ref]/physics-commons/issues/992). This is a distinct route to an explicit rational witness. The old [L3 file](https://github.com/bochencs/opb-p7-tensor-rank/blob/bdd2fd10197b6bd26310b799ffcdd67f421cdded/submission/decomp.json) reproduces Door 18 O26 exactly after conversion. The [L4 file](https://github.com/bochencs/opb-p7-tensor-rank-l4/blob/ac3d722cd420d3e909f460ceb7ae23178cfe00d7/submission/decomp.json) supplies O24source. Both octonion sections were fetched and compared using rational arithmetic. The full-file SHA-256 digests are

| Source | SHA-256 |
|---|---|
| Chen L3 | `70b0d6f63e28791175fb70f4f3fa454ff02ceb75c72dfd54d4ceb2e34b85cb7f` |
| Chen L4 | `496810094c413c31a84253426cce973b5e76385c487b58ef5951cac561cc21b1` |

**Gaps.** Additional web queries combined split octonions, Zorn, tensor rank, bilinear complexity, seven-dimensional cross product, Fano, G₂, and rank 23 or 24 octonion certificates. Searches can miss equivalent tensors under different names, unpublished lists, private submissions, gated material and alternative coefficient conventions. No paywall was bypassed. No exhaustive classification of tensor orbits or worldwide priority determination was performed.

**Verdict.** Four local upper bounds improved, the public compact rational bound was reproduced, and the split lower bound increased by three. The remaining intervals and the failed search targets above are open in this work.
