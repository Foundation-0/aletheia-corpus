# What survives removal of the sphere?

## Decision on LPI-189

**Some of the pattern is removable. There is no identified percentage of the research programme that is synthetic.** With the same 20 queries and fixed content labels, the joint intervention reduced the non-geometric count from 20 to 13 in 120 slots and left the geometric count at 25. The differential drop is **7/120**. On this benchmark the change in ranking alone reproduced the full non-geometric drop. Hub removal alone changed none of those 120 memberships. A second experiment removing only the length denominators from a three-way score moved both counts *up*. Any claim that deleting a spherical representation systematically removes spherical results fails.

**The exact original form depends on the observation.** An invertible chart gives back a point. A quotient gives a class. A retained physical law or statistic may still require a quadratic form. The closest defensible meaning of “pure untainted original form” is the recoverable datum for a named observable, with its field, domain and missing parameters stated. A record seldom specifies how it came to exist.

| Retained record | What an inverse can produce | What must be supplied or kept |
|---|---|---|
| Rotation off the pole | Unique rational skew matrix in the chosen frame | A different chart at a half-turn, and the metric if distances matter |
| Unit positive coordinates | Probabilities \(p_i=x_i^2\), with an affine mixture law | Square roots for the converse, positive support for log coordinates |
| Scattering data | Finite admittance or impedance on its own chart | Which port convention and which excluded eigenvalue |
| Normalized rows or Gram | Positive rays or angles up to common orthogonal action | Radii, zero mask and possibly a frame |
| Order tests and prime divisibility | Bounds and nested residue classes | Complete separating tests and the chosen valuation |
| CRT and marked lattices | Glued residue and integral index | Original objective, integral marking and any height pairing |
| Balanced charges at a fixed point | Stiffness ratios | Distance law and one positive scale |
| Second moments | A quadratic statistic | Signed higher moments for asymmetry |

**Join rule.** I used the two independent reports recorded in `PINGPONG_STATUS.json`. The tooling fork supplied the corpus experiment and the mathematical fork supplied the inverse-domain audit. The additional adversarial note in `work/STAGE_S0_LENS2_adversarial_redteam.md` belongs to the tooling family. I counted that family once. I retested their disagreements below. Paths beginning with `tools/`, `studies/`, `track-` or `scratch/` start at the expedition root. `work/` is beside this report. `pkg/` is under `scratch/pr_stage/pr_math0_anti_holospheric_cancellation/`.

## Gestalt-first fold, §10

### Q1. What is the attractor?

Repeated searches favor words connected to many nodes. Repeated quotienting favors standard representatives. A positive ray can meet either a unit sphere or a sum-one simplex, and a conserved norm can impose a shell even before we choose a representative. The first diagnostic is to rescale the raw input. A direction survives, an energy changes, and a keyword route may stay fixed even when the geometry disappears.

### Q2. Where is the erasure boundary?

For a record \(f:X\to Y\) and observable \(g:X\to Z\), there is a decoder on the image precisely when
\[
                  f(x)=f(y)\quad\Longrightarrow\quad g(x)=g(y).
\]
Substitution proves necessity. Choose any preimage and evaluate \(g\) there for sufficiency. This is kernel-checked at `pkg/Cancellation.lean:12`. Taking \(g\) to be the identity tests full recovery. Use pairs of points and their original distance to test metric recovery. Even a perfectly recoverable distance can differ from the new default metric. A singular denominator creates a domain failure, separate from a collision between two recorded inputs.

### Q3. Where do the dual pistons collide?

The forward piston imposes the invariance desired for comparison. The reverse piston demands enough information to reconstruct an observable. The collision line is the first equal record with unequal answers, or a denominator at which the proposed chart has no solution. For example, \(x\) and \(2x\) give the same direction and different energies. Attaching the radius repairs that failure. Attaching a radius cannot repair \(A(I+U)=I-U\) at a half-turn. Change charts there. This test itself needs a second peel. Choice on a fiber says nothing about computability, stability or the cost of finding a representative.

## What the interventions actually measured

The fixed content label matches a lexicon in title plus summary. The separate tag label uses the baseline graph. See `work/verify_tooling_imprint_cancellation.py:66`, `work/verify_tooling_imprint_cancellation.py:68` and `work/verify_tooling_imprint_cancellation.py:532`. Both are proxies. A hit on “astrolabe” can count without any spherical theorem. Neither label grades the usefulness of a result.

### Exact paired experiment and crossed controls

There are ten queries per group and twelve distinct returned IDs per query in every arm. Entries are **counts out of 120**. Overlap counts query–document pairs retained from the baseline, ignoring rank. The same document on two queries occupies two slots.

| Graph intervention | Ranker | Non-geom. content | Geom. content | Non-geom. tags | Geom. tags | Overlap non-geom./geom. |
|---|---|---:|---:|---:|---:|---:|
| None | Baseline | 20 | 25 | 69 | 69 | 120 / 120 |
| Remove three hubs | Baseline | 20 | 24 | 69 | 68 | 120 / 118 |
| None | Replacement | 13 | 24 | 67 | 66 | 89 / 88 |
| Remove three hubs | Replacement | 13 | 25 | 68 | 67 | 90 / 85 |

Let \(\Delta_c=(H_{\rm base,c}-H_{\rm joint,c})/120\) for hit counts \(H\), and \(\Delta_{\rm holo}=\Delta_{\rm nongeom}-\Delta_{\rm geom}\). Content gives \(7/120,0,7/120\) respectively. The tag results are \(1/120,1/60,-1/120\). The non-geometric content reduction is \(7/20\) relative to its baseline, a different denominator from all retrieval slots. It is a net count. The ten non-geometric changes are \(0,2,0,1,1,1,0,0,0,2\). The geometric changes are \(1,0,3,-2,1,0,-1,0,-2,0\). The packing query loses three and Fisher gains two. Zero net change masks 35 replaced geometric results.

The geometric effect of hub removal changes sign with the ranker, from \(+1/120\) to \(-1/120\) in drop units. The non-geometric hub effect is zero with either ranker under the content label. The rank intervention changes the dense channel, the seeds and fusion together. This design cannot isolate the effect of cosine alone. The 20 hand-selected queries give no population sampling law. The fork A conclusions at `STAGE_S0_FORK_MISTRAL_TOOLING.md:258` about undamaged relevance and the adversarial note's proposed lower-bound interpretation are both unsupported.

The graph uses 1,398 index records, catalog operators, weighted hub edges and recorded top connections. Baseline scoring uses length-normalized overlap, term-count cosine ordered by cross products, integer two-hop propagation and weighted reciprocal ranks. The replacement uses query-coordinate \(\ell_1\), Jaccard, Borda and different seeds. This is a **hand-rolled** partial graph and ranker. See `work/verify_tooling_imprint_cancellation.py:317`, `work/verify_tooling_imprint_cancellation.py:365`, `work/verify_tooling_imprint_cancellation.py:393` and `work/verify_tooling_imprint_cancellation.py:470`. The staged run reproduced every baseline and joint query record and added crossed arms. `work/join/factorial.txt` records an independent crossing using the unchanged fork script.

**Correction to the labeling mechanism.** Exactly 690/1,398 = 115/233 records had a selected tag *before* graph enrichment, and 690 afterward. The enrichment union can only add matches. Its incremental count here is zero. The fixed content rate is 240/1,398 = 40/233. Widespread pre-existing labels are measurable. Attributing them all to this graph build is incorrect.

### Projection-only stress test

For nonzero integer count vectors \(q,d\) and the all-ones vocabulary anchor \(a\), rank by \(P=(q\cdot d)(d\cdot a)(a\cdot q)\). The unit-row triple is exactly \(P/[(q\cdot q)(d\cdot d)(a\cdot a)]\). Replace that score with \(P\) on the same candidates, with no hubs or fusion. Every query has at least 55 positive candidates. See `pkg/scripts/verify_tooling_imprint_cancellation.py:482`.

| Arm | Non-geom. content | Geom. content |
|---|---:|---:|
| Unit triple | 46 | 55 |
| Raw triple | 95 | 105 |
| Drop | −49/120 | −50/120 |

The differential is \(1/120\) despite both drops being negative. The raw product rewards long documents through \(d\cdot a\). This is a concrete counterexample to monotonic debiasing under de-normalization. The choice of anchor and count vectors makes this a sensitivity test of the algebraic projection, separate from the deployed feature extractor.

### Read-only database control

I also ran the actual stage-one query function, with filtering off and the default dense backend absent. The local database has 1,803 non-taxonomy nodes and a different source hash (`c7f4d5c6…` versus `78f68361…`). I then removed the selected hub nodes, edges, tag matches and seeds in memory, holding the observed search list fixed apart from those deletions. Finally I fused that stripped ranking at depth 80 with the two exact replacement lists by Borda. Baseline, hubs only and final counts were **23 → 22 → 15** and **35 → 37 → 32**. The joint drops are \(8/120\) and \(3/120\), a differential \(5/120=1/24\). See `work/live_control.py:29` and `work/join/live.json`.

These are exact counts of observed rankings. SQLite BM25 internally uses real-valued scoring. This control sits outside the zero-float benchmark. No neural query vectors, portal expansion or deployed spectral decomposition ran in it. Combining it with the 1,398-node experiment would confound corpus and intervention. **KG-TOOL establishes sensitivity under specified controls. An exact end-to-end estimate for all six deployed tools remains open.**

## Per-wall False-Bedrock Sieve, §3.4

Each wall starts as **FALSE_BEDROCK_SUSPECT**. T1 separates prototype from implementation. T2 changes basis or metric. T3 tries the inverse, dual or quotient. T4 states the surviving certificate or the unresolved assertion.

### W1. Cayley vocabulary

- **T1.** A quaternion multiplication law is a prototype. `tools/epistemic_rag_graph.py:150` and `tools/epistemic_web_indexer.py:161` assign words including “holosphere” to the unitary hub. There is no independent `holosphere` hub or raw tag in this snapshot.
- **T2.** Changing scoring leaves substring matches intact. A generic “unitary” match cannot certify a three-sphere.
- **T3.** Remove `cayley_su2_unitary` with its incident edges and seed rule. Leave literal document content visible to the frozen classifier.
- **T4.** Zero cancelled hub matches certifies implementation of removal. The tag's geometric necessity is FALSE_BEDROCK_SUSPECT.

### W2. Packing and arithmetic

- **T1.** `tools/epistemic_rag_graph.py:275` and `tools/epistemic_web_indexer.py:241` put “coprime”, “amicable” and “divisor” alongside packing.
- **T2.** Both affected arithmetic queries trigger the hub under either ranker on the original graph.
- **T3.** Removing the hub changes the non-geometric fingerprint fraction from 2/10 to zero. Both queries retain their content counts under joint ablation.
- **T4.** The mixed vocabulary is certified. A divisibility argument implying a packing structure from those keywords alone is FALSE_BEDROCK_SUSPECT.

### W3. Harmonic vocabulary

- **T1.** `tools/epistemic_rag_graph.py:205` groups generic spectral and Fourier language with spherical harmonics.
- **T2.** Fourier modes on a finite cycle require no spherical harmonic basis. A metric swap cannot disambiguate the word.
- **T3.** Remove `spherical_harmonic_gegenbauer`. The joint Fourier query rises from zero content matches to two.
- **T4.** This falsifies a per-query monotone decrease for the joint intervention. It does not isolate that hub's effect.

### W4. Ranking, spectral features and raw scale

- **T1.** `tools/caelis_interpose.py:26` delegates to a feature path at `studies/caelis-v1/caelis/caelis_interpose.py:244`. `tools/epistemic_rag_graph.py:1532` uses FTS5 and `tools/epistemic_rag_graph.py:1593` normalizes optional dense rows. `tools/epistemic_rag_spectral_rerank.py:104` normalizes blocks and `tools/epistemic_rag_spectral_rerank.py:413` fits an SVD.
- **T2.** The crossed experiment tests a bundle of replacements. For an ideal unit map, \((3k,4k)\) always gives \((3/5,4/5)\) for \(k>0\). A sum-one section gives \((3/7,4/7)\). Neither chooses \(k\).
- **T3.** Keep \(D=\mathrm{diag}(r_i)\) and a zero mask. Raw Gram is \(DGD\), while actual rows additionally need directions in a chosen frame. With an unanchored Gram a common orthogonal action is invisible. For the regularized rule at `studies/caelis-v1/caelis/modeling_caelis.py:66`, the ideal real diagonal \(s=r^2/(r^2+\epsilon^2)\) would instead give \(r^2=\epsilon^2s/(1-s)\) for known positive \(\epsilon\) and \(s<1\).
- **T4.** Scale loss is certified for exact unit normalization. Rounding to \(s=1\), clamping, summary selection and quantization can destroy the regularized inverse. Transferring the exact quotient claim to every stored feature is FALSE_BEDROCK_SUSPECT.

### W5. Portal expansion

- **T1.** Three of seven architecture terms are “holosphere”, “cayley” and “holoemit” at `tools/portal_ingest_interpose.py:32`. Lookup is at `tools/portal_ingest_interpose.py:316`.
- **T2.** A different distance still sees the injected terms.
- **T3.** Erasing the three leaves four anchors. Replaying raw queries without the expansion is the appropriate control.
- **T4.** The count is exact. The causal contribution to portal results is FALSE_BEDROCK_SUSPECT because the rank experiments do not invoke that path.

### W6. Braid cards

- **T1.** `tools/braid_matcher.py:1410` records a Cayley key. `tools/braid_matcher.py:2139` records a failed projection.
- **T2.** Rational priority at `tools/braid_matcher.py:2425` can score either card. The card name supplies no metric theorem.
- **T3.** Reverse the evidence selection and retain the failed card. A recorded loss of 6.69 percentage points counters selective reporting. I did not rerun the underlying training.
- **T4.** Evidence of a vocabulary choice survives. Universal effectiveness of the proposed remedy is FALSE_BEDROCK_SUSPECT.

### W7. Fisher coordinates, mixtures and curvature

- **T1.** On the closed unit orthant send \(x\) to \(p=x^2\) componentwise. Mass becomes \(\sum p_i=1\). Nonnegative roots are unique because \((x-y)(x+y)=0\). The inverse exists on the whole simplex in a linearly ordered field admitting square roots of nonnegative elements, and on exactly the liftable probabilities over \(\mathbb Q\). For a radius-two embedding divide the squares by four. Dropping the nonnegative restriction identifies signs. See `pkg/Cancellation/Simplex.lean:58` and `pkg/Cancellation/Simplex.lean:71`.
- **T2.** The simplex is convex. The lifted segment is \(\sqrt{(1-t)x^2+ty^2}\). Averaging two distinct coordinate vertices in ambient space gives squared norm \(1/2\). The probability midpoint has no rational root since the reduced denominator of a rational square is a square. Both failures survive exact arithmetic. See `pkg/Cancellation/Simplex.lean:81` and `pkg/Cancellation/Simplex.lean:98`. On the interior \(dp_i=2x_i\,dx_i\) gives \(\sum dp_i\,dq_i/p_i=4\sum dx_i\,dy_i\) for two tangent variations at one point. TV instead uses half the sum of absolute differences. Its squared parallelogram defect on \((1,0,-1),(0,1,-1)\) is \(1\).
- **T3.** Take independent coordinates \(\eta_i=p_i\) and the final outcome \(r=1-\sum_i p_i>0\). For \(F=\sum p_i\log p_i+r\log r\) with the sum over independent coordinates, the gradient is \(\theta_i=\log(p_i/r)\). Hence \(p_i=e^{\theta_i}/(1+\sum_j e^{\theta_j})\) and \(F^*=-\log r\). Substitution gives \(D_F(p,q)=\sum_{\rm all}p_i\log(p_i/q_i)=D_{F^*}(\theta(q),\theta(p))\). The Hessian and inverse act by
  \[
  (H_pv)_i=v_i/p_i+\sum_jv_j/r,\qquad
  (D_pw)_i=p_i(w_i-\sum_jp_jw_j).
  \]
  Mixture transport fixes \(v\). Dual transport fixes \(H_pv\), giving \(D_qH_pv\) at \(q\). The two inverse identities make composition path independent. Lean proves the identities, transport and Bregman algebra at `pkg/Cancellation/Dual.lean:30`, `pkg/Cancellation/Dual.lean:61`, `pkg/Cancellation/Dual.lean:94` and the pullback at `pkg/Cancellation/Dual.lean:111`. The logarithm values are parameters in that algebra. At `pkg/Cancellation/Dual.lean:141` the scalar inequality \(a-b\le a(L(a)-L(b))\) for positive inputs suffices to prove nonnegative divergence. For \(L=\log\) use \(\log(b/a)\le b/a-1\).
- **T4.** The affine connections with zero coefficients in \(\eta\) and \(\theta\) have \(R^{(-1)}=R^{(+1)}=0\). In mixture coordinates the dual coefficients are \(A_i=H^{-1}\partial_iH\). Differentiating the inverse and cancelling mixed derivatives yields \(R_{ij}(t)=t(t-1)[A_i,A_j]\) for coefficients \(tA_i\). The symmetric midpoint is the metric connection by Hessian symmetry. The pullback above identifies its geometry with radius two. The second fundamental form there is \(\pm g/2\), hence the Gauss equation gives sectional curvature \(1/4\) where tangent two-planes exist. Binary laws have no such plane. Faces require separate support charts. Flattening this metric by a coordinate relabeling is false. The differential arguments here are analytic derivations, with an exact two-dimensional check in `work/verify_inverse_cancellation_exact.py:196`.

### W8. Circle and rotation charts

- **T1.** For \(C(A)=(I-A)(I+A)^{-1}\), the scalar convention \(C(-it)=x+iy\) gives \(x=(1-t^2)/(1+t^2)\), \(y=2t/(1+t^2)\), \(t=y/(1+x)\). Gaussian rational multiplication is implemented in real and imaginary parts at `pkg/Cancellation/Scalar.lean:16`. The reverse identity and singular case are at `pkg/Cancellation/Scalar.lean:136` and `pkg/Cancellation/Scalar.lean:51`.
- **T2.** For rational skew matrices the determinants of \(I+A\) in dimensions two and three are \(1+a_{12}^2\) and \(1+a_{12}^2+a_{13}^2+a_{23}^2\). They are strictly positive. These are entrywise results at `pkg/Cancellation/M2.lean:54` and `pkg/Cancellation/M3.lean:68`. No acute-angle bound is required. The circle arclength element squared in \(t\) is \(4\,dt^2/(1+t^2)^2\). A flat parameter domain does not force a constant metric coefficient.
- **T3.** Write \(U(I+A)=I-A\). Comparing \((I-A)^T(I-A)\) and \((I+A)^T(I+A)\) gives equality exactly for skew \(A\). Cancelling the invertible denominator gives \(U^TU=I\). Transposition gives equal determinants, hence \(\det U=1\). The denominator commutes with its numerator. Reversing the equation and using the same Gram identity gives the converse. The two charts are inverse in `pkg/Cancellation/M2.lean:137` and `pkg/Cancellation/M3.lean:153`.
- **T4.** Even the one-sided equation \(A(I+U)=I-U\) forces \((I+A)(I+U)=2I\). A zero determinant contradicts \(2^d\ne0\). Conversely the adjugate divided by the nonzero determinant solves the equation uniquely. See `pkg/Cancellation/Chart.lean:73`. This proves impossibility in this chart, including \(-I_2\) and \(\mathrm{diag}(-1,-1,1)\). The real sequence \(t=n\) has \(1+x=2/(1+n^2)\), displaying the blow-up. Changing the excluded point can cover the original pole.

### W9. Spin versus rotation

- **T1.** The stereographic quaternion in `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:130` is \(q=(1-\|w\|^2,2w)/(1+\|w\|^2)\).
- **T2.** The inverse \(w=q_v/(1+q_0)\) excludes the spin element \(-1\). Changing to the rotation representation identifies \(q\) with \(-q\). The Euler–Rodrigues numerator and scaled orthogonality appear at `studies/nedo-caelis-precond-v1/lean/NedoCaelisPrecond.lean:1319` and `studies/nedo-caelis-precond-v1/lean/NedoCaelisPrecond.lean:1340`.
- **T3.** For \(q=(a,v)\ne0\) and \(N=a^2+v^Tv\), the rotation has \(\det(I+R)=8a^2/N\) and \(C(R)=-[v]_\times/a\) when \(a\ne0\). These follow by expanding the rotation numerator, whose determinant is recorded at `studies/nedo-caelis-precond-v1/lean/NedoCaelisPrecond.lean:1383`. The Python comparison at `work/verify_inverse_cancellation_exact.py:105` uses independent matrix elimination.
- **T4.** Spin \(-1\) maps to identity. Pure imaginary spinors give half-turns. The excluded real rotation axes form \(\mathbb{RP}^2\). Compact real rotation groups cannot be homeomorphic to their full positive-dimensional vector algebras. This topological argument has a different scope from rational algebraic impossibility. A single common antipode for the two descriptions is false.

### W10. Passive scattering and port orientation

- **T1.** Write \(S=(Z-I)(Z+I)^{-1}\) and suppose \(Z+Z^*\succeq0\). An eigenvector of eigenvalue \(-1\) would give a strictly negative quadratic value, so \(I+Z\) is invertible in finite dimension. See `studies/unified-schur-certifier-v1/lean/UnifiedSchurCayley.lean:402` for the scalar prototype.
- **T2.** Multiplication gives \((I+Z)^*(I-S^*S)(I+Z)=2(Z+Z^*)\). Zero defect encodes losslessness. A norm-one contraction such as \(\mathrm{diag}(1,0)\) can still have nonzero defect. The whole contraction ball is convex.
- **T3.** Impedance is \(Z=C(-S)\). Admittance is \(Y=C(S)\). Where both exist, \(ZY=I\). With \(T=I+S\), \(T^*(Y+Y^*)T=2(I-S^*S)\). In scalars \(\Re Y=(1-|S|^2)/|1+S|^2\). The Gaussian rational bijections and reciprocal identity are proved at `pkg/Cancellation/Scalar.lean:100`, `pkg/Cancellation/Scalar.lean:156` and `pkg/Cancellation/Scalar.lean:188`.
- **T4.** \(Z=0\) gives \(S=-I\), where admittance fails. \(S=I\) gives \(Y=0\), where impedance fails. For matrices an offending eigenvalue suffices. The signs cannot be merged. Matrix positivity here follows from the displayed congruences and has finite probes at `work/verify_inverse_cancellation_exact.py:153`.

### W11. Strassen order and the diagonal

- **T1.** The external theorem at `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Tensor/Duality.lean:244` quantifies over admissible functionals with \(U\le F.\mathrm{logBounds}\) and strict \(F(a)<\exp x\). It assumes a finite implied bound for each class at `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Tensor/Duality.lean:220`.
- **T2.** In a testable rational model, generate the cone by \((1,0),(1,2)\). Coordinates \(x-y/2,y/2\) reconstruct \((x,y)\). A negative coordinate separates. Dropping the first accepts \((1,3)\). No vector–covector identification is used.
- **T3.** The tensor proof builds a violating functional from failure of an implied bound by the equations lemma. The local proof instead starts from existence of nonnegative coefficients and proves coordinate testing equivalent, then derives a strict-test implication. More strongly, for every linear test \(F\) nonnegative on both generators and normalized by \(F(2,2)=1\), write \(F\) as the weighted sum of its two generator values in those coordinates. Testing all such \(F\) is equivalent to membership. Thus \(F(x)<b\) for all of them implies \(b(2,2)-x\) lies in the cone. The coordinate witnesses and the strict example \(x=(2,2), b=2\) prevent vacuity. See `pkg/Cancellation/Order.lean:282`, `pkg/Cancellation/Order.lean:292` and `pkg/Cancellation/Order.lean:305`. Boolean diagonalization takes \(d_i=\neg f_i(i)\). The actual seed uses quarter-turn tolerances at `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Diagonalization/NoVertexReduction.lean:96`.
- **T4.** Order and evaluation suffice for the local statements at `pkg/Cancellation/Order.lean:23`, `pkg/Cancellation/Order.lean:33` and `pkg/Cancellation/Order.lean:51`. This is a CUSTOM_DEF model. The abstract coordinate lemma alone needs mutual inverses, and only the concrete generators supply this linear example. No complete reproof of tensor separation is claimed. The source explicitly returns to a non-tree metric and quadratic behavior at `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Main.lean:18`.

### W12. Prime valuation, trees and centers

- **T1.** For nonzero integers define \(v_p(x)\) as the greatest \(k\) with \(p^k\mid x\). The search bound \(|x|\) suffices because \(k<2^k\le p^k\le|x|\) for any such \(k\). Treat zero separately.
- **T2.** Divisibility is closed under addition. Taking the smaller depth gives \(|x+y|_p\le\max(|x|_p,|y|_p)\). Prime divisibility makes depth additive on nonzero products. Cancelling common factors then passes this inequality to arbitrary rationals. See `pkg/Cancellation/Order.lean:90`, `pkg/Cancellation/Order.lean:179`, `pkg/Cancellation/Order.lean:213` and `pkg/Cancellation/Order.lean:222`.
- **T3.** Quotient by successive residue levels. Intersecting balls of differing levels nest. Their containment tree adds vertices and, if interpolated, edges. The old verifier at `scratch/verify_lpi188_holospheric_walls.py:539` inserts a tripod midpoint distance.
- **T4.** The strong triangle inequality precludes any midpoint between distinct field points. For \(\{0,1\}\) both endpoints minimize maximal distance at 1. In an enlarged metric tree the interpolated center has radius \(1/2\). Transferring the CAT(0) center back to the field is false.

### W13. CRT gluing and the cube objective

- **T1.** Put \(m\ge2,\ D=m^2+1,\ n=mD,\ c=(1,m,m^2)\). Minimize \(\max_i\|jc_i\|_n\) for nonzero \(j\bmod n\), using distance to \(n\mathbb Z\). See `scratch/lpi186_holospheric_recursion/phi4_lean_pr/Phi4SecondPeak.lean:43` and `scratch/lpi186_holospheric_recursion/phi4_lean_pr/Phi4SecondPeak.lean:79`.
- **T2.** At \(m=6\), cyclic sup and squared Euclidean minima are 36 and 1333. Separately centered product coordinates give 1 and 1, or 6 and 39 when both factors must be nonzero. This changes the optimization problem.
- **T3.** The ring inverse of residues \((a,b)\) is \(Da-m^2b\bmod n\). The two coefficients reduce to complementary idempotents. Recombine first to recover the cyclic objective.
- **T4.** If all three cyclic magnitudes were below \(m^2\), the second would imply \(j\equiv s\bmod D\) with \(|s|<m\). For nonzero \(s\), both \(m^2|s|\) and \(n-m^2|s|\) are at least \(m^2\), contradicting the third magnitude. Thus \(D\mid j\), contradicting the first. Equality at \(j=1\) proves this family analytically. Enumeration covers \(2\le m\le12\) at `work/verify_inverse_cancellation_exact.py:284`. No optimality over other generators follows.

### W14. Integral index and the leading term

- **T1.** A full-rank integral basis change \(M\) scales the Gram determinant by \(\det(M)^2\) at `scratch/lpi180_fable_bsd_cr/lean/GramCovolume.lean:63`. For a sublattice the absolute determinant is its index. Metric covolume is the square root of the regulator.
- **T2.** For \(G=((2,1),(1,3))\) and \(M=\mathrm{diag}(k,1)\) with positive integral \(k\), squared correlation stays \(1/6\) while the determinant is \(5k^2\). A marked integral basis distinguishes the indices. An unmarked real span cannot.
- **T3.** Scaling a local series with leading coefficient \(c_0\ne0\) leaves its logarithmic derivative and ratios \(c_1/c_0,\ 2c_2/c_0-(c_1/c_0)^2\) unchanged. See `scratch/lpi180_fable_bsd_cr/lean/ExplicitFormulaSeparation.lean:65`. One normalization value can fix the scale.
- **T4.** The indicated quotient loses scale. Normalized arithmetic functions may prohibit arbitrary scaling. No general obstruction to every prime-sum method, determination of local factors or proof of strong BSD follows.

### W15. Charge balance

- **T1.** For three noncollinear sites, positive charges and a nonsingular equilibrium, set \(s_k=q_k/r_k^3\). Compare `studies/audit-s21g-n3-maxwell-exact-bound/POINT_CHARGES_N3_REPORT.md:29` in the local point-charges ref `origin/pr26`.
- **T2.** Sites \((3,0),(0,4),(-3,-4)\) at the origin have distances \(3,4,5\). Charges \(k(27,64,125)\) balance for \(k>0\). Substitution of taxicab distances \(3,4,7\) breaks balance.
- **T3.** The force equation \(\sum s_k(x-A_k)=0\) makes \(\mu_k=s_k/\kappa\) the unique barycentric coordinates at \(x\), with \(\kappa=\sum s_k\). Conversely \(q_k=\kappa\mu_k r_k^3\) restores balance. The area proportionality requires this free scale.
- **T4.** Unit directions can be eliminated from this equation. Distances remain in the law. The result fixes ratios conditional on \(x\), with no global equilibrium count. See `work/verify_inverse_cancellation_exact.py:347`.

### W16. Parallelogram and quadratic variance

- **T1.** For \(Q\) on a rational vector space, test \(Q(x+y)+Q(x-y)=2Q(x)+2Q(y)\). Expansion proves necessity for the diagonal of a symmetric bilinear form.
- **T2.** Squared Euclidean, taxicab and sup norms on the coordinate pair have defects \(0,4,-2\). Conversely, \(B(x,y)=(Q(x+y)-Q(x)-Q(y))/2\) satisfies the midpoint equation in \(x\) by two applications of the law. Doubling and half-sums give additivity. Integer multiples and clearing denominators give rational homogeneity. Expansion forces uniqueness. Positive definiteness of \(Q\) gives positive definiteness of \(B\). A real norm supplies continuity to extend from rational multiples.
- **T3.** For finite probability weights, the second derivative at zero of \(\log\sum_i w_i e^{tx_i}\) is \(\sum_i w_ix_i^2-(\sum_iw_ix_i)^2=\frac12\sum_{ij}w_iw_j(x_i-x_j)^2\). Polarization is covariance and the kernel consists of observables constant on the support. Distributional symmetry is unnecessary.
- **T4.** The rational equivalence with a unique form, the centered expression and the variance law are at `pkg/Cancellation/Quadratic.lean:118`, `pkg/Cancellation/Quadratic.lean:138` and `pkg/Cancellation/Quadratic.lean:152`. Preserving either statistic forces the associated quadratic identity. Neither requires unit vectors. The real continuity and cumulant differentiation steps are outside the kernel proof.

### W17. Indefinite polarization

- **T1.** For \(G=J-I\) with \(J\) all ones in dimension three, the constant vector and its sum-zero complement give eigenvalues \(2,-1,-1\).
- **T2.** Values \(6,-2,0\) occur at \((1,1,1),(1,-1,0),e_1\). An invertible basis change preserves the existence of both signs.
- **T3.** With \(H=(1,1,0)\), the perpendicular plane consists of \((a,-a-2b,b)\). There \(-Q=2((a+b)^2+b^2)\). Keep the coefficient of \(H\) for reconstruction.
- **T4.** A sign reversal after restriction yields positivity. The whole form cannot be made positive by congruence. Identification with any particular intersection lattice is FALSE_BEDROCK_SUSPECT without further proof.

### W18. Odd moments

- **T1.** Compare equiprobable \(\pm1\) with values \((-1,0,2)\) at weights \((1/3,1/2,1/6)\).
- **T2.** Mean zero and variance one coincide. The third central moments are 0 and 1.
- **T3.** Reflection reverses the third moment. Averaging a law with its reflection erases it. Retaining a signed cubic statistic repairs this distinction.
- **T4.** `work/verify_inverse_cancellation_exact.py:321` supplies exact witnesses. Second-order insufficiency is certified. A specific distribution theorem for arithmetic traces needs its own argument.

## Recursive self-peel of LPI-188

Treat both `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md` and `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md` as FALSE_BEDROCK_SUSPECT at entry. The old verifier replayed all **17,132** checks here. Its stdout hash agrees with the receipt. Its conclusions still need quantifiers.

### W19. Layer 0 and the unnumbered boundary premise

- **T1.** The earlier 25–35% at `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:12` had no sampling frame. An independent theorem establishes possibility, with no denominator for frequency.
- **T2.** Put mass \(1/2\) at zero and the remainder uniformly on \(\pm\sqrt{2d}e_i\). This law has covariance \(I\) at every dimension, with half the mass at each of two radii. Isotropy alone cannot force thin shells.
- **T3.** The earlier numbering jumps to Layer 2. Reopen the premise at `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:6` as Layer 1. A ray section, completion boundary, ideal boundary and norm-ball boundary answer different questions. In ambient Euclidean distance the positive definite cone even admits the incomplete sequence \(I/n\).
- **T4.** Withdraw the percentage. Retain only the specified paired interventions and explicit inverse domains. A universal boundary–interior pair remains FALSE_BEDROCK_SUSPECT.

### W20. Layers 2 and 3, forced degree and homogeneous cones

- **T1.** `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:16` bundles polarization with projection and spectral claims. A coordinate projection is contractive on the taxicab plane. A nontrivial Jordan block lacks an eigenbasis despite frame symmetry of the ambient space.
- **T2.** The Motzkin polynomial in the old record is degree six despite the old verifier's “quartic” heading. AM–GM proves nonnegativity. The forced negative Gram entry on the half-Newton support gives the obstruction at `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:5`. Grid checks alone could not. A nonnegative univariate quartic factors into squares and positive quadratic factors and hence is a sum of squares by the two-square product identity. A positive semidefinite quadratic can also have a kernel.
- **T3.** Drop homogeneity from the premise at `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:21`. In a cone over a square, a linear automorphism permutes four extreme rays. One fixing them all must scale them equally by their unique dependence. Its projective group is finite, so scale invariance cannot supply transitivity on the interior.
- **T4.** W7, W10 and W16 retain conditional Fisher, passive and polarization statements. The implication from scaling alone to a symmetric cone with a distinguished CAT(0) metric fails.

### W21. Layers 4 through 6, averaging and proposed global gluing

- **T1.** The averaging and center claims at `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:24` assume a symmetry, objective and geometry. The trivial compact group preserves every norm. Averaging a chosen positive form constructs an invariant form without selecting every invariant object.
- **T2.** An inscribed ellipsoid can discard a cube's faces. The cube-to-ball squared radius ratio \(d\) and the two CRT objectives at `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:7` and `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:8` expose that loss. A complete metric tree can have unique circumcenters without being a linear inner-product space.
- **T3.** At `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:30` replace the single Layer 5 label by W12–W18. The tree inference at `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:10` requires an enlargement. Its signature example at `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:11` is a specific form. The signed third-moment test needs its own witnesses. For Layer 6 demand actual gluing maps, a compatible distance and proof of the comparison inequality.
- **T4.** The CRT inverse supplies a gluing map at the ring level. The proposed universal adelic polarized CAT(0) complex at `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md:36` lacks these metric data and remains FALSE_BEDROCK_SUSPECT.

## Generative inversion and Stage-1 kill gates

These targets distinguish further work from claims already settled. The proposed controls can refute a theorem target. Passing a finite control never proves a universal statement.

| Axis | Next theorem or empirical target | Stage-1 kill gate |
|---|---|---|
| Minimal axiom stripping | Generalize the matrix chart theorem to arbitrary finite dimension using an adjoint and determinant interface. | Reject the interface if a graph solution coexists with singular \(I+U\) when 2 is a unit. Keep characteristic two as a negative control, where \(U=I\) degenerates. |
| Constraint-drop inversion | Prove a chart stability lemma on \(1+x\ge\delta>0\) for \(t=y/(1+x)\). | For two circle points, kill the lemma on any violation of \(\lvert t-t'\rvert\le \lvert y-y'\rvert/\delta+\lvert x-x'\rvert/\delta^2\). With no margin the pole sequence kills a uniform bound. |
| Higher-order residuals | Prove a support-sensitive moment lemma. On a fixed three-point support, mass and the first two moments determine weights. | An unequal pair on the same three distinct sites with equal moments kills it. W18 changes support, so it tests the necessity of that restriction. |
| Bottleneck bypass | Formalize the cyclic minimum theorem of W13 for all \(m\ge2\). | Any nonzero residue with all three centered magnitudes below \(m^2\) kills it. Check the witness \(j=1\) in every instance. |
| Cross-domain transfer or obstruction | Prove a recovery theorem for regularized Gram diagonals with known positive regularizer, then derive roundoff bounds. | A pair of distinct positive radii with equal exact diagonals kills injectivity. A rounded unit diagonal kills inversion without a margin. |
| Retrieval replication | Test the tooling fork's neutrality conjecture on 40 independently selected, balanced queries at \(k=24\), crossing graph, dense score, seeds and fusion separately. | Reject its aggregate geometric bound if the absolute change exceeds \(1/24\). Score relevance independently and reject the stronger claim of unchanged relevance on any judged loss. A nonpositive differential rejects positive differential transfer for that corpus. |

**Self-peel of the synthesis.** The two independent forks constrain different inferences. Fork A supplied counts. Fork B showed why a valid inverse cannot determine which distance was intended. The crossed controls establish why deleting a representation has no guaranteed sign. The decoder criterion also cannot convert empirical frequencies into mathematical necessity. Treat any proposed universal causal split as FALSE_BEDROCK_SUSPECT until a sampling law, interventions and independent relevance labels are fixed.

## Law-3 trust boundary and §9 gate ledger

| Gate | Evidence and limit |
|---|---|
| G1 | All six tooling paths have explicit source checks in W1–W6. Code coverage here means audit coverage. |
| G2 | Both earlier documents are reopened in W19–W21 and their actual wall calculations are retested in W12–W18. |
| G3 | The five requested axes have independent targets and falsifiers above. |
| G4 | SOURCE_READ applies to external declarations. CUSTOM_DEF covers the cone model and hand-rolled retrieval. Kernel replay covers the new package only. The exact Python checks are finite. |
| G5 | Each theorem target includes a kill gate and a statement of scope. |
| G6 | The bundle contains two separately authored blinded families and this join. `tools/sop27_generative_gate.py:195` only counts reports. Family provenance comes from the run record. |
| G7 | W1–W21 each have four separate tests. `tools/sop27_generative_gate.py:207` checks global presence, so inspect each wall independently. |
| G8 | The three Gestalt questions precede the interventions. The synthesis itself is peeled again. `tools/sop27_generative_gate.py:219` counts markers. |

**VERDICT=PASS for G1–G8.** The combined gate receipt is `work/join/gate.json`. `pkg/Cancellation.lean:32` states the algebraic dichotomy. The package proves the chart domains, restricted square image, affine convexity, transport, quadratic and valuation results. The ongoing trust boundary excludes a full analytic theory of real information geometry, the imported tensor proof and deployment-wide causal inference. **KG-MATH as a literal demand for curvature erasure or unrestricted rational surjectivity fails. The corrected theorem survives.**
