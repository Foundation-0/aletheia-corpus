VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 12 | P2: 6

# Independent adversarial audit of the Hodge and motives bridge

**Theorems 4 and 3 survive.** The full-cone contradiction works on the étale cover, including the lattice step. The canonical class argument works with no full-cone assumption. The strongest finite witness also survives. I independently obtained the same 20 numbers and Glennie values −4 and 0.

The verdict applies to the intended statements with the repairs below. I count an omitted normalization or an overextended scope as P1 under the brief, even where the unrestricted reading admits a counterexample. I found no P0 in the intended claims. The three external corpus imports at MANUSCRIPT.md:21 remain conditional. The supplied seven files do not contain those sources.

## 1. Theorem 4, audited first

1. **Cover, MANUSCRIPT.md:89–93.** Numerical triviality kills the real divisor class by the divisor Hodge index theorem. [Beauville–Bogomolov decomposition, as stated by Druel and Guenancia](https://druel.perso.math.cnrs.fr/textes/scy.pdf#page=3) therefore applies. The cover is projective. Dimension three gives exactly the three listed possibilities. Pullback injects numerically by push-pull and scales all triple products by the degree. An abelian threefold has h¹¹ = 9. A K3 times an elliptic curve even has ρ ≤ 21 since the K3 has H¹ = 0. Independently, the product cube restricts as tQ, and at any nonzero point of ker t its Hessian has image in the span of t and dQ. This contradicts the minimum rank 10. On the remaining simply connected cover the canonical bundle is trivial, b₁ = 0 and h¹⁰ = 0. No assertion of linear triviality downstairs is needed.
2. **Rational descent, MANUSCRIPT.md:95.** One can take y ample and integral. Normalizing the cubic to value one there gives the rational trace pairing −D²log N_ℚ at y, a nonsingular matrix. Its inverse and dN_ℚ give the adjoint, hence the product by polarization. Over the reals this is the positive isotope transported by U_{√y}. The identities descend. Reduction over ℚ is essential and valid by [Garibaldi–Petersson–Racine, Remark 12.5](https://www.fernuni-hagen.de/mi/fakultaet/emeriti/docs/petersson/fms_2300007_fn.pdf#page=22). In a reduced Hermitian model each two-coordinate rank-one matrix supplies its off-diagonal slot after subtracting the two diagonal terms. Taking both signs of the slot also isolates it. Rank one is the nonzero singular locus of the cubic hypersurface, so the identification preserves it. Each real rank-one vector has just one nonzero eigenvalue. Reversing signs individually preserves spanning.
3. **Choice of ray, MANUSCRIPT.md:97.** [Lazić–Oguiso–Peternell, definition in §2 and Propositions 2.1–2.2](https://arxiv.org/pdf/1601.01273#page=5) give nonzero c₂ in the closed curve cone on this cover. Its pairing with the pullback of an ample class is strictly positive, since the pullback is ample. This rules out annihilation of the entire pulled-back subspace, even if ρ increases. Nefness gives only nonnegativity on individual rays. Zero on a square-zero ray is possible, for example the fibre class in an abelian surface fibration. Spanning selects at least one strictly positive f₂. Nothing requires strict positivity for f₁ or for every rank-one class.
4. **Family, MANUSCRIPT.md:99–103.** The smallest face containing both rays has rank two. Indeed their sum has zero cube and nonzero adjoint, as seen by diagonalizing the first and using positivity of the second. Normalize their sum to the face unit by the inverse square root in that face, extended by the complementary idempotent. The two rank-one summands are then complementary idempotents in the face. A frame change gives f₁ = αE₁, f₂ = βE₂ with α,β positive. The two cross-product kernels intersect in just x₃. There q = |x₃|²/(αβ), and w² = −2q f₁f₂. Rationality follows by comparing any nonzero coordinate of the rational curve classes. Clear denominators of the f's first, then multiply a nonzero rational w by an integer clearing both w and the denominator of q, which scales quadratically. The two-by-two block has determinant zero and positive trace for every m. Thus both signs are nonzero, integral, rank one and nef under full-cone equality. Pullback preserves the numerical square-zero relation by projection onto curves, equivalently by testing against pushforwards of divisors.
5. **Growth and semiampleness, MANUSCRIPT.md:105.** Write b(v) = c₂(X̃)·π∗v. The two values are b(f₁) ± m b(w) + m²q b(f₂). Both grow quadratically eventually, and their maximum is at least m²q b(f₂) for every positive m. For that sign choose a Cartier representative upstairs. It has ν = 1 since its square vanishes and it pairs positively with an ample square. Proposition 2.2(ii) says a nef Cartier divisor which is not semiample has zero cube and zero c₂-degree. Its auxiliary simple-normal-crossings divisors can be chosen general very ample. No Picard-number-two assumption occurs here. The contrapositive works for ν = 1 and ν = 2. Positivity suffices and is not necessary. No semiampleness inference at c₂-degree zero is being made. [Liu–Svaldi, §2](https://ems.press/content/serial-article-files/26684#page=5) also distinguish the two numerical dimensions and cite Oguiso for ν = 1.
6. **Primitive bound, MANUSCRIPT.md:105–107.** Stein factorization gives connected fibres over a curve. The general smooth fibre has trivial normal bundle and trivial canonical bundle by adjunction. The tangent sequence gives c₂·F = e(F), either 0 for an abelian surface or 24 for a K3. Proportionality to the chosen positive class forces 24. In the integral numerical divisor lattice write F = r g and π∗f(±m) = κg with r,κ positive integers and g primitive. Then b(f(±m)) = 24κ/r. The independent rational vectors π∗f₁, π∗f₂, π*w allow a single rational dual functional extracting the first coefficient. Clearing denominators gives one integral ℓ, independent of m. Thus κ divides the fixed nonzero ℓ(π∗f₁). No saturation of the pullback lattice, primitivity of f(m), absence of multiple fibres or bound of 24 on arbitrary multiples is needed. The resulting fixed upper bound contradicts growth. If the nef cone shrinks, membership of this family can fail. If the cover is abelian, positivity fails. Neither variant is excluded by this argument.

**P1-01 — Fibre bound and quantifiers.** STUDY_REPORT.md:7–9, MANUSCRIPT.md:105,216,230. Replace “all” by the larger-degree sign for each positive m and specify the cover. Put the bound 24 on the fibre or primitive generator, and 24|ℓ(π∗f₁)| on the selected divisors. The proposed numerical test at line 230 must specify primitive integral generators and the lattice being used. For instance twice a K3 fibre has degree 48.

**P2-01 — Pin the descent and cover references.** MANUSCRIPT.md:93–99,242,246. Cite Remark 12.5 above for reduction over number fields, name Proposition 2.2(ii) and insert the ample-pullback and face-normalization arguments. The cover is what licenses the simply connected version of the cited result.

## 2. Theorem 3 and the reconstruction

**MANUSCRIPT.md:53–87.** At the unit the inverse of Y ↦ tr(Y)1 − Y is Z ↦ tr(Z)1/2 − Z. For E = P² the transformation law for the Hessian gives L_E⁻¹ = U_P L₁⁻¹ U_P/N(P)² using trace self-adjointness. Since U_P² = U_{P²}, this gives exactly line 55. The product follows by the displayed adjoint polarization, and rational continuation applies away from N = 0. The three ranks and both full-rank inertias on N > 0 follow by splitting the three diagonal directions from the three slots. At the split and intermediate units the stated (13,14) and (17,10) follow respectively from three (4,4) slots and two reversed octonionic slots.

[Kollár, Main Theorem 1.1](https://www.numdam.org/article/ASENS_1991_4_24_3_339_0.pdf#page=2) gives the contraction types for smooth projective threefolds in arbitrary characteristic. For a negative extremal ray the pullback hyperplane has codimension one. In the divisorial case the projection formula kills EHH. In fibre type it kills HHH and ρ ≥ 2 supplies a nonzero e in H. In coordinates adapted to H the form has only its final row and column possibly nonzero. A blow-up at a point gives rank one, a blow-up along a smooth curve gives rank at most two, and a small negative contraction is absent from the list. This defeats the proposed Fano and nonminimal counterexamples regardless of the shape of the nef cone. The minimum Jordan rank of the **bilinear form** is a+2 ≥ 3. Only after proving nefness does one use the ample index and c > 0 to put K in Ω̄. The numerical powers are detected by K, K^# and N(K). [Threefold abundance, Chapters 11–14](https://www.numdam.org/item/AST_1992__211__1_0.pdf) supplies the characteristic-zero conclusion. The smooth projective assumption should travel with the shorthand in STUDY_REPORT.md:10.

**P2-02 — Signs and conventions.** MANUSCRIPT.md:71,75,178,222. Use −D²log|N| on N ≠ 0. The real log without absolute value is undefined on −Ω. State the index equivalence with N > 0, or orient the form first. At −1 the metric is positive but the cup form has reversed inertia.

## 3. Theorem 5 and the two triples

**MANUSCRIPT.md:111–136, STUDY_REPORT.md:12–15,45.** With a perfect pairing into an invertible Tate line, transposition is an involutive anti-automorphism, including for an alternating pairing. Its fixed space is closed under the symmetrized product in an associative algebra. In the associative expansion U_x y = xyx and H₈ is (xyzyxzxy + yxzxyzyx)/2, symmetric in x,y. Every characteristic-zero Albert form becomes the same algebra after scalar extension to an algebraic closure, so the witness excludes all such embeddings. The argument concerns the Jordan product on endomorphisms. It does not obstruct a cubic tensor on a representation.

**Independent witness.** My standalone Python program used recursive Cayley–Dickson doubling (a,b)(c,d) = (ac−d̄b, da+b c̄), full 3×3 Hermitian matrix multiplication over fractions, and direct symmetrization. No verifier imports, shared arithmetic functions or coordinate adjoint formula. I placed the three slots at 23,31,12. Newton polarization gives
`tr X tr Y tr Z − tr X T(Y,Z) − tr Y T(X,Z) − tr Z T(X,Y) + 2T(X∘Y,Z)`.
In lexicographic order on nondecreasing triples from (1,A,B,C), both outputs were

```
6 0 0 0 -6 0 0 -6 0 -2 0 0 0 0 0 0 0 0 0 0
```

Equivalently the restricted norm is s³−3s(α²+β²)−sγ². I obtained G₈ = diag(−6,0,6) and 0, giving T(G₈,C)/3 = −4 and 0, squared lengths 72 and 0. This is blindness of the restricted cubic data. Recovering the ambient inverse Lefschetz action requires additional data.

At E = 1 the primitive Gram matrix is T(X,Y)−tr X tr Y/3. The example gives diagonal (6,6,2), hence 36·72²/2592 = 72. For E positive the isomorphism U_{√E} multiplies the norm by N(E). The log Hessian pulls back without scale, the normalized Γ ratios cancel the same factor and the polynomial G₈ transports functorially. Equality transports too. The extension to all polarizations is valid **conditional on the unit inequality**. The dependency and prior audit history are disclosed accurately at MANUSCRIPT.md:21,134 and STUDY_REPORT.md:45. The finite checks at verify_hodge_motives_bridge.py:496–509 cannot prove that inequality.

**P2-03 — Make the witness reproducible from the text.** MANUSCRIPT.md:111–120,134,136, verify_hodge_motives_bridge.py:135–148. Specify the cyclic slot placement and oriented basis or doubling convention, and define G₉ or cite [Glennie’s identities](https://msp.org/pjm/1966/16-1/pjm-v16-n1-p05-p.pdf). Specify the invertible Tate target for the abstract category. Limit “not Hodge-theoretic” to dependence on the 20 restricted numbers.

## 4. Theorem 6

**Index calculation, MANUSCRIPT.md:140–154.** For a non-CM complex elliptic curve the real numerical divisor space is Sym_d(ℝ). The determinant lemma for rank-one updates gives the stated intersections, with d ≥ 4 for the fourfold formula. Rank-one classes square to zero, also seen by approximating real directions with rational pullbacks from E. For real unit vectors, uᵗFu = Σ(uᵗx_i)² ≥ 0 and tr F = n. The primitive form is negative definite. After division by ((d−2)!)² the nonnegative index difference is

`n(d−1)[d(a²−1) − n(a²−d)]/a².`

Thus the claimed equivalence holds for n ≥ 1 and d < a². Equality means F = (n/d)I. The off-diagonal intersection Gram matrix is a positive multiple of J−I, nonsingular for n ≥ 2. No complex lines, rationality of a or integrality of F enter. The pointed kernel is a Gram kernel for the negative primitive form after projection. Real ample classes suffice.

**P1-02 — Unit normalization.** MANUSCRIPT.md:140–148,154, STUDY_REPORT.md:11. Put “unit vectors” directly in the theorem. The preceding formula uses that convention. Under the literal inner-product condition alone take three planar directions 120° apart and scale each unit representative by √(2/5). Then |⟨x_i,x_j⟩| = 1/5 and F is scalar, but n = 3 > 48/23. Alternatively normalize each projector and angle in the definition.

**P1-03 — Scope of the SDP dual.** MANUSCRIPT.md:21,150,154–156. Specify the sign-symmetrized three-point program, the allowed averaging, and continuous orthogonally equivariant positive semidefinite kernels, or a precise closure of the polynomial cone. Stabilizer invariance alone does not justify the asserted series expansion. The diagonal indicator kernel is positive and invariant but discontinuous, and on a latitude it cannot be a positive Gegenbauer series with finite diagonal since such a series converges uniformly. Compare [Bachoc–Vallentin](https://arxiv.org/pdf/math/0608426) and the [continuous invariant kernel theorem](https://arxiv.org/pdf/1904.02538). The stated pointed polynomial example is covered. Supply a versioned reference or the feasibility certificate below.

### Independent all-degree check for the standard relaxation

Set m = R−1, D = d−1. Switch representatives to have positive inner product with a fixed pole. The other m directions project to the transverse sphere with two possible cosines 1/(a+1) and −1/(a−1). Take formal per-neighbour multiplicities
`p=(m−a)(a+1)/(2a)` and `q=(m+a)(a−1)/(2a)`.
They are nonnegative and add to m−1. They assign ordered distinct triples masses mp and mq per pole according to the invariant sign of the triple product. Distribute uniformly over switches. The repeated-index masses come from one pole and m neighbours, so the degree-zero moment block is their outer product. Permutation symmetry holds because the triple sign is symmetric. In positive harmonic degrees the pole contributes zero. Switching the two latitudes multiplies degree k by (−1)^k, leaving a rank-one sign block times

`1 + p P_k^D(1/(a+1)) + q P_k^D(−1/(a−1))`,

where P is the sphere zonal polynomial normalized to 1 at 1. For the global pair test use dimension d and weights m/2,m/2 at ±1/a. Equivalently double the code antipodally and divide the objective by two. The pair degree-two test gives the upper bound R.

I checked all degrees by exact bivariate polynomial expansion. For reproducibility, in dimension h expand P_k^h(t) as the expectation of (t+i√(1−t²)V)^k where odd moments vanish and
`E V^(2j) = (2j−1)!! / ∏_{l=0}^{j−1}(h−1+2l)`.
For k ≥ 6 the absolute value is bounded by `E(t²+(1−t²)V²)^3`. At degree six subtract the two weighted bounds from 1. At degrees one through five use the actual signed sum above. Substitute a = 5+x, d = [a+z(a²−2)]/(1+z). Clear denominators by multiplying by

`2c (a²−d)(1+z) (uv)^k ∏_{l<floor(k/2), l≥0} [(h−1+2l)(1+z)]`,

with (c,u,v) = (a,a+1,a−1) for the transverse test and (1,a,a) for the pair test. All coefficients in x,z were nonnegative. The counts of nonzero coefficients for k = 1,…,6 were (0,0,23,45,67,102) and (8,0,30,42,63,97), respectively. The upper endpoint follows by continuity. This verifies feasibility for real a ≥ 5 throughout the stated range under the standard interpretation. It cannot identify any extra constraints in the missing corpus report.

### Arithmetic bounds

**P1-04 — Gap count and arithmetic provenance.** MANUSCRIPT.md:152–156,218, STUDY_REPORT.md:11, verify_hodge_motives_bridge.py:638–663. The table gives 16 strict upper-bound improvements. It gives no attaining configurations for the remaining 11. State “at least 16” or “the displayed upper bounds improve the floor in 16 dimensions”. At d = 30, R = 1440/19 and the floor is 75. The verifier reads 74 as input. Supply the arithmetic certificate for that entry and the other imported bounds. Remove “only a congruence improves it”, which does not follow from optimality in one relaxation.

I reproduced the 16 comparisons and independently excluded the floor in **12** of them. The four entries d = 30,31,36,38 remain dependent on the omitted source in this audit. Here is a short cross-check for the 12.

Let n = ⌊R⌋, A = 7I+S with S Seidel, and take the d eigenvalues after removing n−d zeros. Put b = 2⌊7n/(2d)⌋ and
`T = Σ(λ−b)(λ−b−2) = n(n+48)−(2b+2)7n+b(b+2)d`.
Discard roots b,b+2 and call the remaining count k. For k > 0, the product of the absolute quadratic factors is at least 4^(k−1). Indeed the ith characteristic coefficient is divisible by 2^(i−1) by subtracting rows in each principal minor of the all-odd matrix A. Removing zero and even roots preserves this by synthetic division. Evaluate the residual monic polynomial at the two even endpoints. Each quadratic factor is ≥ −1. For T ≤ 0 and k ≥ 2 the sum of absolute values is at most 2(k−1), contradicting AM–GM. This excludes d = 20,22,24,26,33,39,40 where T < −1.

At d = 14, T = −1 forces a single exceptional λ = 9. At d = 29, T = 3 forces a single exceptional λ = 15 or 19. Indeed for k ≥ 3 the product is at most (2+1/k)^k < 4^(k−1), and k = 2 would require factors −1 and 4, incompatible with integral trace. The diagonal of A(A−bI)(A−(b+2)I) is 1 modulo 4 for odd n by expanding A = J+2C with diagonal C_ii = 3. Its only nonzero eigenvalue in these cases has absolute value 9,45 or 57, less than n. A rank-one symmetric matrix with every diagonal entry nonzero integral cannot have such a trace.

For d = 19,23,32 one has T = 0, hence k = 0. The same cubic matrix vanishes. For even n its diagonal modulo 8 is constant plus 4 times the row sum of C, so all row sums have the same parity. Thus A² ≡ nJ mod 4. Choose r from b,b+2 so n−r ≡ 2 mod 4. Every entry of B = A(A−rI) is 2 mod 4. In these three cases B has constant diagonal −6,6,−2 and only distinct nonzero eigenvalue −20,28,−36 respectively. Thus (B²)_ii equals 120,168,72, below the necessary B_ii²+4(n−1) = 152,200,360. This contradiction uses the cubic diagonal and parity independently of the verifier.

## 5. Theorems 7 and 8

**MANUSCRIPT.md:160–194.** Quotienting Pⁱ∩Qʲ by the sum of the two next intersections gives the stated second difference. With increasing weights take Qʲ = W_{−j}, or shift every index consistently. Then the two examples on line 164 have differences −3,−6 before a shift. For fixed opposed weight k the inverse is p = (k−δ)/2, q = (k+δ)/2. For the extension example the three pairwise matrices are constant away from the real axis. Countable rational affine orbits leave uncountably many isomorphism classes. For extensions with fixed end identifications only rational translations are needed.

**P1-05 — Quantify finite transport.** MANUSCRIPT.md:166,174. In a common splitting, min pos(P,Q) ≥ −r is equivalent to w_Q ≥ w_P−r. Require the finite inclusion for every sufficiently small displacement in a local flat trivialization to infer Griffiths transversality by differentiation. A single endpoint condition gives no derivative constraint. In Sym² the displacement of x² is x²+2zxy+z²y², while Nx² = 2xy and Nxy = y². For nonzero z the flags are opposite and the differences are −2,0,2. This proves strictness under the quantified interpretation.

**P1-06 — Zero requires a base value.** MANUSCRIPT.md:21,168,174, STUDY_REPORT.md:26, verify_hodge_motives_bridge.py:792–802. Continuity across genuine jumps into a Hausdorff flag space rules out those jumps. On a connected chain of intervals this gives constancy. To obtain T = 0, quote the zero anchor or support condition, the connected parameter domain, and the rule excluding trivial legs from the imported classification. Otherwise a nonzero constant has the stated continuity and interval properties. The closed-chain test checks telescoping degrees only. The independent conjugation argument does exclude the nonsymmetric leg.

**P1-07 — Retain the similitude hypothesis.** MANUSCRIPT.md:172,174. Require S(φx,φy) = qS(x,y) in both branches, then assume definiteness or preservation of the Hodge decomposition polarized by S. Without that common premise the identity preserves the structure for any arbitrarily named q. With it the Weil operator gives the required positive metric. Use q > 0, q ≠ 1 for the hyperbolic counterexample.

**Independent E₇ computation.** For diagonal B the 56 dimensions split into the eight square-free monomials of the diagonal algebra and 24 two-term off-diagonal strings in degrees 1,2. After rescaling degree j by i^(−j), the exponential on the diagonal block has entry ∏_{l∈T∖U}(±b_l) for U ⊆ T, zero otherwise. Each slot has the corresponding one-variable block after a basis scaling. I used exact rational ranks of concatenated columns for every flag pair and took second differences. Both (1,1,1) and (1,−1,−1) gave

`m_30 = m_03 = 1, m_21 = m_12 = 27, pos = {−3,−1×27,1×27,3}.`

The singular control (1,1,0) gave 20 zero differences. At the two nonsingular points the Schur complement is −2N(B)g_B. The diagonal directions of g_B contribute three positives and the slots contribute eight signs each according to b_j b_k. Including the top 8N(B) yields (1,27) and (17,11). The second point fails polarization by either sign of S. It is outside the positive tube. This comparison does not rule out every other alternating form.

For rank r I decomposed the active square-free variables into strings of lengths r−2j+1 with multiplicities binom(r,j)−binom(r,j−1), tensored with the inactive monomials. Add 8r two-term strings and 8(3−r) pairs of singletons. A string starting at degree s with length l+1 has p = 3−s−i, weight 3+l−2i at step i. This gave the following independent results, listing multiplicities in increasing p within each weight.

| r | ranks of N, N², N³ | nonzero weights and multiplicities |
|---|---|---|
| 1 | 12,0,0 | 2 → 1,10,1 · 3 → 16,16 · 4 → 1,10,1 |
| 2 | 20,2,0 | 1 → 1,1 · 2 → 16 · 3 → 10,10 · 4 → 16 · 5 → 1,1 |
| 3 | 29,2,1 | 0 → 1 · 2 → 27 · 4 → 27 · 6 → 1 |

Multiplication commutes with N_E and preserves its weight filtration, so replacing F₀ by F_B leaves all intersections with W unchanged. At rank one the weight-three pieces at B = 0 have F = F̄ and cannot be opposed. For B positive, horizontality follows from increasing degree by one and Im(z) ≥ 0 keeps B+Im(z)E positive. This gives the real nilpotent-orbit argument used in the proof.

**P2-04 — Conventions for filtrations and polarization.** MANUSCRIPT.md:160–164,176–182,194,217, STUDY_REPORT.md:16. Specify the index reversal on W. The second sum in 7(b) has weights 2 and 4 and is mixed. State real mixed Hodge structure for arbitrary real E and blindness to the fixed ±S in the ambient flag space. The matrix m classifies pairs, its difference multiset generally does not. Restrict “all extensions” to the nonreal family at line 170.

## 6. Cayley plane, motives and novelty

**MANUSCRIPT.md:198–206.** I divided the Weyl length polynomials using degrees (2,5,6,8,9,12) over (2,4,5,6,8) and (2,6,8,12) over (2,4,6). Each quotient includes the extra denominator 1−t for the rank difference when written in factors 1−t^d. The results are (1+t⁴+t⁸) times the geometric series through powers 8 and 7. Bruhat cells give [X]−[Y] = 𝕃⁸+𝕃¹²+𝕃¹⁶ for split forms. X−tY instead gives 1+t⁴+t⁸. At 2 the counts are 139503 and 69615, with difference 69888. Each projective point has exactly one nonzero representative over 𝔽₂. This count is independent of the snapshot’s octonion enumeration. The primitive jumps at codimensions 0,4,8 have even signs.

**P1-08 — Restrict the Rost decomposition.** MANUSCRIPT.md:42,204–206,245. [Nikolenko–Semenov–Zainoulline, Theorem 1.1](https://arxiv.org/pdf/math/0502382#page=2) requires an anisotropic variety becoming the indicated split homogeneous space over a cubic extension, and uses integral Chow motives. State these hypotheses and separate the split Tate polynomial from any 3-local assertion. The integral conclusion cannot be extrapolated to arbitrary forms by setting g₃ = 0. For instance the compact real form has no real parabolic points, hence no zero-cycle of odd degree, whereas an integral unit summand would give degree one. The vanishing of H³(F,ℤ/3) over ℝ and number fields and the triviality of the squared cyclotomic twist there are sound. Vanishing of g₃ alone does not remove 2-primary information.

**P1-09 — Narrow the why-peel.** MANUSCRIPT.md:136,214–226, STUDY_REPORT.md:20. Distinguish inverse Lefschetz on divisor classes from the symmetrized composition product of endomorphisms. A motivic operator can act on classes without making their reconstructed multiplication composition. G₈ = 0 is a special Jordan identity, not a test for associativity. Even symmetric real matrices with the Jordan product are generally nonassociative. The displayed examples separate sign from the identity in both directions and give one arithmetic obstruction. They do not establish all ordered nonimplications among three defined predicates. Replace the independence claim with these specific separations, or define a common domain and prove each remaining direction.

**P2-05 — Calibrate novelty.** MANUSCRIPT.md:11–21,87,107,156,168–174,194, STUDY_REPORT.md:3. A targeted literature search found the [Looijenga–Lunts question](https://arxiv.org/pdf/alg-geom/9604014#page=29) and [Günaydin–Kidambi’s full-cone formulation](https://arxiv.org/pdf/2209.05004#page=46), not a prior resolution. [Cascini–Tasin](https://arxiv.org/pdf/1412.1686), [Bisi–Cascini–Tasin](https://arxiv.org/pdf/2511.06484) and [Wilson’s rank-three analysis](https://arxiv.org/abs/2202.05202) address related geometry. I found no exact prior statement of 3 or 4 in the material checked. Keep provisional status, without priority language. Classify the rational Tate-extension phenomenon of 7(e) as classical Carlson extension theory and the general distinction between opposition and polarization as standard period-domain theory, consistent with [Friedman–Laza on Gross’s variation](https://arxiv.org/pdf/1109.5632). Reserve provisional novelty for the explicit corpus comparisons, the particular witness and any independently sourced sharp bound. An exhaustive priority search was outside this replay.

**P2-06 — Report dependency status together.** STUDY_REPORT.md:42–46, MANUSCRIPT.md:21. Add the equiangular theorem/table and the door 5 classification alongside the Glennie import, with durable identifiers and exact statements. The external arithmetic and normalization assumptions are invisible to a receipt-only reader.

## 7. Replay and fresh mutations

The requested command ran with CUDA disabled, bytecode disabled, LC_ALL=C and at most four workers.

```
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4
R4 PASS: 92 checks, 128 mutants killed, 3 modes, 24 usage tests
```

Exit 0. In each of the three receipt modes the result was 92/92 checks, 11679 items, 15 groups, 128/128 killed, 0 survivors, 0 misattributed, 0 invalid. See R4_RECEIPT.json:2–46 and run_r4.py:103–166. `sha256sum -c SHA256SUMS.txt` passed before and immediately after replay and at final inspection. I also compared independent hashes of all seven files including the manifest, directory inventory, permissions, sizes, mtimes and ctimes. All matched. There were zero __pycache__ directories and zero .pyc files. The audit scratch directory and its contents were removed before writing this verdict.

**Fresh result — 12/15 killed, 3 survivors, 0 invalid.** Each distinct edit ran on a separate temporary verifier copy under `python3 -I -B` with all groups enabled. Every kill was a named failed assertion of the intended property, with no exception-based kills. All survivors returned 92/92. I also ran one existing shifted-subtraction control, killed, then excluded it as a duplicate of mutate_hodge_motives_bridge.py:152. The fresh reversed-subtraction edit below replaces it. Line numbers in this table refer to verify_hodge_motives_bridge.py.

| Line | Single change | Observed outcome |
|---|---|---|
| 532 | second Hessian term uses qE[j] in place of qE[i] | survived |
| 555 | use nonzero trace for the cubic test | killed, numerical powers |
| 587 | use −m−1 on the negative branch’s linear term | killed, square and growth |
| 560 | divide content by its gcd with 2 | killed, divisibility |
| 475 | divide adjoint by norm squared | killed, second polarization |
| 485 | negate the exceptional e₇ slot | killed, exceptional Q₈ |
| 489 | replace the special final −e₁ by e₂ | killed, 20 intersections only |
| 630 | replace a² by a(a+1) | killed, relative bound and equality |
| 639 | change the d = 14 upper bound from 18 to 17 | survived |
| 766 | reverse the sign of the z² term | survived |
| 704 | replace signed differences by absolute differences | killed, degree and position checks |
| 842 | replace conjugation sign by its square | killed, both opposed flags |
| 886 | reverse the last symplectic sign | killed, inertia and metric |
| 1105 | subtract X from Y | killed, class and group order |
| 1119 | use trace-zero count for trace one | killed, finite-field count |

**P1-10 — Hessian formula survivor.** verify_hodge_motives_bridge.py:529–534. The erroneous matrix is still a sum of two rank-one matrices on l(E)=0. Add a symmetry check and compare entries to independently polarized finite differences of l·q, including a point off the hyperplane.

**P1-11 — Upper-table survivor.** verify_hodge_motives_bridge.py:638–663. Decreasing the first entry leaves the gap set unchanged. Verify every entry against an independent arithmetic certificate or at minimum a pinned external table. A second local copy alone would test transcription only.

**P1-12 — Exponential survivor.** verify_hodge_motives_bridge.py:762–772. The wrong quadratic term leaves the tested flags opposite. Check act(z,v) = v+zNv+z²N²v/2 on a basis and the additive group law at nonzero parameters. Include all three survivors in the regression suite and regenerate the receipt when revising the study.

## Bottom line

The decisive mechanisms are the contraction hyperplane in Theorem 3 and bounded divisibility on the cover in Theorem 4. The witnesses establish specific losses of information. The corrections concern normalization, the breadth of the conclusions and the limits of finite verification. The smaller-nef-cone case remains unresolved by these arguments.
