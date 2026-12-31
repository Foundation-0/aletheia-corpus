VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 0 | P2: 3
| Repair or check | Result | Independent evidence and findings |
|---|---|---|
| P1-1 · Theorem 2 | Pass | Bounded original-coordinate bracket, strict slopes after SL₂, orthogonal recovery, both boundary cases verified. |
| P1-2 · Theorem 3 | Pass | Equation (8.1) holds with free lengths and phase. Both gradients passed 78/78. The symmetry proof and both inertia counts hold. |
| P2-3 · Complex conventions | Pass with P2 A | Frame and 4,096 real-basis pairing tests agree. One printed conjugation formula is reversed. |
| P2-4 · Precision | Pass | All 529 rational Hessian entries matched independently. Both errors together are below the shift. |
| P2-5 · Mutation coverage | Pass with P2 B | All 107 assigned cases killed cleanly, covering 106 distinct mutated sources. |
| P2-6 · G₈ scale | Pass | 64G₈ = 128∇_C Q₈. Both evaluators agree on four nonzero triples. |
| P2-7 · Polynomial evidence | Pass | Five pairings and 27 cyclic components checked. All 37 variables occur in the vector identity. |
| Replay and hygiene | R4 pass with P2 C | 84/84 checks, 2,875 items, three identical modes, clean lint and no caches. Missing SHA256SUMS.txt prevented both manifest checks. |

## Findings to fix

**P2 A — Incorrect output text in verify_j3o_g9_supremum.py line 613.** The printed S.adjugate_form note says `|conj(e) m-e p|`. The polynomial at lines 608–612 computes the square of `|e m-conj(e) p|`, as required by MANUSCRIPT.md lines 91 and 115. For a = b = 1 and ε = 1+i, p = 1+i and m = 1−i. The printed expression has squared norm 16 while the adjugate form and the implemented expression both give zero. Correct the message and refresh the output receipt and hashes. The computed identity is sound.

**P2 B — Duplicate source mutation in mutate_j3o_g9_supremum.py lines 103 and 115.** Cases 79 and 90 (zero-based) both change 80/81 to 79/81 in eval_even. They test different groups, W and K. The claim of unique replacements at line 2 overstates the distinct source count. Report 107 assigned cases across 106 distinct source variants, or give one case a distinct edit and rerun.

**P2 C — Missing checksum manifest.** The supplied directory contained six files. Before and after replay, `sha256sum -c SHA256SUMS.txt` returned 1 because the file was absent, despite MANUSCRIPT.md line 318 and REPORT.md line 62. All five digests in REPORT.md matched. A separate before/after inventory matched for all six files. The observed REPORT.md SHA-256 was `7e41df995e74265f14753762e3ca21f51b9cb1926ce1895a2d2aa03b22ba212d`. Its expected digest could not be checked against a supplied manifest. Include the release manifest covering all six files.

## Verification details

M denotes MANUSCRIPT.md and V denotes verify_j3o_g9_supremum.py. This audit covers the specified repairs and their dependencies. The local maximum statement in M288 is on the normalized spheres of M17. Without normalization, radial scaling increases F.

### Gauge and equality — M93–101, 131–143, 153–199

For y > 0 the oriented slot-2 plane fixes the complex structures on slot 1 and conjugated slot 3. For an oriented orthonormal frame (u,v) of that plane, let R_u be right multiplication by u. Triality transports right multiplication by j to R_uᵀ R_v and R_v R_uᵀ respectively, where ᵀ denotes the real adjoint. These products are unchanged by SO(2) rotation of (u,v), by polarization of norm multiplicativity. Thus each μ is twice an alternating real pairing of the corresponding slot vectors, invariant under determinant-one mixing. Also tr(adj(S_i)S_k) is the mixed determinant, invariant under simultaneous SL₂ congruence. In the scalar slot-2 gauge this gives π₃ = y(t₃+μ₃) and π₁ = y(t₁−μ₁), with the signs in M95.

Equality in (6.1) at the normalized maximum requires w = 1, w₀ > 0 and zero diagonals by v₋ < v and positive definiteness of adj(S). Hence S = I before gauging. Along zero-diagonal approximants with y > 0, mixed determinants and σ stay bounded in the original coordinates. Since |μ_k| ≤ σ_k, the entire bracket in M193 stays bounded. Thus E = O(y²) and continuity forces G₉ = 0 at y = 0. No limiting gauge is required.

For y > 0 use L = √y S₂^{-1/2} first. The deficits in the X and t_k slopes are at least (3v−1)w₀² and (3v−2)yw₀² respectively. They stay positive down to the minima. Hence S₁′ and S₃′ are scalar by trace-determinant equality. Their sum with yI is LLᵀ, positive scalar of determinant one. This forces L orthogonal and gives S₂ = yI originally. Spin(8) alone now achieves the frame. The balanced lengths are positive at equality, and the remaining phase and free SU(4) action give the two orbits.

The slot-1 bound uses π₃ and the slot-3 bound uses π₁. Both adjugates transform by inverse congruence, so switching to S = I preserves each matrix inequality. At Δ = 0 the linear terms vanish, and the quotient terms are omitted. On the dense stratum d = pt > 0. I independently expanded J−d/100 on dyadic boxes and obtained nonnegative Bernstein coefficients on 10 leaves of maximum depth 6. At d = 0 or rank loss it is (6.1) itself that extends continuously.

### Criticality and inertia — M211–243, V1130–1176 and 1264–1372

I constructed Hermitian matrix units directly from quaternion multiplication and one doubling, evaluated the unscaled Jordan definition, and differentiated backwards using self-adjoint Jordan multiplication. All 729 basis products agreed with the verifier after accounting for its doubled product. For the derivative I used rational polynomials with ordinary monomials and columns (a f₁,b f₂,c f₃,(d+ie)f₄), with slot-2 radius r. Substituting

    y = r², (n₁,n₂,n₃,n₄) = (a²,b²,c²,d²+e²), R = abcd

into (8.1) matched all 20 expanded monomials exactly, without imposing a circle relation. SU(4) gives this representative for any orthogonal columns, with singular cases covered by continuity. For n₁ = n₄ and n₂ = n₃ each difference vanishes for every phase. With y = s = m = 1 and (cos θ,sin θ) = (3/5,4/5), direct evaluation gave F = 848/25 and d_N F = 0.

The swap argument in M223 is exact at the maximizers. The real permutation preserves the Jordan product, negates C and fixes N. Evenness of F in C makes the transformed pair a maximizer at C. Theorem 2 then supplies a diagonal-fixing Spin(8) element, allowing exchange of A and B. This proves evenness in the perturbation parameter. The appeal to Theorem 2 applies at maximizers. The arbitrary-angle conclusion follows independently from (8.1).

Reducing the independent gradients by the witness square relations and (√2329)² = 2329 gave F = v and d_X F = 3v⟨X,·⟩ on every traceless factor for each sign. All 78 residuals vanished per sign, with 14 nonzero raw derivatives in V's basis. Invariance therefore gives a curve of critical points along every orbit direction. Covariantly differentiating the zero differential gives a zero Hessian pairing with **every** tangent vector. Trivial stabilizers supply kernel dimensions at least 52 and 28. The negative subspaces below exhaust the complementary dimensions in 75 and 50. The inertias are (0,23,52) and (0,22,28). A transverse slice gives strict local maximality modulo the group, and exchanging A and B transfers the result between signs.

### Hessian certificate and mutation checks — M231–243, V1100 and 1295–1372

I recomputed the full unrounded matrix on V's rational point and projected directions. Each gradient component along one input direction has degree at most six. For δ_k = gradient(k) − gradient(−k), the derivative (45δ₁−9δ₂+δ₃)/60 is exact. Pairing with the test directions and subtracting the sphere correction reproduced all 23² entries. Separate rational Schur elimination of the negated, floored and shifted matrices gave 23/23 and 22/22 positive pivots.

The four root brackets have radius 2⁻¹⁹⁰. Coordinates are halves, products of at most two bounded roots, or single roots. Even allowing 3·2⁻¹⁹⁰ per coordinate and 230-bit rounding, the product norm error is below 2⁻¹⁸⁴. The projection X ↦ X−⟨X,p⟩p/2 after trace removal amplifies point error by at most 3 for these basis vectors, leaving direction error below 2⁻¹⁸⁰. The approximation to v costs less than 2⁻²⁰⁰. The Jordan expansion weights 2,12,12 for P,V,T give 540 for G₉. The third derivative bound is below 2⁴⁰. Including both direction changes and the radial term, V1323 gives an entry bound below 2⁴²·2⁻¹⁸⁰. Multiplying by 23 gives less than 2⁻¹³⁰. Flooring costs at most 23·2⁻¹²⁰ separately. Their sum is below 2⁻²⁰, so the positive shift certifies negativity at the exact witness.

V1100 compares both signed Q₈ polynomials to ∓128(rSM)²t in scaled units. The six 13-node value tests cover degree at most 12 because at most two factors vary. They test 2(2⟨g₀,g₂⟩+‖g₁‖²) independently of the jets. Homogeneity gives the correction −3v per unit squared speed. The two speed-squared-four paths have values v cos⁶(2t) and v, hence Rayleigh quotients −6v and 0. The assigned sign, jet and correction mutations failed as intended. I additionally ran all 107 cases as separate isolated Python processes. Every case exited 1 with empty stderr and the assigned first failure in its selected group.

### Frame, normalization and polynomial coverage — M50–67, 111, 185 and V314–523, 549–705

Right multiplication by e₂ sends (1,e₁,e₄,e₅) to (e₂,e₃,−e₆,−e₇). Conjugated cofactors recover D = sm exp(iθ). Both Hermitian products conjugate their first input. Checking all 8⁴ ordered real basis choices gave Σℓ(β)overline(ℓ(γ)) = 2⟨β,γ⟩ and Σℓ(β)ℓ(γ) = −2 overline(β⋆γ).

For W = A∘B and skew K = [U_B,U_A], differentiating gives ∇_C Q₈ = KU_C W − U_{KC,W}C by trace associativity. Antisymmetrizing H₈ doubles this because its bracket is 2W. Thus G8x64 = 64G₈ = 128∇_C Q₈, and Euler gives ⟨G₈,C⟩ = 6Q₈. The independent unscaled computation matched both G₈ and G₉ on the four seeds, with Q₈ values 15138664, 17937934, −1399620 and −10513384.

Group R uses disjoint variables 0–6 for B, 7–33 for A and 34–36 for C. Diagonalization followed by triality puts the first two B slots on real axes and the remaining G₂ action aligns the imaginary part of the third. Zero slots follow by continuity. Degree at most ten precludes carries in five-bit exponents. I inspected both computed vectors. Each has length 27, all components nonzero, 18,720 component terms and support across all 37 variables. Every coefficient agrees. The scaled Q₈ has 144 terms in 24 variables. The zero C pairing cancels three nonzero diagonal products of 96 terms each. The other four pairings have nonzero right sides. Individual scalar results can lose variables through cancellation. The 37-variable claim is genuine for the slice and cyclic test.

### Replay

`python3 -I -B run_r4.py --check` exited 0 with empty stderr and matched R4_RECEIPT.json. For each program, isolated normal, optimized and warnings-as-errors runs exited 0, produced byte-identical stdout across modes and emitted zero stderr bytes. The verifier reported 84 checks and 2,875 items with zero failures. The mutation harness reported zero survivors or misattributions, 11 baselines and five CLI cases. Independent AST inspection of all three programs found zero asserts, float or complex literals, and true divisions. No `__pycache__` directories or bytecode files appeared. The snapshot remained read-only throughout.
