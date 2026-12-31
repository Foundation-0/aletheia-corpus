# The supremum of ‖G₉‖² on spin-1 triples of the Albert algebra

## 1. Results

J₃(𝕆) is the 27-dimensional algebra of Hermitian 3×3 octonion matrices with X∘Y = ½(XY+YX), ⟨X,Y⟩ = tr(X∘Y), ‖X‖² = tr X², and automorphism group F₄. An element is *spin-1* if its spectrum is {1,0,−1}. G₉ is Glennie's identity of degree 9 (§2), and

> **v = (50053 + 95489√2329)/6718464 ≈ 0.6933616.**

**Theorem 1.** Let C be spin-1 and let A, B be *arbitrary* traceless elements. Put w = ¼(‖A‖²‖B‖² − ⟨A,B⟩²). Then ‖G₉(A,B,C)‖² ≤ v·w³. In particular ‖G₉(A,B,C)‖² ≤ v if ‖A‖² = ‖B‖² = 2, and

> **sup ‖G₉‖² = v over all spin-1 triples, and also over all triples with C spin-1 and A, B traceless of squared norm 2.**

The supremum is attained.

**Theorem 2.** The triples with C spin-1, tr A = tr B = 0, ‖A‖² = ‖B‖² = 2 and ‖G₉‖² = v form exactly two F₄-orbits. They are exchanged by (A,B,C) ↦ (B,A,C) and distinguished by the sign of Q₈. All three elements are then spin-1, the stabiliser is trivial, and each orbit has dimension 52.

**Theorem 3.** At a maximiser, the Hessian of ‖G₉‖² on the product of the three spheres {tr X = 0, tr X² = 2} (dimension 75) has inertia (0 positive, 23 negative, 52 zero). With C fixed (dimension 50) it is (0, 22, 28). So the maximum is a nondegenerate critical orbit, also when C may leave the spin-1 class.

**Theorem 4.** For all traceless A, B, C with squared norm 2, ‖G₉‖² ≤ 3v ≈ 2.0801. Hence v ≤ sup ≤ 3v on the full set of traceless normalised triples.

| Statement | Novelty tag | Status |
|---|---|---|
| Definition, F₄-slice, lower bound v, ⟨G₉,I⟩ = 6Q₈ | N0 (earlier study) | re-verified here |
| Normalisation statement (§2) | N1_provisional | exact |
| Theorem 1 | N2_provisional | proved |
| Theorem 2 | N2_provisional | proved |
| Theorem 3 | N1_provisional | proved, computer-assisted, exact arithmetic |
| Theorem 4 | N1_provisional | proved, not sharp |
| sup = v for *all* traceless C | not claimed | **open**; numerical evidence only |

"Provisional" means that no systematic literature search was made.

Names in brackets such as [S] or [I.slot2_two_variable_inequality] refer to checks in `verify_j3o_g9_supremum.py`.

## 2. Definition and exact normalisation

With {x,y} = xy+yx = 2x∘y, U_x y = 2x∘(x∘y) − x²∘y (= xyx in associative algebras) and U_{x,z} = U_{x+z} − U_x − U_z (so U_{x,z}y = xyz+zyx),

> **G₉(x,y,z) = H₉(x,y,z) − H₉(y,x,z), H₉(x,y,z) = {U_x z, U_{y,x}U_z(y²)} − U_x U_z U_{x,y} U_y z.**

Expanded in the product ∘ alone this is a polynomial with rational coefficients. With P(a,b) = 2a∘b, V(x,y) = 2P(x,P(x,y)) − P(P(x,x),y) and T(x,z;y) = P(x,P(z,y)) + P(z,P(x,y)) − P(P(x,z),y),

> 128·H₉(x,y,z) = 2P( V(x,z), T(y,x; V(z,P(y,y))) ) − V(x, V(z, T(x,y; V(y,z)))).

Here V = 4U and T = 2U_{·,·}, which explains the factor 128 = 2·4·2·4·2 = 4·4·2·4.

**Proposition 1 (normalisation) [N].**

- In the free associative ring H₉ = xzxxzyyzy + yzyyzxxzx, with coefficients exactly 1. So G₉ vanishes on special algebras, and the scale of H₉ is fixed.
- The evaluator called `G9x128` in the earlier study equals **exactly 128·G₉**. This agrees with a separate evaluation of the definition in rational arithmetic from X∘Y = ½(XY+YX). Hence **v is a value of ‖G₉‖² in the textbook normalisation above; the conversion factor is 1.**
- Likewise H₈ = {U_xU_y z, z, {x,y}} − U_xU_yU_z{x,y} equals xyzyxzxy + yxzxyzyx in the free ring, where {a,b,c} = abc+cba. The evaluator called `G8x64` equals exactly 64·G₈, not 128·G₈.
- With these normalisations ⟨G₈,C⟩ = 6Q₈, ⟨G₉,I⟩ = 6Q₈ and G₉(A,B,C) = A∘G₈(B,C,A) + B∘G₈(C,A,B) − C∘G₈(A,B,C), where Q₈ = ⟨C,[U_B,U_A]U_C(A∘B)⟩.

*Other conventions.* If somebody rescales the identity to λG₉, the supremum becomes λ²v. Halving only the brackets, {x,y} := x∘y and {x,y,z} := ½(xyz+zyx), is not such a rescaling. The first term of H₉ is multiplied by ¼ and the second by ½, and the result no longer vanishes on special algebras.

## 3. Reduction to four vectors in ℂ⁴

Write X = (d₁,d₂,d₃ | x₁,x₂,x₃) with x₁ = X₂₃, x₂ = X₃₁, x₃ = X₁₂, so ‖X‖² = Σdᵢ² + 2Σ|xᵢ|². By F₄ we may take C = diag(1,0,−1). Its stabiliser is Spin(8), which acts on the three slots by the three 8-dimensional representations. Let αᵢ, aᵢ be the diagonal entries and slots of A, and βᵢ, bᵢ those of B, and put εᵢ = αᵢ+iβᵢ, so ε₁+ε₂+ε₃ = 0.

**SL₂-invariance.** G₉(A+B,B,C) = G₉(A,B,C) is a polynomial identity on the slice where B has slots (s,t,u+ve₁) and A is arbitrary [T]. Every (A,B) can be moved there by Spin(8). Separating bidegrees gives G₉(A+tB,B,C) = G₉(A,B,C) for all t. With G₉(B,A,C) = −G₉(A,B,C) this shows that G₉(·,·,C) is invariant under SL₂(ℝ) acting on the pair (A,B). So is w.

**Gauge.** Suppose a₂, b₂ are linearly independent. This holds on a dense set, and both sides of Theorem 1 are continuous. By SL₂ and by transitivity of Spin(8) on orthonormal pairs, we may take a₂ = √y·1, b₂ = √y·j with y > 0 and a fixed imaginary unit j. Right multiplication by j makes 𝕆 a complex space ≅ ℂ⁴. Put

p₁ = a₁+b₁j, m₁ = a₁−b₁j, p₃ = ā₃+b̄₃j, m₃ = ā₃−b̄₃j, D = det(p₁,m₁,p₃,m₃),

and let K₀,…,K₃ be the cofactor vectors: ⟨K_i,·⟩ is the determinant with column i replaced. For v, K ∈ ℂ⁴ let ℓ(v∧K) be the vector (⟨K, v·x⟩)ₓ, where x runs over the six basis units orthogonal to 1 and j. Put

- b = m₁∧K₂ + p₁∧K₃, a = m₃∧K₀ + p₃∧K₁,
- γ₁ = m₁∧K₀ + p₁∧K₁, γ₃ = m₃∧K₂ + p₃∧K₃, and ℓ(γ) := ε̄₂ℓ(γ₁) − ε₂ℓ(γ₃).

**Proposition 2 [S].** At C = diag(1,0,−1), as identities of polynomials in 39 variables:

- diagonal of G₉: −q(1,4,1), with q = y·Im D;
- slot 1: −iy(ε̄₃K₀ + ε₃K₁ + 2√y K₃);
- slot 3 (conjugated): −iy(ε̄₁K₂ + ε₁K₃ + 2√y K₀);
- slot 2: −(y/2)Im(ℓ(b)−ℓ(a)) + (√y/4)Im ℓ(γ) in the six directions, and ½√y·Im(D)·ε₂ in the directions 1, j.

**Gram matrices.** Let S_k be the 2×2 Gram matrix of (a_k,b_k), so S₂ = yI, and let S = S₁+S₂+S₃. Regard ε_k as a vector in ℝ². Then

w = det(S + ½Σε_kε_kᵀ) ≥ w₀ + ½Σ_k ε_kᵀadj(S)ε_k, w₀ := det S. (3.1)

Put σ_k = 2√det S_k (k = 1,3), μ₁ = ½(|p₁|²−|m₁|²), μ₃ = ½(|p₃|²−|m₃|²), t_k = tr S_k. Then |p₁|² = t₁+μ₁, |m₁|² = t₁−μ₁, |p₃|² = t₃+μ₃, |m₃|² = t₃−μ₃, and

- e := |p₁|²|m₁|²−|⟨p₁,m₁⟩|² = σ₁²−μ₁², n := |p₃|²|m₃|²−|⟨p₃,m₃⟩|² = σ₃²−μ₃²;
- 𝓑 := |p₁|²|p₃|²+|m₁|²|m₃|²−2Re⟨p₁,m₁⟩⟨m₃,p₃⟩ = 4tr(adj(S₁)S₃) + 2μ₁μ₃;
- |ε̄K₀+εK₁|²-type forms: |εm₁−ε̄p₁|² = 4εᵀadj(S₁)ε, and similarly for slot 3.

All of y, σ_k, μ_k, e, n, 𝓑 are SL₂-invariants, as are y·t_k = tr(adj(S₂)S_k).

**Principal angles.** Let ρ₁,ρ₂ be the cosines of the principal angles between span(p₁,m₁) and span(p₃,m₃), τᵢ² = 1−ρᵢ², and Δ = 1−τ₁²τ₂² ∈ [0,1]. Then |D|² = en(1−Δ).

## 4. Four estimates

Expand ‖G₉‖² = E₀ + 2ΣL_k + ΣQ_k, where E₀ is the value at ε = 0, L_k is linear and Q_k quadratic in the ε that enters slot k: ε₃ for k = 1, ε₂ for k = 2, ε₁ for k = 3. No mixed terms occur, because each slot contains only one of the ε's.

Define E = y²[18en + (e+n)²/18 + (e+n)𝓑 + 8y(e|p₃|²+n|m₁|²)] and h_k = σ_k+|μ_k|, H = √n·h₁+√e·h₃.

**Lemma 1.** E₀ ≤ E − 18y²enΔ.

*Proof.* By Proposition 2, E₀ = 18q² + 8y³(|K₃|²+|K₀|²) + ½y²|Im ℓ(b)−Im ℓ(a)|². Fischer's inequality gives |K₃|² ≤ e|p₃|² and |K₀|² ≤ n|m₁|². The pairings [P.pairing_of_the_six_components] are Σℓ(β)·conj ℓ(γ) = 2·conj⟨β,γ⟩ and Σℓ(β)ℓ(γ) = −2·conj(β⋆γ), where β⋆γ is the wedge pairing. With [P.squares_of_a_and_b] they give |Im ℓ(b)|² = |b|²+2e Re D and |Im ℓ(a)|² = |a|²+2n Re D, and [P.norms_of_a_and_b] gives |b|² ≤ e𝓑, |a|² ≤ n𝓑. Use |x−y|² ≤ 2|x|²+2|y|². With R = Re D, 18(Im D)² = 18|D|²−18R², and 2(e+n)R−18R² ≤ (e+n)²/18. ∎

**Lemma 2 (slots 1 and 3).** Q₁ ≤ 8y²n·ε₃ᵀadj(S₁)ε₃ and L₁² ≤ 64y⁵enΔ|p₃|²·ε₃ᵀadj(S₁)ε₃. Symmetrically Q₃ ≤ 8y²e·ε₁ᵀadj(S₃)ε₁ and L₃² ≤ 64y⁵enΔ|m₁|²·ε₁ᵀadj(S₃)ε₁.

*Proof.* Q₁ = 2y²|V|² and L₁ = 4y^{5/2}Re⟨K₃,V⟩ with V = ε̄₃K₀+ε₃K₁. In orthonormal bases adapted to the principal angles, let P be the 2×2 matrix with columns p₁, m₁ and P′ the one with columns p₃, m₃. Then ⟨K_i,K_j⟩ = nΣ_h adj(P)_{ih}·conj(adj(P)_{jh})·τ_{h′}² and ⟨K₃,K_i⟩ = −det(P)·conj(det P′)·Σ_h ρ_hτ_{h′}²·adj(P′)_{2h}·conj(adj(P)_{ih}), with h′ the other index [P.slot1_quadratic_form, P.slot1_cross_term]. The first gives |V|² ≤ n|ε₃m₁−ε̄₃p₁|². The second and Cauchy–Schwarz give |⟨K₃,V⟩|² ≤ en·max_h(ρ_h²τ_{h′}⁴)·|p₃|²·|ε₃m₁−ε̄₃p₁|², and ρ_h²τ_{h′}⁴ ≤ Δ [I.angle_weights_at_most_Delta]. ∎

**Lemma 3 (slot 2, linear part).** |L₂| ≤ ½y^{3/2}|ε₂|√(𝓑Δ)(√e+√n)H.

*Proof.* L₂ = −¼y^{3/2}⟨Im ℓ(b)−Im ℓ(a), Im ℓ(γ)⟩, and |⟨Im ℓ(β),Im ℓ(γ)⟩| ≤ |⟨β,γ⟩|+|β⋆γ|. In adapted bases put B = Pσ_zP′*, H₁ = Pσ_zP*, H₃ = P′σ_zP′*, σ_z = diag(1,−1). Then |B|² = 𝓑, and H₁ has trace 2μ₁ and determinant −e, so ‖H₁‖ = |μ₁|+√(μ₁²+e) = h₁; likewise ‖H₃‖ = h₃ [P.norm_of_B, P.trace_and_determinant_of_H]. The eight pairings are, up to a factor of modulus √(en), e or n, of the form ΣB_ijX_ij [P.eight_cross_pairings]. Here X_ij is an entry of H₁, H₃ or of their cofactor matrices times ρ_{j′}τ_j², ρ_jτ₁τ₂, ρ_iτ_j² or ρ_{i′}τ₁τ₂. The squared entries of a Hermitian 2×2 matrix with norm h satisfy |H₁₁|²+|H₁₂|² ≤ h² and |H₂₂|²+|H₁₂|² ≤ h². So |X|² ≤ h²·max(W₁₁+W₂₂, W₁₂+W₂₁) for the squared weights W, and each of these sums is at most Δ [I.angle_weights_at_most_Delta, I.diagonal_angle_weight]. Thus the pairings with γ₁ are at most √(en)·h₁√(𝓑Δ) for b and n·h₁√(𝓑Δ) for a. Those with γ₃ are at most e·h₃√(𝓑Δ) for b and √(en)·h₃√(𝓑Δ) for a. The eight terms add up to 2√(𝓑Δ)(√e+√n)H. ∎

**Lemma 4 (slot 2, quadratic part).** With Π = σ₁²σ₃²: H² ≤ (27/4)Π and Q₂ ≤ (113/48)yΠ|ε₂|².

*Proof.* Write μ₁ = σ₁sin φ, √e = σ₁cos φ, μ₃ = σ₃sin ψ, √n = σ₃cos ψ; signs do not matter, so let 0 ≤ φ,ψ ≤ π/2. Then H = √Π(cos φ+cos ψ+sin(φ+ψ)) ≤ √Π(2cos θ+sin 2θ) with θ = ½(φ+ψ), and its square is at most 4(1−x)(1+x)³Π ≤ (27/4)Π, x = sin θ [I.constant_27_over_4].

Q₂ = ½y(Im D)²|ε₂|² + ⅛y|Im ℓ(γ)|². By [P.gamma1_main_plus_extra, P.gamma3_main_plus_extra], γ₁ is a decomposable bivector of norm 2√n|μ₁|τ₁τ₂ plus a remainder of norm at most √n·h₁√Δ, and γ₃ is the same with e, μ₃, h₃. For decomposable β, |Im ℓ(β)| = |β|; in general |Im ℓ(β)| ≤ √2|β|. So |Im ℓ(γ)| ≤ |ε₂|(2√(1−Δ)·κ+√(2Δ)·H) with κ = √n|μ₁|+√e|μ₃| = √Π sin(φ+ψ). By Cauchy–Schwarz |Im ℓ(γ)|² ≤ |ε₂|²(4κ²+2H²). Therefore Q₂ ≤ y|ε₂|²(½en+½κ²+¼H²). With c = cos(φ+ψ), en/Π = cos²φcos²ψ ≤ ¼(1+c)², so (en+κ²)/Π ≤ ¼(1+c)²+1−c² ≤ 4/3 [I.constant_four_thirds]. Finally ½·(4/3)+¼·(27/4) = 113/48. ∎

## 5. The case ε = 0

**Proposition 3.** E ≤ v·w₀³.

*Proof.* *Step 1.* Put X = tr(adj(S₁)S₃). Then w₀ = y²+¼(σ₁²+σ₃²)+X+y(t₁+t₃). For fixed y, σ_k, μ_k both E and w₀ are affine in (X,t₁,t₃), with t_k ≥ σ_k and X ≥ ½σ₁σ₃ (Minkowski's determinant inequality). On this region √w₀ ≥ y+½(σ₁+σ₃), hence y²(σ₁+σ₃)² ≤ ¼w₀². So

∂E/∂X = 4y²(e+n) ≤ w₀², ∂E/∂t₁ = 8y³n ≤ 2w₀²y, ∂E/∂t₃ = 8y³e ≤ 2w₀²y,

while the derivatives of v·w₀³ are 3v·w₀², 3v·w₀²y and 3v·w₀²y, and 3v > 2. So v·w₀³−E decreases strictly when X, t₁, t₃ are lowered to their minimal values, and we may assume t_k = σ_k, X = ½σ₁σ₃, √w₀ = y+½(σ₁+σ₃).

*Step 2.* Put a′ = σ₁+μ₁ = s(1+α), d′ = σ₃−μ₃ = s(1−α), b′ = σ₁−μ₁ = m(1+β), c′ = σ₃+μ₃ = m(1−β). Then s+m = σ₁+σ₃ and, with τ = αβ [I.core_in_symmetric_variables],

E = y²s²m²[18(1−α²)(1−β²)+(2/9)(1+τ)²+4(1−τ²)] + 16y³sm²(1−β²).

Since (1−α²)(1−β²) ≤ (1−|τ|)², the bracket is at most 200/9 − |τ|(320−128|τ|)/9 ≤ 200/9. Hence E ≤ (8/9)y²sm²(25s+18y).

*Step 3.* By homogeneity let √w₀ = 1, so s+m+2y = 2. For fixed ratio s : y the bound is a multiple of m²(2−m)⁴, which is largest at m = 2/3. With s = 4x/3, y = 2(1−x)/3 it becomes (2048/6561)·f(x), f(x) = x(1−x)²(16x+9). Let x₀ = (5+√2329)/128. Then (2048/6561)f(x₀) = v, and f(x₀)−f(x) = −(x−x₀)²(16x²+b₁x+c₁), where the convex quadratic is negative at x = 0 and x = 1 [I.square_certificate_for_the_quartic]. ∎

## 6. Proof of Theorem 1

Let v₋ = 0.6933 < v. We show

‖G₉‖² ≤ v·w₀³ + (3/2)v₋w₀²·Σ_k ε_kᵀadj(S)ε_k. (6.1)

By (3.1) the right side is at most v(w₀³+3w₀²(w−w₀)) ≤ v·w³, which proves Theorem 1.

Generically e, n > 0. If Δ = 0, all L_k vanish. Otherwise use 2L_k ≤ L_k²/δ_k+δ_k with

δ₁ = δ₃ = (3/10)·18y²enΔ, δ₂ = (2/5)·18y²enΔ + (v·w₀³−E).

By Proposition 3 these are nonnegative, and by Lemma 1 E₀+Σδ_k ≤ v·w₀³. So it suffices that L_k²/δ_k+Q_k is at most (3/2)v₋w₀²·εᵀadj(S)ε for the ε in slot k. By homogeneity let w₀ = 1.

**Slots 1 and 3.** By Lemma 2 we need [(320/27)y³|p₃|²+8y²n]·adj(S₁) ≤ (3/2)v₋·adj(S). This is SL₂-invariant, so pass to the gauge S = I. Let λ be the largest eigenvalue of S₁, r = 1−λ, z = √det S₃. Now y|p₃|² = tr(adj(S₂)S₃)+yμ₃ ≤ det(S₂+S₃)−y²−z²+2yz ≤ r−(y−z)², n ≤ 4z², and y+z ≤ √r. The left side is at most λy²[(320/27)(r−(y−z)²)+32z²]. This increases with z, so put y = Y√r, z = (1−Y)√r. It becomes

λr²·Y²(1−Y)(32+(416/27)Y) ≤ (4/27)·(32·(4/27)+(416/27)·(27/256)) < 0.944 < (3/2)v₋ [I.slot1_one_variable_bound].

Slot 3 is the same with S₁ ↔ S₃ and |m₁|² = t₁−μ₁.

**Slot 2.** Let p ≤ 1 be the smallest eigenvalue of S, so the other is 1/p, 0 < y ≤ p, and ε₂ᵀadj(S)ε₂ ≥ p|ε₂|². Put g² = det(S₁+S₃) = (p−y)(1/p−y) and t = tr(S₁+S₃) = p+1/p−2y ≥ 2g. Then σ₁+σ₃ ≤ 2g, so en ≤ Π ≤ g⁴. With A₁ = e+n, 𝓑 = 4g²−A₁−(μ₁−μ₃)² ≤ 4g²−A₁.

*(a)* A₁²/18+A₁𝓑 ≤ 4g²A₁−(17/18)A₁² ≤ (72/17)g⁴, and A₁𝓑 ≤ 4g⁴.

*(b)* W := e|p₃|²+n|m₁|² ≤ 4tg²−(56/5)g⁴/t. Indeed let g′ = ½(σ₁+σ₃) ≤ g. For t_k = σ_k, W = b′c′(a′+d′) with a′+b′+c′+d′ = 4g′, so W ≤ (64/27)g′³. In general e, n ≤ 4g′² adds at most 4g′²(t−2g′). So W ≤ 4tg′²−(152/27)g′³. This function of g′ increases up to g′ = 9t/19, where its value is (108/361)t³. If g ≤ 9t/19, then W ≤ 4tg²−(152/27)g³ ≤ 4tg²−(56/5)g⁴/t, because g ≤ t/2. If 9t/19 ≤ g ≤ t/2, then W ≤ (108/361)t³ ≤ 4tg²−(56/5)g⁴/t [I.W_free_maximum, I.W_uniform_bound].

*(c)* By Lemma 3, Lemma 4 and (√e+√n)² ≤ 2A₁, L₂² ≤ (27/8)y³ΠΔA₁𝓑|ε₂|². Put ζ = yg⁴/p. Since Δ ↦ Δ/(kΔ+k′) is nondecreasing,

L₂²/δ₂+Q₂ ≤ p|ε₂|²·[ (27/8)ζ·4y²g⁴/(7.2y²en+v−E) + (113/48)ζ ].

It remains to prove (27/2)ζy²g⁴ ≤ ((3/2)v₋−(113/48)ζ)·(v₋−E+7.2y²en). By (a) and (b), E−7.2y²en ≤ y²g⁴(54/5+72/17)+8y³(4tg²−(56/5)g⁴/t). Substitute y = pu and P = p², with P, u ∈ [0,1]. Then g² = (1−u)(1−Pu), ζ = ug⁴, y² = Pu², yt = u·d with d = 1+P−2Pu. After multiplication by d ≥ 0 the claim becomes a polynomial inequality J(P,u) ≥ 0 on the unit square. The Bernstein coefficients of J − d/100 are nonnegative on each box of an explicit dyadic subdivision [I.slot2_two_variable_inequality]. Here ζ ≤ u(1−u)² ≤ 4/27, so the first bracket on the right is positive, and therefore the second is as well.

This proves (6.1) on a dense set, and by continuity everywhere. ∎

**Attainment [W].** Take y = 2(1−x₀)/3, s = 4x₀/3, m = 2/3, and

(p₁,m₁,p₃,m₃) = (√s·f₁, √m·f₂, √m·f₃, √s·e^{iθ}f₄), cos θ = 1/9, sin θ = ±4√5/9,

with zero diagonals and a₂ = √y·1, b₂ = √y·j. Then ‖A‖² = ‖B‖² = 2, ⟨A,B⟩ = 0, tr A³ = tr B³ = 0, and direct evaluation of the definition of G₉ in exact arithmetic gives ‖G₉‖² = v. This completes Theorem 1.

## 7. Proof of Theorem 2

Let equality hold with C = diag(1,0,−1), ‖A‖² = ‖B‖² = 2. Then w = 1, so ⟨A,B⟩ = 0. Inequality (6.1) holds for all (A,B) by continuity, and v₋ < v. If w₀ > 0, then adj(S) is positive definite, and equality forces ε = 0. If w₀ = 0, (6.1) gives G₉ = 0. So ε = 0 and S = I. If y = 0, then ‖G₉‖² ≤ E = 0; so y > 0 and, since S is scalar, the gauge of §3 is reached by Spin(8) alone.

Equality in Proposition 3 forces t_k = σ_k (strict slopes), so S₁ and S₃ are scalar. In Step 2 it forces β = 0 because of the last term, then α = 0; in Step 3 it forces m = 2/3 and x = x₀. In particular e = n = sm > 0. Lemma 1 gives Δ = 0, so the four columns are orthogonal, with squared norms s, m, m, s. Its last step gives Re D = (e+n)/18 = sm/9, with |D| = sm, so Im D = ±(4√5/9)sm.

The stabiliser of (a₂,b₂) in Spin(8) is Spin(6) = SU(4), which acts on the matrix (p₁,m₁,p₃,m₃) by left multiplication. It is simply transitive on matrices with orthogonal columns of these lengths and a given determinant. So for each sign the maximisers with C = diag(1,0,−1) form one free Spin(8)-orbit, and the witness of §6 lies in it. The stabiliser of C in F₄ is Spin(8), so each sign gives one F₄-orbit with trivial stabiliser, of dimension 52. By Proposition 2, 6Q₈ = ⟨G₉,I⟩ = −6q, so Q₈ = −y·Im D, and the two signs of Im D are the two signs of Q₈. Exchanging A and B changes the sign of Q₈, hence exchanges the orbits. ∎

At the maximisers Q₈² = (80/81)(ysm)².

## 8. Proof of Theorem 3

By Theorem 2 the function is constant on a 52-dimensional orbit. With C fixed the orbit has dimension 28. So the nullity is at least 52, respectively 28. The program evaluates the Riemannian Hessian on 23 explicit tangent directions, 22 of which leave C fixed, and proves by fraction-free LDLᵀ elimination that it is negative definite there [H]. Since 52+23 = 75 and 28+22 = 50, the inertia follows.

*Rigour of the evaluation.* F = ‖G₉‖² is homogeneous of degree 6 in each argument, so the Riemannian Hessian on the spheres of squared radius 2 is the restriction of the Euclidean Hessian minus 3v·Id on each factor. The program uses a rational point at distance less than 2⁻¹⁸⁰ from the maximiser. Counting terms in the formula of §2 with ‖X∘Y‖ ≤ ‖X‖‖Y‖ gives ‖G₉‖ ≤ 540‖A‖³‖B‖³‖C‖³, also for the sum of the norms of all terms of any Taylor expansion. So the third derivatives of F near the maximiser are below 2⁴⁰, and replacing the point changes the Hessian by less than 2⁻¹³⁰. The program proves negativity of the Hessian plus 2⁻²⁰·Id. ∎

**The nonzero eigenvalues (identified numerically, not proved).** The Hessian at the exact point was computed to more than 150 digits and its spectrum was matched with an integer-relation algorithm. All eigenvalues are roots of polynomials of degree at most 3 over ℚ(√2329). The coefficients below have at most 24 digits, so an accidental match at this precision is not plausible, but this is an identification and not a proof. Theorem 3 does not use it. Eigenvalues refer to d²/dt² along unit tangent vectors for ⟨X,Y⟩ = tr(X∘Y).

C fixed (22 eigenvalues, plus 28 zeros):

| eigenvalues | multiplicity of each | elementary symmetric functions e₁; e₂; e₃ (r = √2329) |
|---|---|---|
| −5.421321 | 2 | (−4921379 − 904327·r)/8957952 |
| −4.160169 | 1 | (−50053 − 95489·r)/1119744 |
| −3.506840 | 2 | (−3062369 − 81197·r)/1990656 |
| −3.263436 | 2 | (−3378203 − 81439·r)/2239488 |
| −6.478737, −3.353679 | 1 | (14757127 − 914149·r)/2985984; (25114686646555 − 269517506785·r)/557256278016 |
| −5.191922, −1.768075 | 2 | (−38903621 − 2100673·r)/20155392; (228990964505503 + 3840898736339·r)/45137758519296 |
| −6.703828, −4.852524, −3.401852 | 1 | (−90710951 − 1243963·r)/10077696; (−69937401099317 + 3549059761679·r)/1410554953728; (−136966658538740406685 + 1932653985976817095·r)/394865111526801408 |
| −4.801881, −4.451958, −1.852632 | 2 | (1695940303 − 146467261·r)/483729408; (1304394370902497 − 3008805632339·r)/30091839012864; (−5782206699149151351529 − 377930974598526496277·r)/606512811305166962688 |

All three spheres (23 eigenvalues, plus 52 zeros):

| eigenvalues | multiplicity of each | elementary symmetric functions e₁; e₂; e₃ (r = √2329) |
|---|---|---|
| −6.825783 | 2 | (−5663707 − 199391·r)/2239488 |
| −5.586925 | 2 | (−27961745 − 1494685·r)/17915904 |
| −5.421321 | 2 | (−4921379 − 904327·r)/8957952 |
| −4.160169 | 1 | (−50053 − 95489·r)/1119744 |
| −6.805478, −3.562331 | 2 | (−186018311 − 9135643·r)/60466176; (51614099463279599 + 767172024873187·r)/3656158440062976 |
| −8.277914, −6.671052, −5.938288 | 1 | (−130949069 − 1648297·r)/10077696; (−26770516633165295 + 895622953979165·r)/114254951251968; (−16898320821658252756975 + 241487281683390999325·r)/15992037016835457024 |
| −7.991328, −5.473320, −4.434417 | 1 | (5345391589 − 379878943·r)/725594112; (45388287165853729 − 287404817455123·r)/304679870005248; (70601400829229830377871 − 12432128234401668974077·r)/2729307650873251332096 |
| −7.469261, −5.511902, −4.463235 | 2 | (2965270055 − 236297285·r)/483729408; (130759720772919893 − 206695492052591·r)/1218719480020992; (−598293683167325411214835 − 49954289168016564728855·r)/16375845905239507992576 |

Decimal values are truncated. The eigenvalue −(50053+95489√2329)/1119744 is −6v. It agrees with the exact second derivative along the path A cos θ+B sin θ, A sin θ+B cos θ: the substitution has determinant cos 2θ, so ‖G₉‖² = v·cos⁶2θ, the squared speed in the product metric is 4, and d²/dt² = −24v/4 = −6v.

## 9. Arbitrary traceless C: proof of Theorem 4

G₉ is odd in C, so we may take C = diag(c), c₁ ≥ c₂ ≥ c₃, c₂ ≥ 0, that is, c ∝ (1,b,−1−b) with 0 ≤ b ≤ 1. Let g₁, g₂, g₃ be the values of G₉(A,B,·) at diag(0,1,−1), diag(1,0,−1), diag(1,−1,0), and δ₁ = (c₁−c₂)(c₁−c₃) and cyclically. Then [C.slots_from_three_spin1_values, C.diagonal_from_one_value]

- slot 1 of G₉ is −½δ₁(c₃g₂+c₂g₃), slot 2 is ½δ₂(c₁g₃−c₃g₁), slot 3 is ½δ₃(c₂g₁+c₁g₂);
- the diagonal is proportional to ((c₂−c₃)(c₁²+2c₂c₃), and cyclically).

So slot by slot G₉ is a quadratic form in two vectors, and

‖G₉(A,B,diag c)‖² ≤ (3/2)(‖g₁‖²+‖g₂‖²)(1+b+b²)³

is equivalent to the positivity of three 2×2 matrices whose entries are polynomials in b, plus one scalar inequality. These hold on [0,1] [C.dual_certificate_for_3v, C.diagonal_bound]. By Theorem 1 ‖g_k‖² ≤ v·w³, and tr C² = 2(1+b+b²)·(scale)². ∎

The bound is not sharp. In numerical searches every start converged to v. The largest value found for a fixed spectrum decreases as the spectrum moves away from {1,0,−1}. By Theorem 3, the spin-1 maximisers are strict local maxima modulo F₄ among *all* traceless triples. We do not have a proof that sup = v there.

## 10. Where G₉ collapses, and G₈

- **Quaternionic triples.** If A, B, C lie in H₃(ℍ′) for a quaternion subalgebra, then G₈ = G₉ = 0, because H₃(ℍ′) is special.
- **Dependence on A∧B.** For spin-1 C, G₉(A,B,C) depends on (A,B) only through A∧B. It vanishes if A and B are linearly dependent.
- **Rank condition.** In the gauge of §3, if the matrix (p₁,m₁,p₃,m₃) has complex rank at most 2, then all K_i = 0, and G₉ = 0 for every choice of the diagonals.
- **The locus Q₈ = 0.** For spin-1 C the whole diagonal of G₉ is −q(1,4,1) with Q₈ = −q. So the diagonal vanishes exactly on {Q₈ = 0}; the slots need not vanish there. The trace part of G₉ is (⟨G₉,I⟩/3)·I = 2Q₈·I, and ⟨G₈,C⟩ = 6Q₈.
- **The maxima of G₈ and G₉ differ.** Every maximiser of |Q₈| (|Q₈| = 4/27, ‖G₈‖² = 32/81) is F₄-equivalent, up to sign, to one triple, where ‖G₉‖² = 160/243 < v (earlier study). At the maximisers of ‖G₉‖² one has |Q₈| = (4√5/9)·ysm ≈ 0.1431 < 4/27.

## 11. Verification

`verify_j3o_g9_supremum.py` uses the Python standard library only, with integers, rationals, integer polynomials and the field ℚ(√2329). It contains no floating-point literal, no true division and no assert statement.

| Group | Content |
|---|---|
| N | definition, normalisation, trace pairings on sample triples |
| T, S | SL₂-invariance and the slice formulas, as polynomial identities |
| P | bivector pairings and principal-angle formulas, as polynomial identities |
| I | all scalar inequalities: squares, one-variable maxima, Bernstein certificate |
| C | Theorem 4 |
| W | attainment, both signs |
| H | Hessian inertia |
| O | separate evaluator (different octonion table, component formula for ∘, textbook definition of U): agreement, bound on random rational triples, a rational point with value above 0.9999v |

The oracle in group O shares no algebra code with the main evaluator. `mutate_j3o_g9_supremum.py` applies single deliberate errors in memory and requires that the first failing check is the assigned one. `run_r4.py` runs both programs in three interpreter modes.

    python3 -I -B run_r4.py --check
    sha256sum -c SHA256SUMS.txt

## 12. Limits

- The program certifies identities and scalar inequalities. The arguments that connect them (§§3–9) are written proofs and have not been formalised.
- Standard facts used: F₄ acts transitively on elements with a given spectrum; the stabiliser of diag(1,0,−1) is Spin(8), acting on the slots by its three 8-dimensional representations; the stabiliser of an orthonormal 2-frame in 8 dimensions is Spin(6) = SU(4).
- Theorem 1 needs C to be spin-1. For general traceless C only Theorem 4 is proved.
- No systematic literature search was made; all novelty tags are provisional.

## References

1. K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004.
2. C. M. Glennie, Some identities valid in special Jordan algebras but not valid in all Jordan algebras, Pacific J. Math. 16 (1966), 47–59.
