# Cubic norms, the Hodge index theorem and relative position: exact bridges and obstructions

## 1. Results

J = J₃(𝕆) is the 27-dimensional Albert algebra with product X∘Y = ½(XY+YX), trace form T(X,Y) = tr(X∘Y), cubic norm N = det and adjoint X ↦ X^#. Ω is its open cone of positive elements. J₃(K) is the same with K = ℝ, ℂ, ℍ, 𝕆, and a = dim K. A smooth projective threefold X *has the cubic form of J₃(K)* if a linear isomorphism N¹(X)_ℝ ≅ J₃(K) carries D³ to c·N with c ≠ 0. Changing the sign of the isomorphism we may take c > 0.

| Statement | Status | Tag |
|---|---|---|
| **Theorem 1.** The Jordan product is the cup product corrected by the inverse Lefschetz map | PROVED_EXACT_BRIDGE | KNOWN_SYNTHESIS (N0), explicit formula |
| **Theorem 2.** Real Albert algebras: Hodge index at the unit ⇔ f₅ ≠ 0 | PROVED_EXACT_BRIDGE | KNOWN_SYNTHESIS (N0) |
| **Theorem 3.** A threefold with the cubic form of J₃(K) has nef canonical class, and ν(K_X) is a Jordan rank | PROVED_EXACT_BRIDGE | NEW_EXACT_BRIDGE (N1_prov) |
| **Theorem 4.** No threefold with K_X ≡ 0 has the cubic form of J₃(𝕆) and nef cone equal to the full cone Ω̄ | CERTIFIED_OBSTRUCTION | NEW_EXACT_BRIDGE (N1_prov) |
| **Theorem 5.** Self-adjoint endomorphisms of a polarised motive satisfy Glennie's identity; intersection numbers cannot see its failure; the sharp Glennie bound holds uniformly over all polarisations | bridge and obstruction | (a) N0, (b), (c) NEW_EXACT_BRIDGE (N1_prov) |
| **Theorem 6.** The Hodge index inequality on Eᵈ is the relative bound for equiangular lines, and equals the all-degree three-point semidefinite optimum of the corpus | PROVED_EXACT_BRIDGE | NEW_EXACT_BRIDGE (N1_prov); the bound itself is N0 |
| **Theorem 7.** `pos` and Hodge numbers: one matrix, and what it loses | bridge and obstruction | N0; (d), (e) N1_prov |
| **Theorem 8.** On the E₇ domain `pos` gives the correct Hodge numbers and is blind to polarisation | bridge and obstruction | tables N0; blindness N1_prov |
| **Proposition 9.** Cayley plane, Rost polynomial, and why g₃ is invisible over ℝ and ℚ | PROVED_EXACT_BRIDGE / CERTIFIED_OBSTRUCTION | KNOWN_SYNTHESIS (N0) |

N1_prov means: not found in a short, non-systematic literature search. No priority is claimed. Nothing here has been refereed.

**What is imported.** From the corpus: the Glennie bound (`math0#523`, Theorem 4), the semidefinite optimum (three-point equiangular report, Theorem 1 and its table), and the classification of `ShtukaCondition` (door 5, Theorem 4.1). The `math0#523` manuscript failed one blinded audit on other statements and has since been repaired. Its sharp constants were confirmed there, but the repaired text has not been re-audited, so Theorem 5(c) depends on it. From the literature: the results cited by name in the proofs.

**What is checked by machine.** `verify_hodge_motives_bridge.py` runs 92 checks in integers and fractions. Names in brackets, such as [glennie], are its groups. Each check is the target of at least one of 128 mutants. The checks cover the finite algebra. They do not check the cited theorems of algebraic geometry, and dense samples test an identity without proving it.

## 2. Matrix: corpus against Hodge theory and motives

| Corpus object (on disk) | Hodge or motivic object | Exact operator, or reason for failure | Verdict | Tag |
|---|---|---|---|---|
| N = det on J₃(𝕆) (`math0#521`, `#523`) | cup cube on H^{1,1}, Hodge index | X·Y·Z = T(X×Y,Z), index (1,26) on Ω | PROVED_EXACT_BRIDGE, Thm 1, 2 | N0 |
| Peirce rank 1, 2, 3 | numerical dimension of K_X; boundary types of the E₇ domain | rank of X ↦ E·X | PROVED_EXACT_BRIDGE, Thm 3, 8 | N1_prov / N0 |
| J₃(𝕆) as a Néron–Severi algebra | abelian threefolds; Calabi–Yau threefolds with full nef cone | ρ ≤ b₂ = 15; classes f₁+mw+m²qf₂ | CERTIFIED_OBSTRUCTION, Thm 4, 5 | N1_prov |
| Glennie G₈ ≠ 0 | Rosati-symmetric correspondences | composition is associative | CERTIFIED_OBSTRUCTION, Thm 5(a) | N0 |
| Bound ‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592 | Hodge–Riemann form on primitive classes | Γ = minus the form, for every polarisation | PROVED_EXACT_BRIDGE, Thm 5(c) | N1_prov |
| Q₈ of a triple | triple intersection numbers | equal numbers, Q₈ = −4 and 0 | CERTIFIED_OBSTRUCTION, Thm 5(b) | N1_prov |
| Three-point optimum R = d(a²−1)/(a²−d) | Hodge index on NS(Eᵈ) | L, F = Σxᵢxᵢᵗ | PROVED_EXACT_BRIDGE, Thm 6 | N1_prov |
| N_{1/7}(30) ≤ 74 | the same index inequality | gives 75; parity of the Seidel matrix is used | CERTIFIED_OBSTRUCTION, Thm 6(d) | N1_prov |
| NS(E×E) lattice (`math0#285`) | Hodge index, primitive lattice | the case d = 2 of Theorem 6 | PROVED_EXACT_BRIDGE | N0 |
| `pos(P,Q)`, `m_ij` (door 7) | Hodge–Deligne numbers | m_ij = dim gr_P^i gr_Q^j | PROVED_EXACT_BRIDGE, Thm 7 | N0 |
| `ShtukaCondition` legs | Griffiths transversality, continuous period maps | infinitesimal against finite; continuity forces T = 0 | CERTIFIED_OBSTRUCTION, Thm 7(c),(d) | N1_prov |
| leg types λᵢ | polarisation | `pos` is equal at polarised and unpolarised points | CERTIFIED_OBSTRUCTION, Thm 8(b) | N1_prov |
| `ShtukaOf`: Frobenius shortness | weights, purity | no map from (F, W) to the heights in the axiom is defined; factor q alone does not force weights, Thm 7(f) | OPEN_CONJECTURE_TARGET | – |
| F₄-orbit 𝕆P² = F₄/Spin(9) | Chow motive of E₆/P₁ and F₄/P₄ | [E₆/P₁]−[F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸) | PROVED_EXACT_BRIDGE, Prop 9 | N0 |
| the same over ℝ or ℚ | Rost invariant g₃ | H³(F,ℤ/3) = 0 | CERTIFIED_OBSTRUCTION, Prop 9(d) | N0 |
| Discrete Hodge decompositions of graphs and meshes (`math0/certs`, several studies) | Hodge structures | ker Δ of a real cochain complex has no (p,q) grading and no Lefschetz class | REJECTED_VOCAB_SMUGGLING | – |
| Lorentzian Gram matrices of hyperbolic simplices (`math0/certs`) | Hodge index | same signature, but only a quadratic form: no cup product of which it is a polarised part | REJECTED_VOCAB_SMUGGLING | – |
| `incentre-lattices` rigidity counts | toric Hodge–Riemann relations | self-stresses match a Lefschetz module only for simplicial polytopes or spheres; the periodic framework there is neither | REJECTED_VOCAB_SMUGGLING as it stands; see strike 5 | – |
| `bayt-al-hikma`, `continuum`: "cut", "valuation" | K₀(Var), scissors congruence, Dehn invariant | a search of the Markdown files found no dissection, Dehn invariant or motivic class. The hits are p-adic valuations and similar uses | REJECTED_VOCAB_SMUGGLING | – |

Four bare-operator queries to the corpus index (Hessian signature on a cone; second differences of ranks; cubic norm; idempotent correspondences) matched no pillar. A fifth (cutting and reassembly) matched `bayt-al-hikma` only through the word "polyhedra". Bridge candidate 4 of the brief is therefore dropped.

## 3. The Jordan product as cup product and inverse Lefschetz map

Write X·Y·Z = T(X×Y,Z) with X×Y = (X+Y)^#−X^#−Y^#, so X³ = 6N(X). Let H = ℝ ⊕ J ⊕ J* ⊕ ℝ, in degrees 0 to 3, with this product. J* is identified with J by T. For E with N(E) ≠ 0 let L_E : J → J*, Y ↦ E×Y.

**Theorem 1.** L_E is invertible, with L_E^{-1}Z = T(Z,E)E/(2N(E)) − U_E Z/N(E). Put t(X) = 3(E²X)/E³. Then

> X ∘_E Y = ½[t(X)Y + t(Y)X − L_E^{-1}(X·Y)] − (3/2)·(E·X·Y / E³)·E

is the Jordan product with unit E (the isotope of J). For E = 1 it is X∘Y.

*Proof.* At E = 1 one has t = tr, 1×Y = tr(Y)1 − Y, and L₁^{-1}Z = ½tr(Z)1 − Z. The classical identity X×Y = 2X∘Y − tr(X)Y − tr(Y)X + (tr X tr Y − T(X,Y))1 gives tr(X×Y) = tr X tr Y − T(X,Y) = 1·X·Y, so L₁^{-1}(X·Y) = −2X∘Y + tr(X)Y + tr(Y)X − ½(1·X·Y)1. Substitute. The formula uses only N and E, so it is carried along by every linear map that multiplies N by a constant. U_P is such a map, with factor N(P)², and takes 1 to P². Such E contain the open set Ω, and both sides are rational in E. ∎ [cubic: all 378 pairs of basis elements at E = 1, and a second E]

So on a polarised threefold with such a cubic form, the product is defined by cup product, integration and the operator Λ of the Lefschetz standard conjecture, here on divisor classes only. Looijenga and Lunts treat the general mechanism (commuting lowering operators give a Jordan structure on NS). They already list (E₇,E₆) with dim J = 27. The reconstruction of ∘ from (N,1) is Springer's.

**Theorem 2.** (a) If E ∈ J₃(K) has eigenvalues λ₁,λ₂,λ₃, then in a frame that diagonalises E, X = (d | x) satisfies

> E·X·X = 2Σλᵢ(dⱼd_k − |xᵢ|²).

Its rank is 2+a, 2+2a, 3+3a for E of rank 1, 2, 3. Its inertia is (1, 2+3a) on Ω and (1+2a, 2+a) if N(E) > 0 and E ∉ Ω.

(b) If N(E) ≠ 0, then g_E := −D²log N(E) = Σdᵢ²/λᵢ² + 2Σ|xᵢ|²/(λⱼλ_k). It is positive definite exactly for E ∈ Ω ∪ −Ω. Otherwise its inertia for K = 𝕆 is (11,16).

(c) The three real Albert algebras have (f₃,f₅) = (0,0), (1,0), (1,1). At their units the form 1·X·X has inertia (13,14), (17,10), (1,26). So the Hodge index condition at the unit holds exactly when f₅ ≠ 0. If f₃ ≠ 0, then f₅ ≠ 0 says that the unit lies in ±Ω, for the unit normalised by N = 1.

*Proof.* (a) is 2T(E,X^#) in coordinates. For rank 1 the form λ₁(d₂d₃−|x₁|²) has rank 2+a. For rank 2 the diagonal part is d₃(λ₁d₂+λ₂d₁), of rank 2, and two slots remain. For rank 3 the diagonal part has determinant 2λ₁λ₂λ₃ up to a power of 2, and three slots remain. The signs are read off. (b) Differentiate log N, or pull back T by U_P^{-1}. (c) The algebras are J₃(𝕆_split), J₃(𝕆;1,−1,1) and J₃(𝕆). The first form has three slots with norm of signature (4,4). The second is the isotope of J₃(𝕆) at an element with signs (+,−,−). By classification f₃ is the class of the octonion algebra, and f₅ distinguishes the last two. ∎ [index]

## 4. Threefolds with a Jordan cubic form

**Lemma 1.** Let X be a smooth projective threefold over an algebraically closed field with ρ ≥ 2. If K_X is not nef, there is e ≠ 0 in N¹(X)_ℝ such that the form (D,D′) ↦ e·D·D′ has rank ≤ 2.

*Proof.* By Mori, and by Kollár in positive characteristic, there is a contraction φ : X → Y of a K_X-negative extremal ray. It is divisorial or has dim Y ≤ 2, and H = φ*N¹(Y)_ℝ is a hyperplane in N¹(X)_ℝ. If φ is divisorial with exceptional divisor E, then dim φ(E) ≤ 1, so φ_*E = 0. The projection formula gives E·φ*A·φ*A′ = 0. Take e = [E], which is nonzero because E is negative on the contracted curves. If dim Y ≤ 2, three classes pulled back from Y have product 0. Take any e ≠ 0 in H, which exists because ρ ≥ 2. In both cases the form of e vanishes on H×H, and H has codimension 1, so its rank is at most 2. ∎

**Theorem 3.** Let X be a smooth projective threefold, over an algebraically closed field, with the cubic form of J₃(K). Then K_X is nef. The ample cone lies in Ω, K_X lies in Ω̄, and the numerical dimension ν(K_X) is the Jordan rank of K_X. In characteristic 0, ν(K_X) is the Kodaira dimension, so X is not uniruled.

*Proof.* By Theorem 2(a) every nonzero E has a form of rank at least a+2 ≥ 3, so Lemma 1 applies. An ample class has E³ > 0 and index (1,ρ−1) by the Hodge index theorem, so it lies in Ω by Theorem 2(a). Hence nef classes lie in Ω̄. For E ∈ Ω̄, E² ≡ 0 means E^# = 0, that is rank ≤ 1, and E³ = 0 means rank ≤ 2. The last sentence is abundance for threefolds (Miyaoka, Kawamata). ∎ [minimal]

*Remarks.* (1) The number 3 is sharp: (ℙ¹)³ has D³ = 6xyz, minimal rank 2, and K not nef. (2) The theorem is not empty. For an elliptic curve E one has NS(E³)_ℝ = J₃(K) with D³ = 6N, where K = End(E)⊗ℝ = ℝ, ℂ, or ℍ (supersingular, characteristic p), with ρ = 6, 9, 15. The fourth case would need ρ = 27 > b₂ = 15. (3) Low-rank points of cubic forms and exceptional divisors are studied by Cascini–Tasin and by Bisi–Cascini–Tasin. The conclusion "no class of rank ≤ 2 implies K nef" was not found in the parts of these two papers that were consulted.

**Theorem 4.** There is no smooth complex projective threefold X with K_X ≡ 0, with the cubic form of J₃(𝕆), and with nef cone equal to Ω̄.

*Proof.* Suppose X exists.

*Step 1: covering.* By Beauville–Bogomolov X has a finite étale cover π : X̃ → X that is an abelian threefold, a product of a K3 surface and an elliptic curve, or a simply connected Calabi–Yau threefold. Since π* is injective on N¹ and multiplies the cubic form by deg π, the first case is excluded by ρ(X̃) ≤ 9. In the second the cubic form of X̃ is 3t·q, with t the degree on the elliptic factor. Its restriction to π*N¹(X) would have rank ≤ 2 at a nonzero class with t = 0, against Theorem 2(a). So X̃ is a simply connected Calabi–Yau threefold.

*Step 2: rational classes of rank one.* Choose y ∈ N¹(X)_ℚ with y³ ≠ 0. The form N_ℚ(D) = D³/y³ with base point y becomes over ℂ the norm of an Albert algebra with a unit. The adjoint and trace are rational expressions in N_ℚ and y, so (N¹(X)_ℚ, N_ℚ, y) is an Albert algebra over ℚ. It is reduced (Albert–Jacobson), hence of the form H₃(C,Γ) with C an octonion algebra over ℚ. Its diagonal idempotents Eᵢ and the elements Eᵢ + x_{ij} + γn(x)Eⱼ have rank one and span it. Real elements of rank one are ± positive semidefinite. So Ω̄ contains rational classes of rank one that span N¹(X), and by hypothesis they are nef.

*Step 3: a class with c₂ > 0.* Since X̃ is a simply connected Calabi–Yau threefold, c₂(X̃) is a nonzero element of the closed cone of curves (Miyaoka, Yau), so it is positive on ample classes and nonnegative on nef ones. By Step 2 there is a rational f₂ ∈ Ω̄ of rank one with c₂(X̃)·π*f₂ > 0. Let f₁ ∈ Ω̄ be another rational class of rank one, not proportional to f₂.

*Step 4: a family.* Let W = {w ∈ N¹(X)_ℚ : f₁·w ≡ 0, f₂·w ≡ 0}, a rational subspace. The structure group moves f₁, f₂ to E₁, E₂ up to scaling, and then W⊗ℝ is the slot x₃, of dimension 8. For w ∈ W, w² ≡ −2q(w) f₁·f₂ with q positive definite, and q is rational. Scale so that f₁, f₂, w ≠ 0 are integral and q = q(w) is a positive integer. For m ∈ ℤ put

> f(m) = f₁ + m w + m²q f₂.

Then f(m)² ≡ 2m²q f₁f₂ + m²w² ≡ 0, so f(m) has rank one. In the coordinates above its diagonal is (1, m²q, 0) up to positive factors, so f(m) ∈ Ω̄ and f(m) is nef.

*Step 5: contradiction.* For m > 0, c₂·π*f(m) + c₂·π*f(−m) = 2c₂·π*f₁ + 2m²q c₂·π*f₂. So for a suitable sign, c₂·π*f(±m) ≥ m²q c₂·π*f₂ > 0. A nef divisor with positive c₂-degree on a simply connected Calabi–Yau threefold is semiample (Oguiso; Lazić–Oguiso–Peternell, Proposition 2.2). As π*f(±m) has square 0, a multiple defines a fibration onto a curve with connected fibres. The general fibre F is smooth with K_F = 0 and trivial normal bundle, so c₂(X̃)·F = e(F) is 24 or 0, hence 24. Let g be the primitive integral class on the ray of F. Then c₂·g ≤ 24. Now π*f(±m) = κg with a positive integer κ. Choose an integral linear form ℓ on N¹(X̃) with ℓ(π*f₁) ≠ 0 and ℓ(π*f₂) = ℓ(π*w) = 0. Then κ divides ℓ(π*f(±m)) = ℓ(π*f₁), so κ is bounded, and m²q c₂·π*f₂ ≤ 24|ℓ(π*f₁)| for all m > 0. This is absurd. ∎ [fibres: Step 4, the identity for ℓ and the growth]

**What this settles, and what it does not.** Looijenga and Lunts ask whether the exceptional Jordan algebra is realised by a Calabi–Yau threefold. Günaydin and Kidambi discuss the version in which the ample cone is the positive cone. Theorem 4 excludes that version. The proof uses only that f(m) or f(−m), whichever has the larger c₂-degree, is nef for infinitely many m > 0. So a Calabi–Yau threefold with this cubic form must have a nef cone strictly smaller than Ω̄, and that nef cone cannot contain such an infinite family. Whether one exists remains **open**. For K = ℝ, ℂ the threefolds E³ satisfy all hypotheses and have c₂ = 0. This shows which step must fail for them.

## 5. Glennie's identity, motives and polarisations

U_XY = 2X∘(X∘Y) − X²∘Y, {X,Y,Z} = 2((X∘Y)∘Z+(Z∘Y)∘X−(X∘Z)∘Y), H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y), G₈(A,B,C) = H₈(A,B,C) − H₈(B,A,C), and 3Q₈ = T(G₈,C). In an associative ring G₈ = 0.

**Theorem 5.** (a) *Motives give special algebras.* Let M be an object of a ℚ-linear rigid symmetric monoidal category, for instance pure motives for any adequate equivalence, with a nondegenerate form ψ : M⊗M → 𝟙(−k) that is symmetric or alternating. Then the ψ-self-adjoint elements of End(M) form a special Jordan algebra under ½(fg+gf), and G₈ = G₉ = 0 on them. So no Albert algebra embeds in them, over any extension field.

(b) *Intersection numbers are blind to G₈.* In coordinates (d | x₁,x₂,x₃) let C = diag(1,0,−1) and

| | A | B | Q₈ | ‖G₈‖² |
|---|---|---|---|---|
| exceptional triple | (0 \| 1,1,e₁) | (0 \| e₂,e₄,e₇) | −4 | 72 |
| triple in J₃(ℍ) | (0 \| 1,1,e₃) | (0 \| e₁,e₂,−e₁) | 0 | 0 |

All 20 numbers V_iV_jV_k with V = (1,A,B,C) agree. Hence no function of these numbers equals Q₈, |Q₈| or ‖G₈‖, or decides whether G₈ = 0. In particular no Hodge–Riemann, Lorentzian or mixed-volume inequality on the span of the four classes separates the two triples.

(c) *The sharp bound holds for every polarisation.* For E ∈ Ω and classes X₁,…,X_r let

> Γ^E_ij = (2/3)t(Xᵢ)t(Xⱼ) − 6(E·Xᵢ·Xⱼ)/E³, t(X) = 3(E²X)/E³.

This is minus the normalised Hodge–Riemann form on the E-primitive parts Xᵢ − ⅓t(Xᵢ)E. Let G₈^E be computed with the product ∘_E of Theorem 1, and let g_E be as in Theorem 2. Then for all A,B,C ∈ J

> g_E(G₈^E, G₈^E) ≤ det Γ^E(A,B) · (det Γ^E(A,B,C))² / 2592,

and for every E ∈ Ω there are triples with equality and nonzero value.

*Proof.* (a) Rigidity gives an adjoint f† with ψ(f⊗1) = ψ(1⊗f†), an anti-involution of the associative algebra End(M) because ψ is symmetric or alternating. Its fixed points are closed under ½(fg+gf), and G₈, G₉ vanish identically in associative rings. J₃(𝕆) has G₈ ≠ 0, and this persists in every form of it, since a polynomial identity over an infinite field survives field extension. (b) is a finite computation. On the span the norm depends on the diagonal, on the |xᵢ|² and on Re(x₁x₂x₃). In both cases |xᵢ|² = α²+β² for the slots of αA+βB, and Re(x₁x₂x₃) = 0 identically. (c) At E = 1, Γ is the Gram matrix of the traceless parts, and the inequality is Theorem 4 of `math0#523`, with equality for the exceptional triple: 36·72²/2592 = 72. For E = P² with P ∈ Ω, U_P is an isomorphism from (J,∘) to (J,∘_E), and it multiplies N by N(P)². So it carries G₈, g and Γ to G₈^E, g_E and Γ^E. ∎ [glennie]

*Meaning.* Part (a) is elementary, and it is the exact reason why the ladder of Remark (2) in §4 stops at ℍ. It does not exclude J₃(𝕆) as a *representation*: a motive with a cubic form Sym³M → 𝟙 and group E₆ has no such restriction. By (c) the right side of the Glennie bound is Hodge-theoretic data, and by (b) the left side is not. To compute the left side one needs the operator Λ of Theorem 1. Allowing cup products and Λ gives G₈. Cup products restricted to four classes do not.

## 6. The Hodge index theorem and equiangular lines

Let E be an elliptic curve without complex multiplication. Then NS(Eᵈ)_ℝ = Sym_d(ℝ), Dᵈ = d!·det D, L = 1 is a polarisation, and the nef cone is the cone of positive semidefinite matrices. For x ∈ ℝᵈ let f_x = xxᵗ, a nef class with f_x² = 0. For unit vectors

> Lᵈ = d!, f_x L^{d−1} = (d−1)!, f_x f_y L^{d−2} = (d−2)!(1−⟨x,y⟩²), f_xf_yf_zf_w L^{d−4} = (d−4)!·det Gram(x,y,z,w).

**Theorem 6.** Let x₁,…,x_n span distinct lines in ℝᵈ (d ≥ 2) with |⟨xᵢ,xⱼ⟩| = 1/a for i ≠ j, a > 1, and F = Σf_{xᵢ}.

(a) For d < a², the Hodge index inequality (F·L^{d−1})² ≥ (F²·L^{d−2})(Lᵈ) is equivalent to n ≤ R := d(a²−1)/(a²−d). Equality holds iff F is numerically proportional to L.

(b) The classes f_{xᵢ} are linearly independent, so n ≤ ρ(Eᵈ) = d(d+1)/2.

(c) For real a ≥ 5 and integers a ≤ d ≤ a²−2, the spherical three-point semidefinite program with all harmonic degrees has the same optimum R, counted in lines. So no inequality obtained by averaging a positive kernel K_z(x,y) invariant under the stabiliser of z improves the Hodge index bound. This includes the degree-one Hodge–Riemann relation for any polarisation L_z = 1+s·zzᵗ, s ≥ 0.

(d) At a = 7 the integer ⌊R⌋ exceeds the true maximum for 16 of the 27 dimensions 14 ≤ d ≤ 40. For d = 30 it is 75, while N_{1/7}(30) ≤ 74.

*Proof.* (a) Dividing by ((d−2)!)² the inequality reads n²(d−1)² ≥ n(n−1)(1−a^{−2})·d(d−1), which is n(a²−d) ≤ d(a²−1). Equality in the index theorem means that the L-primitive part of F is zero. (b) The matrix (f_{xᵢ}f_{xⱼ}L^{d−2}) is a positive multiple of J−I, which is nonsingular for n ≥ 2; for n = 1 there is nothing to prove. (c) The optimum is Theorem 1 of the corpus report. At its optimal primal point all matrices H_k are positive semidefinite, and every K_z is a sum of pairings of positive matrices with the H_k kernels (Bachoc–Vallentin). So every averaged inequality holds at that point, whose size is R. The kernel K_z(x,y) = (f_xL_z^{d−1})(f_yL_z^{d−1}) − (f_xf_yL_z^{d−2})(L_zᵈ) is positive by the index theorem and is invariant. (d) The upper bounds are those of the corpus report. Their proofs use the congruence S ≡ J−I mod 2 and the diagonal of a cubic in the Seidel matrix S. ∎ [lines; the 28 lines at a = 3 in ℝ⁷ attain both (a) and (b)]

The bounds in (a) and (b) are classical (Lemmens–Seidel, Gerzon). New here, as far as we know, is the identification with the index theorem on Eᵈ together with (c): *the whole three-point hierarchy adds nothing to the Hodge index theorem in this range, and what does add something is arithmetic.* The first Hodge–Riemann relation not covered by (c) is the one in degree 2. By the last displayed formula it is a four-point condition.

## 7. Relative position and Hodge numbers

For decreasing filtrations P, Q of a finite-dimensional space let d_ij = dim(Pⁱ∩Qʲ), m_ij = d_ij − d_{i+1,j} − d_{i,j+1} + d_{i+1,j+1}, and let `pos`(P,Q) be the multiset of the numbers j−i with multiplicity m_ij.

**Theorem 7.** (a) m_ij = dim gr_Pⁱ gr_Qʲ ≥ 0. There is a basis splitting both filtrations, and `pos` is the multiset of differences of weights. The pair (P,Q) is determined up to GL(V) by the matrix m.

(b) If (W,F) is a mixed Hodge structure, h^{p,q} is the same second difference of dim(Fᵖ∩W_k), at k = p+q. Two filtrations F, F̄ are k-opposed iff m_pq = 0 for p+q ≠ k. Then h^{p,q} = m_pq, and `pos`(F,F̄) together with k determines the Hodge numbers. But `pos`(F,W) does not: the pure structures with Hodge types {(0,3),(3,0)} and the sum of types {(1,1),(2,2)} have the same `pos`(F,W).

(c) min `pos`(P,Q) ≥ −r iff P^{j+r} ⊂ Qʲ for all j. So gFᵖ ⊂ F^{p−1} for all p iff min `pos`(gF,F) ≥ −1. This finite condition is strictly stronger than Griffiths transversality ∇Fᵖ ⊂ F^{p−1}: for Sym² of the standard variation, with NFᵖ ⊂ F^{p−1}, one has `pos`(F,e^{zN}F) = {−2,0,2} for all z ≠ 0.

(d) Let T satisfy `ShtukaCondition` over ℂ. If T is continuous into the disjoint union of flag varieties, then T = 0 and there are no legs. So a nonconstant period map is never such a T. Also `pos`(F,F̄) is symmetric under negation for every real structure. So the leg type (1,0,…,0), n ≥ 2, is not of this form.

(e) For V = ℚ², W₋₂ = ⟨e₁⟩, W₀ = V, F⁰ = ⟨e₂+te₁⟩, all three pairwise positions of (W,F,F̄) are constant for t ∈ ℂ∖ℝ. The isomorphism classes of these extensions of ℚ(0) by ℚ(1) over ℚ are uncountable.

(f) If φ ∈ GL(V_ℝ) satisfies S(φx,φy) = qS(x,y) with S symmetric and definite, or if φ preserves a Hodge structure polarised by S, then every eigenvalue has |x|² = q. For indefinite S this fails: φ = diag(1,q) on the hyperbolic plane.

*Proof.* (a) Zassenhaus' lemma, and the Bruhat decomposition for two flags. (b) The first claims restate definitions (Deligne). In the example the values p+k are 3 and 6 in both cases. (c) In a common basis both sides say w_Q(e) ≥ w_P(e)−r for every basis vector. For Sym², a nonzero translate of a full flag on the conic is opposite to it. (d) By the corpus theorem T is constant on the half-open intervals between legs, with different consecutive values. Continuity forces equality across a leg. Conjugation exchanges F and F̄, and `pos`(Q,P) = −`pos`(P,Q). (e) dim(F⁰∩F̄⁰) = 0 for t ∉ ℝ, and the other two positions do not involve t. An isomorphism over ℚ preserving W changes t to αt+β with α ∈ ℚ*, β ∈ ℚ. (f) For S definite, φ/√q is orthogonal. If φ preserves the Hodge structure, it commutes with the Weil operator and so scales the positive Hodge metric by q (Serre's argument). ∎ [pos]

**Theorem 8.** Let H = ℝ⊕J⊕J*⊕ℝ as in §3, S(x,y) = Σ(−1)^k x_k y_{3−k}, F₀ᵖ = classes of degree ≤ 3−p, and F_B = e^{iB}F₀ for B ∈ J. Let N_E be multiplication by E and W(N_E) its weight filtration, centred at 3.

(a) If N(B) ≠ 0, F_B defines a Hodge structure of weight 3 with Hodge numbers (1,27,27,1). For u = e^{iB}v the form −iS(u,ū) is 8N(B) on H^{3,0} and −2N(B)·g_B on H^{2,1}, where v is the coordinate vector of the class. So ±S polarises F_B iff B ∈ Ω ∪ −Ω.

(b) `pos`(F_B, F̄_B) = {±3, (±1)²⁷} for *every* B with N(B) ≠ 0. At B = 1 the form in (a) on F² has inertia (1,27). At B = diag(1,−1,−1) it is (17,11). So relative position cannot detect the Hodge–Riemann relations.

(c) For E ∈ Ω̄ of rank r ≥ 1 and B ∈ Ω, (W(N_E), F_B) is a mixed Hodge structure with

| r | ranks of N, N², N³ | nonzero h^{p,q} |
|---|---|---|
| 1 | 12, 0, 0 | weight 4: 1,10,1; weight 3: 16,16; weight 2: 1,10,1 |
| 2 | 20, 2, 0 | weight 5: 1,1; weight 4: 16; weight 3: 10,10; weight 2: 16; weight 1: 1,1 |
| 3 | 29, 2, 1 | h^{3,3} = 1, h^{2,2} = 27, h^{1,1} = 27, h^{0,0} = 1 |

(d) `pos`(F_B, W(N_E)), and even the matrix m, does not depend on B. For r = 1 it is the same at B = 0, where (W,F) is not a mixed Hodge structure.

*Proof.* (a) S(N_Bu,v) = −S(u,N_Bv), so S(e^{iB}v, conj(e^{iB}v′)) = S(e^{2iB}v,v̄′). Expanding on v ∈ ℂ⊕J_ℂ gives −iS = 8N(B) on the class 1, cross terms ±4iN(B;Y), and 2(B·X·Y) on J. The Schur complement is 2[D²N(B)(X,Y) − DN(B)X·DN(B)Y/N(B)] = −2N(B)g_B(X,Y). It is nondegenerate by Theorem 2(b), so F²∩F̄² = 0. Also F³∩F̄¹ = 0 since N(B) ≠ 0, which gives opposition. Definiteness is Theorem 2(b). (b) follows from (a) and Theorem 7(b). (c) B+yE ∈ Ω for y ≥ 0, so e^{zN_E}F_B is a nilpotent orbit, and Schmid's theorem applies. The numbers were computed exactly for one E of each rank. The group preserving N up to scalars acts transitively on elements of Ω̄ of each rank, and by (d) B is irrelevant. (d) e^{iB} commutes with N_E, so it preserves W(N_E). Thus dim(F_Bᵖ∩W_k) = dim(F₀ᵖ∩W_k). ∎ [opposed, metric, cuspalg, cusp1, cusp2, cusp3]

This is the canonical variation of Calabi–Yau type on E₇₍₋₂₅₎/(E₆×U(1)) (Gross). Its boundary types are known. The point of (b) and (d) is negative: `pos` sees Hodge numbers, and it sees neither the sign in g_B nor the difference between F₀ and F_B.

## 8. The Cayley plane

**Proposition 9.** (a) E₆/P₁ ⊂ ℙ(J_ℂ) is {X^# = 0}. Its Poincaré polynomial, with t in codimension 1, is (1+t⁴+t⁸)(1+t+…+t⁸), its degree is 78, and its primitive classes lie in degrees 0, 4, 8, one in each. All these degrees are even, so every form a·h^{16−2k}·b on H^{2k}, 0 ≤ k ≤ 8, is positive definite.

(b) The section tr X = 0 is F₄/P₄, with polynomial (1+t⁴+t⁸)(1+…+t⁷). The complement is the complexification F₄/Spin(9) of 𝕆P², and P(E₆/P₁) − t·P(F₄/P₄) = 1+t⁴+t⁸.

(c) In K₀(Var), [E₆/P₁]−[F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸) for the split forms. Over 𝔽₂ a direct count of rank-one elements of the split algebra gives 69888 = 2⁸·273 of trace 1 and 139503 in all.

(d) 1+t⁴+t⁸ is the split form of the generalised Rost motive R₃ in M(F₄/P₄) = ⊕_{i=0}^{7} R₃(i) (Nikolenko–Semenov–Zainoulline). R₃ is indecomposable only if g₃ ≠ 0. Over ℝ and over number fields H³(F,ℤ/3) = 0, so g₃ = 0 (the twist by μ₃^{⊗2} changes nothing). Hence no statement of the corpus over ℝ or ℚ can detect it. Conversely G₈ ≢ 0 on every Albert algebra, so Glennie's identity does not detect (f₃,f₅,g₃).

*Proof.* (a), (b): Schubert classes are indexed by the 27 weights of the minuscule representation, and multiplication by h is given by the covering relations with coefficient 1. The Lefschetz theorem and duality give the section. (c) Both varieties are cellular, so their classes are P(𝕃). The count also matches |F₄(q)|/|Spin₉(q)| = q⁸(q⁸+q⁴+1). (d) For number fields use H³(F,ℤ/3) = ⊕_{real v}H³(F_v,ℤ/3) = 0. For the last claim see the proof of Theorem 5(a). ∎ [cayley, count]

## 9. Recursive "why" peel

**Future-back.** Suppose the open question of §4 is settled and the corpus invariants have a Hodge-theoretic home. Which assumption had to go? This one: *that a positivity certificate also carries the algebra that produced it.* Each layer below asks why the previous one fails. The sieve is T1 (is it an artefact of tools or examples?), T2 (of basis, metric or normalisation?), T3 (does it vanish under a dual, a quotient or an inversion?), T4 (is there a theorem or an exact witness?).

| Layer | Why? | T1 | T2 | T3 | T4 |
|---|---|---|---|---|---|
| 1 | Why does the Hodge index theorem not see G₈? It reads only triple numbers of the given classes | No: two exact triples, not a failed search | No: invariant under all changes of basis of the span | Adding Λ (Hodge star) removes it, so the wall is the missing operator | Thm 5(b), 1 |
| 2 | Why not take Λ from a motive? Then the product is composition of correspondences, which is associative | No: any rigid category | No: any polarisation ψ | Passing to the opposite algebra changes nothing | Thm 5(a) |
| 3 | Why not realise only the cubic form, without endomorphisms? The canonical class must be nef, and a full nef cone produces fibrations of unbounded c₂-degree | No: the obstruction is proved, not a database gap | No: divisibility is an invariant of the lattice | Mirror duality moves the question to the E₇ variation, still open. **FALSE_BEDROCK_SUSPECT** for smaller nef cones | Thm 3, 4 for K_X ≡ 0 and the full cone |
| 4 | Why does the period side not decide it by linear algebra? Relative position takes the same value at polarised and unpolarised points, and on all extensions | No: exact ranks | No: `pos` is the complete GL-invariant of a pair, up to the matrix m | Replacing (F,F̄) by (F,W) loses more | Thm 7(e), 8(b),(d) |
| 5 | Why is the sign not enough in the corpus? Where the full three-point hierarchy equals the index bound, only a congruence improves it | No: exact optimum in every degree | No: normalisation-free | The dual certificate has one term, so there is no slack to use | Thm 6(c),(d) |

**Bedrock.** Three kinds of certificate occur, and none implies another:

- *sign*: the index (1,ρ−1), equivalently g_E > 0;
- *associativity*: G₈ = 0, as in every special algebra;
- *integrality*: divisibility and congruences.

Witnesses: the exceptional triple in §5 has the sign and not associativity. The special algebra J₃(ℝ) at E = diag(1,−1,−1) satisfies G₈ = 0 and has index (3,3), so it fails the sign. The index bound 75 in dimension 30 passes the sign and fails integrality. This is the shared wall. Positivity in degree one is a statement about one real component of {N ≠ 0}, and a relative position is a statement about dimensions. The algebra and the lattice are additional data in both fields. The peel stops here because each line is a theorem or an exact example. The only layer not at bedrock is the T3 entry of layer 3.

## 10. Next strikes, ranked

1. **`math0`: Calabi–Yau threefolds with the Albert cubic form and a smaller nef cone.** *Operator:* (N, c₂) on a lattice in J₃(𝕆), with c₂·f ∈ {0} ∪ {24/k} on nef classes with f^# = 0. *Target:* show that every rational cone allowed by Riemann–Roch (D³/6 + c₂·D/12 ∈ ℤ), by the contraction types of Wilson and by Theorem 4 is empty, or list the survivors. *Kill gate:* one integral pair (c₂, rational polyhedral cone in Ω̄) that passes all these tests. Then numerical methods cannot finish. *Scope:* N2 if closed, N1 for a list.
2. **`math0`: the second Hodge–Riemann relation as a four-point bound.** *Operator:* the form (f_if_j, f_kf_l) ↦ det Gram(xᵢ,xⱼ,x_k,x_l), definite on L-primitive classes in degree 2 of Eᵈ. *Target:* a = 7, d = 30, n = 75. *Kill gate:* an exact feasible averaged four-point distribution at n = 75. *Scope:* N1; N2 only if it beats known four-point programs.
3. **`math0#523`: how much Λ is needed to see Q₈.** *Operator:* the triple numbers of 1,A,B,C and of A⋆B, B⋆C, C⋆A with X⋆Y = L₁^{-1}(X·Y). *Target:* decide whether they determine Q₈². *Kill gate:* two exact triples with equal numbers and different Q₈². *Scope:* N1.
4. **`continuum`: formal proof that relative position is blind to signature.** *Operator:* `pos` on the 14-dimensional space ℝ⊕J⊕J*⊕ℝ with J = J₃(ℝ), at B = 1 and B = diag(1,−1,−1), where g_B has inertia (6,0) and (4,2). (The 8-dimensional case N = xyz does not work: there g_B is definite for all signs.) *Target:* a Lean statement over ℚ(i) with the definition of `pos` used in door 7. *Kill gate:* the definitions there do not specialise to ℚ(i) without new axioms. *Scope:* N0 mathematics, new formalisation.
5. **`incentre-lattices`: self-stress and Lefschetz modules.** *Operator:* for a simplicial polytope, affine 2-stresses ≅ primitive classes of degree 2 (Lee, McMullen). *Target:* decide whether the self-stress space of a finite quotient of the bridged cross-polytope framework is the degree-2 primitive part of a Lefschetz module. *Kill gate:* its dimension differs from h₂−h₁ of every simplicial sphere with the same vertex and edge numbers. *Scope:* N0 or N1. A negative answer is the likely result.

`bayt-al-hikma` gets no strike: no artefact there carries a scissors-congruence operator. A Dehn-invariant checker would need a primary text with an actual polyhedral dissection first.

## 11. References

- Looijenga, Lunts, *A Lie algebra attached to a projective variety*, alg-geom/9604014 (Jordan–Lefschetz modules; the case (E₇,E₆); the Calabi–Yau question).
- Günaydin, Kidambi, *Octonionic magical supergravity, Niemeier lattices, and exceptional and Hilbert modular forms*, arXiv:2209.05004, §13.
- Lazić, Oguiso, Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, arXiv:1601.01273, Propositions 2.1, 2.2. Oguiso, *On algebraic fiber space structures on a Calabi–Yau 3-fold*, Int. J. Math. 4 (1993); cited through the former and not read directly.
- Mori, *Threefolds whose canonical bundles are not numerically effective*, 1982. Kollár, *Extremal rays on smooth threefolds*, 1991; statement taken from later papers that cite it.
- Cascini, Tasin, *On the Chern numbers of a smooth threefold*, arXiv:1412.1686. Bisi, Cascini, Tasin, *Forms and complex manifolds*, arXiv:2511.06484. Both read in part.
- Nikolenko, Semenov, Zainoulline, *Motivic decomposition of anisotropic varieties of type F₄ into generalized Rost motives*, math/0502382.
- Standard sources, cited from memory: Albert–Jacobson (reduced exceptional algebras); Springer (cubic forms and Jordan algebras); Serre, Rost (f₃, f₅, g₃); Mumford (NS of abelian varieties); Kleiman (standard conjectures); Deligne (Théorie de Hodge II); Schmid (nilpotent orbits); Gross (tube domains); Friedman–Laza, arXiv:1109.5632; Lemmens–Seidel; Bachoc–Vallentin, math/0608426; Beauville; Miyaoka; Kawamata; Lee; McMullen; Adiprasito–Huh–Katz and Brändén–Huh for the Lorentzian point of view.
