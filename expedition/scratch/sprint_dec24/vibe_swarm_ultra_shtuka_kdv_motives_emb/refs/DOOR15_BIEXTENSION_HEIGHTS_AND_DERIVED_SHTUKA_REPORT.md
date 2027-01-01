# Door 15 — 3-step biextension heights, archimedean product-formula completion, and the `DerivedShtukaOf` axiom system

**Scope.** Pure mathematics only (`--scope pure-lean`). There is no ML/RL/LLM/quant/inference content.
**Date.** 2026-12-29.
**Hygiene.** CPU only. stdlib Python with `fractions.Fraction` and `int` throughout. There are no floats and no bare `assert`s. Logarithms are handled by rigorous rational enclosures (atanh series with explicit tail bounds). **No Lean was compiled and `lake` was not invoked**, because the Lean pool was held by other workers. The `.lean` file is an uncompiled signature blueprint.

## Sources read (bounded slices)

| Source | Used for |
|---|---|
| `door10a_ext_blindness_cure/DOOR10A_…_REPORT.md` (in full), `verify.sh`, oracle header | Half-ray/apex theorems, k₀ = −v_ℓ(c), NG-3, the Kempf–Ness trichotomy, §4.4 Massey data, open target ML-Apex, receipt format |
| `door6_scholze_bridge/DOOR6_…_REPORT.md` (in full) | Odd-grade quaternionic J (J² = −1), SB(ℍ), Expectation 8.1 typing, strict-order fusion obstruction |
| `door9_logdet_g2_unification/DOOR9_…_REPORT.md` (in full) | LogDet optimum A⁻¹ for SPD priors; Lorentzian obstruction |
| `door10b_classification_ext_lean/DOOR10B_…_REPORT.md` (in full) | `kummer_unsatisfiable`, `selmer_unsatisfiable`, trace radical = strict block |
| `door5_axiomatic_forward/OPUS56_…_THEORY.md`, lines 101–191 only (grep) | Axioms A1–A7 and the hidden hypotheses H1–H6 / H-disc |
| `scholze_jugendtraum/Jugendtraum_fulltext.txt` pp. 56–60, 62 | Expectation 8.1 verbatim; p. 58: L = ℤ_p(1) in the coefficient direction; Exp. 9.1 (real fibre, Cartier dual of ℝ is ℝ[−1]); Def. 9.2 (twistor-ℙ¹ = SB(ℍ)); Exp. 9.6 |

Literature is cited **from memory and was not re-fetched**: Néron and Tate on local heights; Silverman, *Computing heights on elliptic curves* (1988), for Tate's series; Mazur–Tate biextensions and Nekovář's p-adic heights; Deligne on the ℓ-adic dilogarithm; Hain on biextension heights; Cattani–Kaplan–Schmid on the Deligne splitting; Faltings–Hriljac and Moret-Bailly on Arakelov degrees; Kempf–Ness and Richardson–Slodowy; Bruhat–Tits. The LMFDB regulators 0.0511114082 (37a1) and 0.0628165070 (43a1) are also quoted from memory, and are used only as cross-checks. Every claim that rests on one of these sources is marked **T3**.

## Artifacts

| File | What it is | SHA-256 |
|---|---|---|
| `verify_door15_biextension_derived_shtuka.py` | Exact oracle: **170 checks, 0 FAIL**, about 13 s per run | `7c38bef5f29492220a87b829056ad8fb46ec434a8d3afc071df7ba6afa1d7044` |
| `verify.sh` | R4 receipt: AST lint (no `assert`, no float/complex literals, no `float`/`complex`/`random`/`eval`/`exec`, imports ⊆ {sys, fractions, math}), then three runs (`-I -B`, `-I -O -B`, `-I -B -W error`) compared with `cmp` | `6bbe5099f09b4bdc9b8dc845d0d7329499fa8068e05e8e4dd20c1d394f059e45` |
| `verify_stdout.txt`, `verify_receipt.txt` | Full stdout and receipt | stdout `3cb6496dcf3f28b7977dc8acecfa0a64de091a9fb14443f5a297f9a866be51ef` |
| `Door15DerivedShtuka.lean` | Lean 4 signature blueprint, **UNCOMPILED, never typechecked**. It uses `axiom` placeholders for a missing Bruhat–Tits API and `sorry`/tactic sketches | `c86bff3c2e96da4ca103a32978bac322f36de54699aab5a379259d3384398650` |

Section counts: A (3×3 building) 51 · B (4×4 building) 21 · C (product formula, archimedean data, 37a1/43a1) 77 · D (Model II axioms) 18 · E (Expectation 8.1 ledger) 3 = **170**.

## Truth classes (as in Doors 5 and 10A)

- **T4**: proved here, or a standard theorem with an elementary proof given here. Finite instances are checked exactly.
- **T3**: true by a cited theorem, or under a named hypothesis.
- **T2**: an analogy or an observation.
- **T1**: false, or a label only.

---

## 0. Verdict

**`DOOR15_OBSTRUCTION_CERTIFIED`.** Question 2 refutes product-formula recovery. Adding one archimedean datum through the Artin–Whaples product formula does **not** recover ĥ(P₀) from Bruhat–Tits data. The product formula cancels exactly the global rescaling λ ∈ ℚ^×, and nothing else. ĥ(P₀) needs one more independent datum: the canonical archimedean Néron–Green function, equivalently the Hodge/Deligne splitting of the real biextension. The Kempf–Ness functional cannot supply it, because its infimum is not attained and its escape limit is blind to the corner.

| # | Question | Answer | Class |
|---|---|---|---|
| 1 | Geometry of Fix(H) for the 3-step Heisenberg (PGL₃) and the elliptic biextension (PGL₄) | Fix(H) is a **truncated Weyl sector**: {x ≥ −α, y ≥ −β, x + y ≥ −min(ν, α+β)} in an apartment (PGL₄: in the Levi flat k₂ = k₃). It is never bounded. (i) split: the whole flat. (ii-a) one class: a half-flat. (ii-b) both classes with only the forced corner: a sector with a **unique apex**. (iii) genuine corner: the apex becomes a **segment of τ+1 vertices**, τ = α+β−ν | T4 (proof + brute force over 60,231 and 39,311 vertices) |
| 1′ | Does the corner shift the apex independently of c₁, c₂? | Yes, but only through the integer τ_ℓ. The barycentre of the tip set moves by (τ/2)(1,1), and it is a vertex iff τ is even. A corner with v(z) ≥ α+β is invisible | T4 |
| 1″ | Critical test: does one ℓ-adic 3-step apex read ⟨P,Q⟩_ℓ? | **No (falsified).** Under ℚ_ℓ^× gauges on the graded pieces, the only surviving modulus is ζ = z/(a·b), relative to a fixed integral splitting (a fixed generator triple). Fix(H) records only τ = max(0, −v_ℓ(ζ)). The unit part of ζ is invisible: same image, same Fix, non-isomorphic representations | T4 (model); T3 (arithmetic reading) |
| 2 | Product formula + one archimedean datum ⇒ ĥ(P₀)? | **No.** (a) Completing 10A's apex coordinates with log\|c\|_∞ gives the **zero functional**. (b) The product formula does not choose the archimedean metric. (c) On 37a1 every finite local height of P₀ vanishes, so ĥ(P₀) = 2λ_∞(P₀) ∈ [0.0511113, 0.0511115] is entirely archimedean. (d) 37a1 and 43a1 generators have identical finite data but disjoint heights. (e) The Kempf–Ness infimum is not attained at 3 steps, and its limit loses the corner | T4 (exact) + T3 (Néron/Tate theorems) |
| 2′ | What does suffice? | Néron decomposition with canonical local metrics: integral models at geometric places, plus the canonical Green function / Deligne splitting at ∞ | T3 |
| 3 | Minimal `DerivedShtukaOf` | Five axioms DS1–DS5 (graded rigidity, integral filtered realisation, twisted pairing with L = ℤ_ℓ(1), archimedean Hodge datum, adelic product formula). They are mutually independent (seven countermodels). They reduce to `ShtukaOf` on irreducible V, and they are satisfiable on Kummer objects, where `ShtukaOf` is not. DS6 (leg fusion) is a candidate and stays OPEN | T4 (model level); T3 at the S1 layer |
| 3′ | Comparison with Expectation 8.1 | 6 of 11 rows are bridged at model level (objects, Cartier dual, L = ℤ_ℓ(1), the [1] shadow, the SB(ℍ) linear algebra, height toys). 5 rows are OPEN. **There is a structural mismatch: 8.1 removes the archimedean boundary, and that is exactly where DS4/DS5, and so heights, live** | T4 / OPEN |

**Corrections to the brief** (each is checked):
- (a) "Quarter-apartment" is the wrong fraction for PGL₃. The A₂ apartment has 6 Weyl chambers, so the sector is **one sixth** (the closed dominant chamber {x ≥ 0, y ≥ 0}). The restricted roots on the PGL₄ Levi flat are again of type A₂.
- (b) The 2-step object with both Kummer classes non-split **already** has a unique apex (case ii-b). The 3-step corner does not create the apex. It **destroys** uniqueness of the apex *vertex* when τ is odd.
- (c) "Unipotent-plus-torus" needs a **regular** torus element mod ℓ. For gr = ℤ_ℓ(2) ⊕ ℤ_ℓ(1) ⊕ ℤ_ℓ at ℓ = 3 this never happens (χ² ≡ 1 mod 3), and Fix leaves the apartment: 28 of 47 fixed vertices in the window are off it. This is the analogue of 10A's ℓ = 2 entanglement anomaly.
- (d) Without the torus, Fix(⟨A,B⟩) is not contained in any apartment (100 of 106 window vertices are off it). This is the analogue of 10A correction (a).

---

## 1. Question 1: 3-step biextensions in the buildings of PGL₃ and PGL₄

### 1.1 Finite models

**3×3 Heisenberg–Kummer–Massey** (gr = ℤ_ℓ(2), ℤ_ℓ(1), ℤ_ℓ; χ = cyclotomic):
- t = diag(u², u, 1), with u = 2 at ℓ = 5 and u = 3 at ℓ = 7. Here u², u, 1 are pairwise distinct mod ℓ.
- A = I + ℓ^α E₁₂ is the Kummer class a; B = I + ℓ^β E₂₃ is the Kummer class b; C = I + uℓ^ν E₁₃ is the corner.
- H is the closure of ⟨t, A, B, C⟩.

The general entry of H ∩ U is (a, b, ab/2 + n) with n ∈ N = H ∩ Z(U), and [A,B] = I + ℓ^{α+β}E₁₃ (A6, four valuation pairs). So the cup product a ∪ b forces a corner of valuation α+β. The corner generator C adds a corner that is **not** generated by commutators.

Arithmetic reading (T3): this is the ℓ-adic realisation of a mixed Tate object of weights 0, −2, −4. Its corner restricted to ker(a,b) is a Soulé/ℓ-adic-dilogarithm-type character with values in ℤ_ℓ(2). It exists when a ∪ b = 0 in H²(ℚ, ℤ_ℓ(2)), for example by the Steinberg relation b = 1 − a.

**4×4 elliptic biextension** E_{P,Q} (gr = ℤ_ℓ(1), T_ℓE, ℤ_ℓ):
- t = diag(8, 2, 4, 1), with 2·4 = 8 = χ (the det of T_ℓE) and residues 3, 2, 4, 1 mod 5 distinct.
- The middle SL₂ generators I+E₂₃ and I+E₃₂ stand in for an image of E[ℓ] that is irreducible mod ℓ.
- The row I + ℓ^α E₁₂ stands for κ_Q (via the Weil pairing), the column I + ℓ^β E₂₄ for κ_P, and the corner I + uℓ^ν E₁₄ for the local splitting / Mazur–Tate σ datum.
- **Self-dual** E_{P,P}: the Klingen unipotent U_c (column c, row (−c₃, c₂)) together with the alternating ψ = antidiag(1, 1, −1, −1), arranged so that g^Tψg = χ(g)ψ. Then E_{P,P} lands in the Klingen parabolic of GSp₄, whose unipotent radical is exactly a Heisenberg group (B5, B6).

### 1.2 Theorems

**Theorem 1.1 (torus pinning; T4).** Let t = diag(λ₁,…,λ_n) ∈ GL_n(ℤ_ℓ) have the λ_i pairwise distinct mod ℓ. Then Fix(t) is exactly the standard apartment.
*Proof.*
- e_i = ∏_{j≠i}(t − λ_j)/(λ_i − λ_j) lies in ℤ_ℓ[t], because all the denominators are units.
- A t-stable lattice L is a ℤ_ℓ[t]-module, so L = ⊕ e_iL and e_iL = ℓ^{k_i}ℤ_ℓe_i.
∎
Checked by brute force for ℓ = 5 (60,231 vertices, 19 fixed = apartment), ℓ = 7 (799 vertices, 7 fixed) and PGL₄ at ℓ = 5 (39,311 vertices, 15 fixed) (A1, B1). At ℓ = 3 the hypothesis fails and so does the conclusion (A9).

**Theorem 1.2 (Fix(H) is a truncated Weyl sector; T4).** In the 3×3 model,
```
Fix(H) = { [⊕ ℓ^{k_i} ℤ_ℓ e_i] :  k₂−k₁ ≥ −α,  k₃−k₂ ≥ −β,  k₃−k₁ ≥ −γ },   γ = min(ν, α+β).
```
In the 4×4 model the same law holds with (k₁, k₂ = k₃, k₄) in place of (k₁, k₂, k₃).

*Proof.*
- By Thm 1.1, Fix(H) ⊆ A. In the 4×4 model, the middle SL₂(ℤ_ℓ) further forces k₂ = k₃ (B2).
- The diagonal lattice ℓ^k is g-stable ⟺ v(g_ij) + k_j − k_i ≥ 0 for all i, j.
- Stabilisers are closed subgroups, so it suffices to test generators. The α+β bound coming from commutators is implied by the first two inequalities.
∎

Brute force agrees with the closed form in **every** case: ℓ = 5 for ten generator sets (A2), ℓ = 7 for three (A2), and PGL₄ for six including the Klingen self-dual model (B3).

| case | generators | Fix(H) | chambers at ∞ | tip set | dim End_G |
|---|---|---|---|---|---|
| (i) split | t | whole apartment (19/19 in window) | all 6 | none | 3 (A5) |
| (ii-a) only a | t, A | half-apartment x ≥ −α | 3 | none (a wall) | 2 |
| (ii-b) a, b, forced corner | t, A, B | closed Weyl sector, apex (−α,−β) | 1 (the flag W_•) | **unique vertex** | 1 |
| (iii) corner ν < α+β | t, A, B, C | sector truncated by x+y ≥ −ν | 1 | **τ+1 vertices** | 1 |
| corner ν ≥ α+β | t, A, B, C | identical to (ii-b) (A3) | 1 | unique | 1 |

**Proposition 1.3 (the corner shifts the canonical point; T4).**
- The dominance-minimal ("tip") vertices of Fix are {(x, −ν−x) : −α ≤ x ≤ β−ν}. There are τ+1 of them, with τ = max(0, α+β−ν).
- Their barycentre is (−α + τ/2, −β + τ/2), and it is a vertex iff τ is even.
- Checked on 81 parameter triples (A7).

This settles 10A's open target **ML-Apex** for this rank-3 family. End_G = ℚ is a division algebra, so a canonical *point* exists: the barycentre of the tip set, defined relative to the unique H-stable flag. A canonical *lattice* exists iff τ is even. So "End division ⟹ canonical vertex" is **false** for n = 3 (T4 counterexample: α = β = 0, ν = −1).

### 1.3 The critical test: gauge, units, and what survives

**Theorem 1.4 (gauge classification; T4).**
- A diagonal gauge D = diag(d₁, d₂, d₃) sends (a, b, z) ↦ (a d₂/d₁, b d₃/d₂, z d₃/d₁).
- So (α, β, ν) ↦ (α+δ₂−δ₁, β+δ₃−δ₂, ν+δ₃−δ₁), and Fix ↦ Fix − δ (A8, 5 gauges × 169 points).
- Choosing δ to set α = β = 0 shows that **the gauge orbit of Fix(H) is classified by τ alone.**
- The modulus ζ := z(g_C)/(a(g_A)·b(g_B)) is invariant under **all** diagonal ℚ_ℓ^× gauges, non-units included (A8: ζ = 2/25 in the test model), and v_ℓ(ζ) = ν − α − β = −τ.

**Theorem 1.5 (unit-corner blindness; T4).**
- For u ∈ ℤ_ℓ^×, the closure of C^ℤ is I + ℓ^νℤ_ℓE₁₃, which contains C_u = I + uℓ^νE₁₃. So H_u = H₁ as closed groups and Fix(H_u) = Fix(H₁).
- Brute force confirms this for u = 2, 1+ℓ and 3 (A4) and in PGL₄ (B4).
- Yet Hom(ρ₁, ρ_u) = 0 for u ∈ {2, 6, 3/7}, while Hom(ρ₁, ρ₁) = 1 (A4, B4), and ζ_u = uζ₁.
- Traces of all 585 words of length ≤ 3 agree for u = 1, for u = 2, and with the corner removed (A11).

**Corollary 1.6 (answer to the critical test).**
- A single ℓ-adic 3-step apex does **not** read ⟨P,Q⟩_ℓ.
- Gauge freedom washes the corner out except for one integer, τ_ℓ = max(0, −v_ℓ(ζ)).
- The exact gauge-invariant modulus that survives is ζ ∈ ℚ_ℓ^×. It is defined only after fixing a global/integral splitting, i.e. a fixed triple of reference Galois elements: replacing A by A·C changes the reference corner.
- Fix(H) is blind to the unit part ζ/ℓ^{v(ζ)} and to every corner with v_ℓ(ζ) ≥ 0. Both statements are T4 in the model.

T3 reading: the Mazur–Tate / Nekovář ℓ-adic height is extracted from the corner after fixing splittings of the 2-step pieces (local splittings, a complement to the Hodge filtration at v | ℓ). It is a ℚ_ℓ-valued number. Building vertices carry only valuations, so no lattice-position invariant can produce it.

---

## 2. Question 2: can the archimedean place plus the product formula recover ĥ(P₀)?

### 2.1 What the product formula cancels (T4)

**Proposition 2.1 (collapse of the completed apex functional).**
- In 10A, k₀(ℓ) = −v_ℓ(c). For every c ∈ ℚ^×, Σ_ℓ k₀(ℓ) log ℓ + log|c|_∞ = Σ_v log|c|_v = 0. Checked multiplicatively, ∏_ℓ ℓ^{k₀(ℓ)}·|c|_∞ = 1, for six rationals including 2^{106} (C1).
- So completing the apex coordinates by the archimedean |c|_∞ gives the **zero functional**. It is λ-invariant only because it is identically zero.
- If instead the local normalisations are chosen independently (an idèle), the sum is log of the idèlic norm. It moves under non-unit local gauges (c₂ = 2 gives norm 1/2) and ignores unit gauges (|7|₃ = 1).
- The (1/12)log|Δ|_v normalisation of Néron local heights is the same phenomenon: ∏_v|Δ/u¹²|_v = 1 for u = 6 and u = 5/2 (C9).

**Proposition 2.2 (heights are sums of local Busemann terms; T4).**
- For x = [w₀:w₁] ∈ ℙ¹(ℚ) and an adelic metric (lattices L_p, a norm at ∞), H(x) = ∏_v ‖w‖_v is independent of w. Checked for 6 points × 5 values of λ × 6 metrics, including a non-standard lattice at ℓ = 3, the L² norm and a non-diagonal Hermitian form (C2).
- The local term at p is p^{−ord_L(w)}, the Busemann coordinate of the end [w] at the vertex [L].
- Changing L to L′ changes it by at most d(L, L′)·log p (726 cases, C2).
- **This is the precise sense in which the PI's mechanism is right:** the product formula makes Σ_v λ_v independent of the gauge.

**Proposition 2.3 (the product formula does not choose the archimedean metric; T4).**
- H_{L²}²/H_max² ∈ [1, 2] takes 13 distinct values on 96 primitive points (C3). No global scalar can reconcile the two metrics.
- A canonical choice needs extra structure. For [2] on 𝔾_m (squaring), the max metric is invariant: H_max(φw) = H_max(w)² exactly.
- The L² metric has defect ratio in [1/2, 1), and its Tate limit converges to the max metric (C4). Dynamics, i.e. the group law, is the extra datum.

### 2.2 The archimedean obstruction (T4 instances, T3 general)

**Theorem 2.4 (Kempf–Ness at three steps).**
- Let M₁ = I+E₁₂, M₂ = I+E₂₃, M₃ = I+hE₁₃ and Φ(H) = Σ tr(H M_i H⁻¹ M_iᵀ). Then exactly, Φ(diag(t², t, 1)) = 9 + 2t + h²t² (C5, for h ∈ {1, 5/2}; for h = 0 the identity is 6 + 2t).
- Φ > 9 strictly and decreases along t = 2^{−k}. The Schur bound Φ ≥ 9 holds on three non-diagonal SPD samples.
- The normality equations H M = Mᵀ H force H₁₁ = 0, so no positive-definite minimiser exists.
- **The corner enters only at order t² and disappears in the Kempf–Ness limit.** The archimedean escape direction (Kempf's flag W_•) is corner-blind. In general (T3) the minimisers of Φ form one Z(ρ)^×-orbit and exist only for semisimple ρ (Kempf–Ness, Richardson–Slodowy). This extends 10A Thm 6.2 to 3-step objects.

**Proposition 2.5 (a real splitting can kill the corner; T4).**
- Conjugating by u = [[1,p,r],[0,1,q],[0,0,1]] sends z ↦ z + aq − pb (C6).
- If (a, b) ≠ 0, every target value (0, 1, −13/4) is attained. If a = b = 0, the corner is invariant.
- So the archimedean corner is a function on the torsor of splittings. A number appears only after a **canonical splitting**: the Deligne splitting of the real mixed Hodge structure (T3), equivalently Néron's canonical Green function.

**Proposition 2.6 (what Doors 6 and 9 supply; T4 linear algebra).**
- Door 6's J(z,w) = (−w̄, z̄) admits exactly ℝ_{>0}·I as J-compatible Hermitian forms (C7).
- For a weight-1 H¹ with period τ, the Weil operator C_τ = (1/y)[[−x, 1], [−(x²+y²), x]] satisfies C_τ(1,τ) = i(1,τ) and C_τ² = −1. The Hodge metric h_τ = C_τᵀQ is SPD with det 1, and J_τ = C_τ∘conj makes h_τ the unique J_τ-compatible metric up to scale (three values of τ).
- h_τ varies with τ. **So Door 6 pins the graded metric only once the Hodge structure is given.**
- Door 9's LogDet has the unique optimum A⁻¹ once an SPD prior A is given (that prior is the Hodge metric). Neither door supplies the splitting.

### 2.3 Explicit rank-one test: 37a1, and the 43a1 control

**Theorem 2.7 (the generator of 37a1 has purely archimedean height).** E: y² + y = x³ − x, Δ = 37, P₀ = (0,0).
- **(T4)** x(nP₀) = A_n/D_n², with D_n = 1,1,1,1,2,1,3,5,7,4,23,29 for n = 1..12. Strong divisibility gcd(D_m, D_n) = D_{gcd(m,n)} holds for m, n ≤ 24.
- **(T4, given reduction-injectivity, T3)** #E(𝔽₂) = 5 and #E(𝔽₃) = 7, so E(ℚ)_tors = 0 and P₀ has infinite order.
- **(T4)** The reduction mod 37 has a unique node (5,18), and nP₀ never reduces to it. So λ_p(nP₀) = ½max(0, log|x|_p) at every p, and **Σ_p λ_p(nP₀) = log D_n = 0 for n = 1, 2, 3, 4, 6.**
- **(T4 given Tate's series theorem, T3)** On the model x′ = x + 2 (b′ = (−24, 22, −23, 17)):
  - The three roots of ψ′ are bracketed to 2⁻⁴⁷, and x′ ≥ 25/28 > 0 on E(ℝ).
  - z ≥ 34/2033 on E(ℝ) (8,454 interval pieces), and sup|log z| ≤ M = 45/11.
  - The rigorous enclosure is
    ```
    λ_∞(P₀) ∈ [0.025555663709, 0.025555744988]      (Silverman normalisation)
    ĥ(P₀) = 2λ_∞(P₀) ∈ [0.051111327418, 0.051111489976]   (BSD normalisation)
    ```
    It contains the literature regulator 0.0511114082 (T3 cross-check).
- **(T4)** Quadraticity: λ_∞(nP₀) + log D_n overlaps n²λ_∞(P₀) for n = 2..8. **Dropping log D_n breaks it for n = 5, 7, 8.** The product-formula-consistent finite part is exactly log D_n, and everything else is archimedean.

**Theorem 2.8 (finite data do not determine ĥ; T4 given T3).** E′ = 43a1: y² + y = x³ + x², Δ = −43, P₀ = (0,0).
- x(nP₀) is integral for n = 1, 2, 3, 4, 7, and the node mod 43 is avoided.
- Torsion is trivial: the odd part by the counts 5 and 6, the 2-part because 4x³ + 4x² + 1 has no rational root.
- So every finite local height of P₀ is 0, exactly as on 37a1. Both are primitive generators (T3), so 10A's coefficient-place apex readouts are 0 at every good ℓ for both.
- The enclosures are **disjoint**: ĥ(43a1, P₀) ∈ [0.062816465137, 0.062816593428], which contains 0.0628165070 (C11).

**Corollary 2.9 (refutation of the product-formula hypothesis).**
- Any functional F of finite-place Bruhat–Tits data (geometric-place local heights and coefficient-place apex readouts), completed by the product formula, takes the same value on (37a1, P₀) and (43a1, P₀). But their canonical heights differ.
- Within 37a1, F sees the ratios ĥ(nP₀)/ĥ(P₀) = n² (10A), and never the scale ĥ(P₀) = 2λ_∞(P₀).
- **The missing datum is the canonical archimedean local height**, which needs the period lattice / Hodge structure (Néron's σ-function formula, T3).

**Contrast with 𝔾_m (T4).** For b ∈ {2, 3, 6, 5/3, 3/5}:
- The coefficient-place data m_ℓ(b) = 0 are identical for ℓ = 3, 5, 7, while the heights are H = 2, 3, 6, 5, 5. For b ∈ {2, 3, 6} every finite log⁺|b|_p vanishes (C4b).
- For 𝔾_m, however, |b|_∞ = ∏_p p^{v_p(b)}: the *signed* finite data fix log|b|_∞ through the product formula, because the canonical Green function on ℂ^× is log⁺|z|.
- For elliptic curves no such formula exists: λ_∞ depends on the period lattice.
- This is the exact line between what the product formula supplies (toric) and what needs Hodge/Green data (abelian).

**What suffices (T3).** ĥ = Σ_v λ_v requires:
- canonical local metrics: the Néron model at finite places, and the canonical Green function / Deligne splitting at ∞;
- equivalently, ĥ(P) = deĝ (P,P)^*𝒫 for the canonically (cubically) metrised Poincaré biextension (Faltings–Hriljac, Moret-Bailly).

The product formula is what makes that degree well defined. It is not a substitute for the archimedean metric.

---

## 3. Question 3: the minimal `DerivedShtukaOf` axiom system

### 3.1 Data and axioms

A `DerivedShtukaOf(ρ)` datum for ρ: G_{ℚ,S} → GL(V), V over ℚ_ℓ, consists of:
- the weight (socle) filtration W_• with graded pieces gr₀,…,gr_{k−1};
- rigidified lattices L_i ⊂ gr_i, fixed absolutely and not up to homothety;
- a filtered integral perfect complex 𝒞 (Model II: a lattice L_tot in degree 0, with the extension classes as filtered morphisms gr_j → gr_i[1]);
- a pairing ψ: 𝒞 ⊗ 𝒞 → ℤ_ℓ(1);
- an archimedean datum (s_∞, h_i, J_i);
- local metrics/readouts at all places.

| Axiom | Statement | Model II predicate (oracle) |
|---|---|---|
| **DS1 Graded rigidity** | Each gr_i is irreducible with End_G(gr_i) a division algebra. L_i is its canonical point: the Bruhat–Tits circumcentre, which is the unique stable lattice when gr_i is residually irreducible | L_i stable and unimodular under every block; for 2-dimensional blocks, no common invariant line mod ℓ |
| **DS2 Integral filtered realisation** | 𝒞 exists with gr_i(𝒞) = L_i **exactly**, i.e. the extension classes are integral relative to the rigidification. Morphisms are filtered derived morphisms, so Ext¹ = Hom(gr_j, gr_i[1]) is part of the structure | L_tot is block upper triangular, its diagonal blocks generate L_i, and it is stable |
| **DS3 Shifted twisted duality** | ψ induces 𝒞 ≃ 𝒞^∨(1)[1] (Cartier/Tate shape E ↦ E^∨(1)[1]). It is W-compatible (W_i^⊥ = W_{k−1−i}) and integrally perfect after rescaling | the space of equivariant forms g^Tψg = χ(g)ψ is non-zero, block-antidiagonal and non-degenerate, with v_ℓ det(L_totᵀψL_tot) ≡ 0 mod n |
| **DS4 Archimedean Hodge datum** | A real splitting s_∞ of W (the Deligne splitting), SPD metrics h_i on gr_i ⊗ ℝ, and on odd-weight gr_i a quaternionic J_i with J² = −1 and h_i J-compatible (Door 6 grade) | s block-unipotent; h_i SPD; for odd weight, J² = −I and JᵀhJ = h |
| **DS5 Adelic product formula** | Local metrics at every place, almost all standard, each of weight one under ℚ^×. The global degree Σ_v log‖s‖_v is then independent of the section | the total readout is invariant under λ ∈ {2, 3, 5/7, 12, −1/10} |
| DS6 (candidate, **not** in the minimal system) | Leg fusion: restricting a two-leg object to the diagonal gives the convolution | OPEN. Door 6 proved (T4) that the strictly ordered S3-B legs cannot fuse |

### 3.2 Backward compatibility (T4 at model level; T3 at the S1 layer)

**Theorem 3.1.** Let k = 1 and V be residually irreducible. Then a `DerivedShtukaOf(ρ)` datum is the same thing as the `ShtukaOf` canonical lattice class [L], together with a pairing ψ and a metric h, each unique up to scalar.

*Proof.*
- DS1: L is the unique stable lattice up to homothety. Two non-homothetic stable lattices L′ ⊂ L with L′ ⊄ ℓL give a proper non-zero stable subspace of L/ℓL.
- DS2: L_tot = L₁.
- DS3: ψ is unique up to ℚ_ℓ^× by Schur. ψ(L) is a stable lattice in the residually irreducible V^∨(1), so ψ(L) = ℓ^jL^∨(1), and ℓ^{−j}ψ is perfect.
- DS4: s = I, and h is unique up to ℝ_{>0} (Prop. 2.6).
- DS5: the remaining global scalar is fixed up to ℚ^×. That is the homothety class, i.e. `ShtukaOf`'s `Same`-class output.
∎

Checked (D3):
- Fix = {standard vertex} among 531 tree vertices at ℓ = 5.
- The equivariant pairing is 1-dimensional and perfect.
- End_G = ℚ.

The transfer to the asymptotic S1 layer (`LowLattice`, `Same`, `Bdd`) inherits Door 5's hidden hypotheses H-disc/H-nat (T3).

**DerivedShtukaOf cures what ShtukaOf cannot (T4).** On the Kummer object E_a, E₁₂ = (A−1)/ℓ lies in the image algebra and in the trace radical, so A7(iii) collapses (D4; Door 10B `kummer_unsatisfiable`). The same object satisfies DS1–DS5 (D1).

### 3.3 Independence (T4, exact countermodels)

| model | DS1 | DS2 | DS3 | DS4 | DS5 |
|---|---|---|---|---|---|
| P1 irreducible T_ℓE stand-in (k=1) | T | T | T | T | T |
| P2 Kummer E_a (k=2) | T | T | T | T | T |
| P3 biextension E_{P,P} (k=3, Klingen) | T | T | T | T | T |
| M1 reducible graded piece diag(χ,1) | **F** | T | T | T | T |
| M2 class c = 1/ℓ relative to rigidified gr lattices | T | **F** | T | T | T |
| M3a E_{P,P} rigidified as ℤ_ℓ(1), T, ℓℤ_ℓ (v det ψ = 2 ≢ 0 mod 4) | T | T | **F** | T | T |
| M3b mixed Tate Heisenberg with system twist (1) | T | T | **F** | T | T |
| M4a E_{P,P}, metric diag(1,2) on T (not J-compatible) | T | T | T | **F** | T |
| M4b E_{P,P}, Lorentzian metric diag(1,−1) (Door 9) | T | T | T | **F** | T |
| M5 E_{P,P} with a scale-free archimedean readout | T | T | T | T | **F** |

Each countermodel fails **exactly** one axiom (D2). For M3b: the only twist-(1) equivariant pairing of the Heisenberg is degenerate (rank 2, coming from the Kummer quotient), and there is none with twist (2) when a and b are independent.

### 3.4 Side-by-side with Scholze, Expectation 8.1

Expectation 8.1 (p. 56) reads: for E ∈ D_qc(U), RHom(RΓ_c(E), 𝔾_m) ≅ RΓ(E^∨ ⊗ L)[1]. Here U removes the archimedean boundary and the tautological leg. On p. 58, L is identified with **ℤ_p(1) in the coefficient direction**.

| Expectation 8.1 component | `DerivedShtukaOf` axiom | Status | Evidence |
|---|---|---|---|
| objects E ∈ D_qc(U) | DS2 integral filtered perfect realisation | **T4 (model)** | A2, B3, D1 (19 checks) |
| RHom(−, 𝔾_m), with 𝔾_m ↔ T_ℓ𝔾_m = ℤ_ℓ(1) | DS3 twisted pairing | **T4 (model)** | B5, D2 M3a |
| L = ℤ_p(1) in the coefficient direction (p. 58) | DS3 system twist (1) | **T4 (model)**: E_{P,P} is self-dual with twist (1); E_{P,Q} and the mixed Tate Heisenberg are not | B5, D2 M3b |
| shift [1] | DS3 [1] | **T4 shadow** (cd-1 dimension identity; 10A has the cd-2 tame model with [2]) | E1 |
| twistor-ℙ¹ = SB(ℍ) at ∞ (Def. 9.2) | DS4 odd-grade J | **T4 linear algebra** (J-metric unique up to scale; Hodge J from the weight-1 Weil operator) | C7 |
| Exp. 9.1: Cartier dual of ℝ is ℝ[−1], no displayed [1] | DS4 + DS5 | **OPEN** | — |
| archimedean boundary **removed** in 8.1 | DS4 + DS5 live exactly there | **OPEN (structural mismatch)**: heights need what 8.1 excludes | Thms 2.4–2.9 |
| tautological leg removed | not modelled | **OPEN** | — |
| collision diagonal / leg fusion | DS6 candidate | **OPEN** (Door 6 T4 obstruction for strict order) | Door 6 §5 |
| base change in T | not modelled | **OPEN** | — |
| heights: biextension corner + product formula | DS4 + DS5 + Néron/Hodge datum | **T4 toys** | C1, C5, C6, C10, C11 |

---

## 4. Truth-class ledger

| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | Regular torus ⇒ Fix(t) = apartment | T4 | Thm 1.1; A1, B1 |
| 2 | Fix(H) = truncated Weyl sector (3×3 and 4×4) | T4 | Thm 1.2; A2, B3 |
| 3 | Tip set has τ+1 vertices; barycentre shift τ/2; vertex iff τ even | T4 | Prop 1.3; A7 |
| 4 | ML-Apex (n = 3): End division ⇏ canonical vertex | T4 | α = β = 0, ν = −1 |
| 5 | Gauge orbit of Fix classified by τ; ζ = z/(ab) gauge invariant | T4 | Thm 1.4; A8 |
| 6 | Unit-corner blindness (same image, non-isomorphic) | T4 | Thm 1.5; A4, B4, A11 |
| 7 | A single ℓ-adic apex reads ⟨P,Q⟩_ℓ | **T1 (false)** | Cor 1.6 |
| 8 | ℓ-adic height = corner after splitting, ℚ_ℓ-valued | T3 | Mazur–Tate, Nekovář |
| 9 | ℓ = 3 collision for gr ℤ(2) ⊕ ℤ(1) ⊕ ℤ | T4 | A9 |
| 10 | E_{P,P} ⊂ Klingen parabolic of GSp₄; E_{P,Q} not self-dual | T4 | B5, B6 |
| 11 | Completed apex functional ≡ 0 | T4 | Prop 2.1; C1 |
| 12 | Heights = Σ local Busemann terms, gauge-free by the product formula | T4 | Prop 2.2; C2 |
| 13 | The product formula does not fix the archimedean metric; dynamics does (𝔾_m) | T4 | Prop 2.3; C3, C4 |
| 14 | Kempf–Ness infimum not attained at 3 steps; limit corner-blind | T4 (instances) / T3 (general) | Thm 2.4; C5 |
| 15 | A real splitting change moves the corner arbitrarily when (a,b) ≠ 0 | T4 | Prop 2.5; C6 |
| 16 | Door 6 J pins the metric up to scale; J depends on τ | T4 | Prop 2.6; C7 |
| 17 | Σ_p λ_p(nP₀) = log D_n on 37a1; = 0 for n = 1, 2, 3, 4, 6 | T4 (given the λ_p formula, T3) | C9 |
| 18 | λ_∞(P₀) ∈ [0.025555663709, 0.025555744988] | T4 given Tate's series (T3) | C10 |
| 19 | 37a1 and 43a1 generators: same finite data, disjoint ĥ | T4 given T3 | C11 |
| 20 | Product formula + finite BT data + one archimedean datum ⇒ ĥ(P₀) | **T1 (false)** | Cor 2.9 |
| 21 | ĥ = Arakelov degree of the canonically metrised biextension | T3 | Faltings–Hriljac, Moret-Bailly |
| 22 | 𝔾_m: signed finite data + product formula fix log\|b\|_∞ | T4 | C4b |
| 23 | DS1–DS5 independent | T4 (model) | D2 |
| 24 | Backward compatibility to `ShtukaOf` | T4 (model) / T3 (S1 layer) | Thm 3.1; D3 |
| 25 | DerivedShtukaOf satisfiable on Kummer, ShtukaOf not | T4 | D1, D4 |
| 26 | 8.1 rows bridged (6) / open (5) | T4 / OPEN | E2 |
| 27 | Archimedean boundary removed in 8.1 is where heights live | T2 (structural observation) | §3.4 |

## 5. Lean 4 blueprint (`Door15DerivedShtuka.lean`, **UNCOMPILED**)

Signatures only:
- `InRegion`, `tau`, `torus_pins_apartment`, `fix_heisenberg_region`, `tip_card`;
- `zeta_gauge_invariant` (`field_simp; ring` sketch), `heisenberg_commutator`;
- `corner_splitting_change`, `phiPath_gt` (`nlinarith` sketch), `normality_forces_H11`, `product_formula`;
- the structure `DerivedShtukaDatum`, with DS1–DS5 as **`axiom` placeholders** pending a Bruhat–Tits `LatticeClass` API, which Mathlib lacks.

Recommended order for a future build slot: `zeta_gauge_invariant` → `corner_splitting_change` → `phiPath_gt` → `normality_forces_H11` → `heisenberg_commutator`. These are the closest to compiling as written.

## 6. Limits

- **Finite models stand in for Galois images.** The torus, the middle SL₂ and the generator triples are explicit topological generators. Identifying them with actual Galois images (regular elements mod ℓ, large image of E[ℓ], Soulé-type corners) is T3.
- **Finite windows.** Brute force covers HNF windows of radius r ≤ 2 (PGL₃) and r = 1 (PGL₄). The infinite statements are carried by the proofs of Thms 1.1–1.2, not by the enumeration. Tip-set statistics use a 29×29 apartment window.
- **ℓ-adic height not computed.** Cor 1.6 is a structural no-go: lattice positions carry only valuations. No Mazur–Tate height was evaluated numerically.
- **The 37a1/43a1 enclosures depend on two T3 inputs:** the validity of Tate's series when x′ > 0 on E(ℝ), and the formula λ_p = ½max(0, log|x|_p) at points of nonsingular reduction. All arithmetic inside is exact. The LMFDB regulators are cross-checks only. The generator status of P₀ (rank 1) is T3.
- **Model II is a model.** DS2 tests only the degree-0 lattice of the perfect complex, and DS3 tests module-level duality plus a cd-1 dimension shadow. Neither a global Selmer complex nor Poitou–Tate duality is constructed.
- **The 8.1 comparison is typological.** No construction of (Spec ℤ)^Weil, RΓ_c or the twistor gluing is attempted. The "T4" rows mean that the model-level linear algebra matches, not that 8.1 is proved.
- **No Lean was compiled.** The `.lean` file contains `axiom` placeholders and `sorry`.
- **Literature citations are from memory** and were not re-fetched.

## 7. R4 3/3 receipt

```
$ ./verify.sh
7c38bef5f29492220a87b829056ad8fb46ec434a8d3afc071df7ba6afa1d7044  verify_door15_biextension_derived_shtuka.py
Python 3.14.8
AST lint passed: zero bare asserts, zero float/complex literals, no float()/complex()/random/eval/exec, imports = sys, fractions, math
SUMMARY: 170 PASS, 0 FAIL
RESULT: ALL CHECKS PASS
R4 3/3 byte-identical stdout (-I -B, -I -O -B, -I -B -W error), SHA-256 3cb6496dcf3f28b7977dc8acecfa0a64de091a9fb14443f5a297f9a866be51ef
```

# VERDICT: DOOR15_OBSTRUCTION_CERTIFIED
