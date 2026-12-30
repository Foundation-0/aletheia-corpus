# Shtukas over Spec(ℤ) and the constantterm/gln definitions: an exact bedrock comparison

**30 December 2026 · pure mathematics + pure-`Init` Lean 4.37.1 · CPU only**

Scholze's footnote 6 says the relation between his course and the constantterm/gln definition "is not clear to me". This report does not settle that relation. It cuts it into layers and proves what can be proved exactly on each one. On each layer it names the specific datum present on one side and missing on the other.

## Verdict table

| Layer | Result | Status |
|---|---|---|
| Source audit | `mit_gln_full_text.txt` has **no** definitions. There is no `Shtuka0f`. The 7-field object is `ShtukaOf`, and its `unique` is a **field (an axiom)**, not a consequence of `low` + `short`. | Fact, line-cited (§0) |
| Local leg data (S2-local) | Alpoge's `pos(A,B)` equals the `IsInv` elementary-divisor exponents of `reesLattice A`, `reesLattice B` (both are in the same gln file). So leg types are exactly affine-Grassmannian relative positions of graded lattices over K⟦t⟧. | **Theorem T5**, proved; independently verified (150 pairs) |
| Composed dilations / leg fusion | pos(A,C) ≼ pos(A,B) + pos(B,C) in dominance order. Max is subadditive, min is superadditive, deg is additive. The naive entrywise sharpening is **false**. | **Theorem T4**: proved for n ≤ 3; exhaustive over F₂ for n = 4 (3.95 M triples); for general n it follows from T5 plus the known building triangle inequality |
| Leg balance, minimal legs | Σ_r typeDeg l_r = 0. One leg is impossible. Two legs force l₂ = −l₁ ≥ 0. The minimal 3-leg chains have L¹-weight 4, and there are **exactly 5** for every n ≥ 2. | Re-derived (Door 5/10B) + **new census theorem** (§3.3) |
| S1 (`low` + `short` → `unique`) | `unique` asserts that low + short cut out **one generic-sameness class** of box families at admissible truncations. Finite abstraction: R-stable lattices with a height bound are pinned to a finite interval of bounded index. The pin is unique iff disc R = ±1. It is sharp: Eichler level N gives exactly 2 maximal orders at mutual index N. | **Theorems R1, G** + minimal counterexamples for dropping Axiom 1 (n = 1) or Axiom 5 (n = 2, minimal) |
| S2 (global modification) | Degree conservation and fusion match function-field shtukas. **Obstruction:** in a ShtukaCondition the chain closes with the **identity** (V_m = V₀ = 0). Scholze's Rem. 2.6(a) closes with **F_S\***. Degree data provably cannot see the difference. | **Theorem S2-Obs** (§5) |
| S3 (real place) | 𝒯 ≤ ℝ_{>0} sees only \|·\| : W_ℝ → ℝ_{>0}, which kills j. Any grading normalization either misses every quaternionic slope or makes Alpoge's **bar** (`IsSimple`) quaternionic on a ℂ¹, which is impossible. The gr-functor to Isoc_ℝ forgets relative position, so Isoc_ℝ cannot see legs. | **Theorems S3-a/b/c** + minimal closing axiom (Q) (conditional) |
| Q2.2 tensor complexity | The sources contain **no** arithmetic tensor-complexity lower bound. The nearest bare inequality is the `algebra` field's additive-level closure. We prove its sharp finite form and refute the naive max-sharpening. | Honest gap + small theorem (§7) |

Verification: `verify_shtuka_bedrock.py` passes **all checks with 36/36 mutations rejected**, with **3/3 byte-identical** R4 runs and 0 stderr bytes (`R4.txt`). `ShtukaJugendtraumBedrock.lean` has **34 theorems**. `lake build` and `leanchecker --fresh` both exit 0. The axioms used are ⊆ {propext, Classical.choice, Quot.sound} (`lean_receipt.txt`).

---

## 0. Source audit (read this first: it corrects the brief)

Snapshot `~/.cache/aletheia-snaps/shtuka_jugendtraum_puresrc/` (SHA-256 of the text files: `Jugendtraum.txt` 7ef9443f…, `mit_gln_full_text.txt` 26cde397…, `readme_constantterm_gln.md` 0e1abc4f…).

1. **Footnote 6** is at `Jugendtraum.txt` l.436–439, attached to the preface sentence "No AI was used in the generation of the ideas, or any part of this manuscript.⁶" (l.436):
   > ⁶Independently, while this course was going on, a proposed definition of shtukas over Spec(Z) has appeared, resolving virtually all the questions mentioned above, via very heavy use of AI; cf. https://github.com/constantterm/gln.
   > The relation to the contents of this course is not clear to me. (l.438–439)

2. **`mit_gln_full_text.txt` contains no mathematical definitions.** It is 3 lines; line 2 is Sutherland's verification-status page. Its relevant sentences, verbatim:
   > "Whether they say what their names suggest is a separate question, which these checks do not answer: the challenge defines everything its statements use on top of Mathlib, in 37,779 lines."
   > "Results.shtukas_definition 37,755 a conjunction of 3 clauses"
   > "The challenge file is checked against its sha256 on the check machine ( 7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d ; …"
   > "Here four modules under GaussianModel make simp print PANIC at Lean.Expr.appArg! …"

   The words ShtukaCondition, jet, ultrafilter, dilation and tensor lower bound **do not occur** in it. The brief's descriptions of these objects therefore had to be checked against the actual Lean sources below.

3. **Sources actually used for the gln side** (outside the snapshot; prior local fetches, read-only):
   * `Challenge.lean`, local copy `../../portals_dec29_gln_pnp/raw/mit_gln_challenge.lean`. Its SHA-256 is `7192667d…4e1d`, **identical to the hash on the MIT page**. In it, `AbelianMotives.Shtukas` (l.37222–37223) is the first clause of `Results.shtukas_definition` (l.37755) and includes `Statement.RepresentationHasShtuka W`, whose core is `structure ShtukaOf` (l.28665–28682).
   * `Results/Clauses/Shtukas/Defs.lean` (`../../portals_dec29_gln_pnp/shtuka_legs_door/raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean`, SHA-256 `2c85f8d2…f260`, 493 lines; three independent fetches agree). It defines `JetFiltration` (l.14–18), `c` (l.49), `reesLattice` (l.56–58), `d`, `m`, `pos` (l.60–67), `typeDeg` (l.86), `IsInv` (l.92–97), `BandFunction.legs/type` (l.142–144), `IsSimple` (l.199–200) and `ShtukaCondition` (l.221–230). The snapshot does not name the author. The brief attributes the definitions to Alpoge, and I keep that name for reference only.

4. **Corrections to the brief.**
   * There is no `Shtuka0f`. The object is `ShtukaOf`, with the seven fields `low, scale, value, frobenius, short, unique, algebra`.
   * "Axiom 1 + Axiom 5 force Axiom 6" is **not** how the structure is built. `unique` is an independent field. It quantifies over every competitor `Y` that satisfies `low` and the `short`-type bound. §4 says what this determines.
   * `ShtukaCondition` is stated for a `[CharZero K]` field. The F₂/F₃/F₅ computations below use that the relevant statements are field-independent combinatorics (T0). The Q runs are the char-0 instances.

### 0.1 Verbatim definitions used

`ShtukaCondition` (Defs.lean l.221–230):
```lean
structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i
```
`pos` (l.60–67): `d A B i j = finrank (A.W i ⊓ B.W j)`, `m = d(i,j) − d(i+1,j) − d(i,j+1) + d(i+1,j+1)`, `pos = ∑ᶠ (i,j), replicate (m i j).toNat (j − i)`.

`ShtukaOf` (Challenge.lean l.28665–28682), the fields that matter here:
```lean
  low : W.LowLattice (Z ∘ s) s
  short : AtPrimes W ρ I fun a ω F => (W.fibre I ω s).Vec (Z ∘ s) (fun i => matrixOf ρ (F i)) (θ * a)
  unique (Y : I → W.Boxes ℤ_[ℓ] (Spanned ρ)) : W.LowLattice Y s →
    AtPrimes W ρ I (fun a ω F => (W.fibre I ω s).Vec Y (fun i => matrixOf ρ (F i)) (θ * a)) →
    ∀ n t : I → ℕ, I.Modulus n → t ≤ n → (W.generic I).Same (fun i => Z (s i) (n i) (t i)) fun i => Y i (n i) (t i)
  algebra : AtPrimes W ρ I fun _ ω _ => let φ := W.fibre I ω s
    φ.Vec (Z ∘ s) 1 0 ∧ (∀ x y a b, φ.Vec (Z ∘ s) x a → φ.Vec (Z ∘ s) y b → φ.Vec (Z ∘ s) (x * y) (a + b)) ∧
    ∀ x a, φ.Vec (Z ∘ s) x a ↔ φ.Bdd (Z ∘ s) (fun _ => W.β ℤ_[ℓ]) (fun i => tr ∘ₗ .mulRight ℤ_[ℓ] (x i)) a
```

### 0.2 Scholze-side objects used (verbatim, `Jugendtraum.txt`)

* Def. 2.5 (l.607–620): legs x₁,…,x_m : S → X with graphs Γ_i; a vector bundle E on X_S; "an isomorphism φ_E : F_S^∗E|_U ≅ E|_U where U = X_S ∖ ⋃ Γ_i". l.622: "In other words, a shtuka is a vector bundle with a meromorphic Frobenius isomorphism."
* Rem. 2.6(a) (l.627–655): "One can record intermediate modifications … E₁|_{X_S∖Γ₁} ≅ E₂|_{X_S∖Γ₁}, …, E_m|_{X_S∖Γ_m} ≅ F_S^∗E₁|_{X_S∖Γ_m}. Their composite gives an isomorphism F_S^∗E₁|_U ≅ E₁|_U." Rem. 2.6(b) (l.657): "One can bound the modifications, i.e. the zeros and poles of the maps".
* Def. 9.2 (l.2979–2980): "The real Fargues–Fontaine curve FF_ℝ is the twistor-P¹, which is the nonsplit real form of P¹, i.e. the Severi–Brauer variety of the Hamilton quaternions H."
* Rem. 9.4 (l.2989–2991): "The real part of (Spec Z)^Weil is basically given by the twistor-P¹".
* §9.1 (l.3003–3009): O(1) "whose pullback to P¹_C has degree 2"; "only half-integral slopes appear".
* Thm. 9.5 (l.3015–3018): every E ∈ VB(FF_ℝ) is ≅ ⊕_{λ∈½ℤ} O(λ)^{n_λ}. l.3024–3026: D_λ = ℝ for λ ∈ ℤ, D_λ = H for λ ∈ ½ℤ∖ℤ; "D_λ is the central division algebra of Hasse invariant λ ∈ ½Z/Z = Br(R)".
* Isoc_ℝ (l.3041–3044): "Objects of Isoc_R are finite-dimensional graded C-vector spaces V = ⊕_{n∈Z} V_n together with a graded antiholomorphic isomorphism α : V → V such that α²|_{V_n} = (−1)^n."
* l.3064–3070: "Case F number field. In this case, there is no known direct linear-algebraic description of Isoc_F. … (Note that in the function field case, Isoc_F sees only the F_q-points of the desired moduli spaces of shtukas, so also in the number field case, we will only see a small part of the picture with Isoc_F.)"
* Exp. 9.6 (l.3072–3073): "There is a tensor functor Isoc_Q → VB((Spec Z)^Weil ×_{Spec Z} Spec Q)."

---

## 1. Notation

D = (Kⁿ)^∨. A jet filtration A is D = A₀ ⊇ A₁ ⊇ … ⊇ A_{N+1} = 0. For v ∈ D ∖ 0 put ν_A(v) = max{i : v ∈ A_i}. Write c(A) = Σ_{j≥1} dim A_j (Defs.lean `c`). The zero filtration `0 = ofSubspace ⊥` has A₁ = 0, and c(0) = 0. "Type" of A means the multiset pos(0, A) = {i^{dim gr_i A}}. Dominance x ≼ y for multisets of size n means Σ top-k(x) ≤ Σ top-k(y) for all k < n, with equality at k = n. x + y denotes the sorted sum of the two descending sequences.

## 2. Exact laws of `pos` (Theorems T0–T5)

**T0 (common splitting; GL-invariance).** Any two filtrations A, B of D have a basis f₁…f_n of D such that every A_i and every B_j is spanned by a subset of it. (This is the standard fact that the lattice generated by two chains of subspaces is distributive, equivalently the Bruhat decomposition P_A\GL_n/P_B.) If f_k has A-level i_k and B-level j_k, then **m(i,j) = #{k : (i_k, j_k) = (i,j)} ≥ 0**. So the `.toNat` in `pos` is never active, and pos(A,B) = {j_k − i_k}. pos is GL_n(K)-invariant and depends only on dimension data. *Verified:* m ≥ 0 on all 272,158 F₂ pairs (n = 2, 3, 4) and on all Q/F₃/F₅ samples. GL-invariance was checked on 315 random transports.

**T1 (contingency tables).** (m(i,j)) is an ℕ-matrix whose row sums are dim gr_i A and column sums are dim gr_j B. Every such table occurs: given A, choose an adapted basis of A and assign B-levels to it. *Lean:* the model `posL : List (ℕ×ℕ) → List ℤ` formalizes this cell description.

**T2 (antisymmetry, separation).** pos(B,A) = −pos(A,B). pos(A,A) = 0ⁿ. pos(A,B) = 0ⁿ ⇔ A = B. *Proof:* m_{BA}(j,i) = m_{AB}(i,j). If all cells are diagonal, then A_i = span{f_k : i_k ≥ i} = B_i. *Lean:* `pos_antisymm`, `pos_self`, `pos_zero_iff`. *Verified* exhaustively over F₂ and by sampling over Q/F₃/F₅.

**T3 (degree).** typeDeg pos(A,B) = Σ_{i,j}(j−i)m(i,j) = c(B) − c(A). *Proof:* Σ_k j_k = Σ_j j·dim gr_j B = Σ_{j≥1} dim B_j. *Lean:* `pos_deg`. *Verified* everywhere.

**Lemma 4.1.** max pos(A,B) = max_{v≠0}(ν_B(v) − ν_A(v)), and min pos(A,B) = min_v(ν_B(v) − ν_A(v)).
*Proof.* Basis vectors f_k attain j_k − i_k. For v = Σ c_k f_k, ν_A(v) = min_{c_k≠0} i_k, attained at some k₀. Then ν_B(v) ≤ j_{k₀}, so ν_B(v) − ν_A(v) ≤ j_{k₀} − i_{k₀}. The min statement is symmetric. ∎

**T4 (composed dilations = leg fusion).** For any three filtrations A, B, C:
 (a) max pos(A,C) ≤ max pos(A,B) + max pos(B,C);
 (b) min pos(A,C) ≥ min pos(A,B) + min pos(B,C);
 (c) deg pos(A,C) = deg pos(A,B) + deg pos(B,C);
 (d) for n ≤ 3: **pos(A,C) ≼ pos(A,B) + pos(B,C)** (full Ky-Fan dominance).
*Proof.* (a) and (b) follow from Lemma 4.1 and ν_C − ν_A = (ν_C − ν_B) + (ν_B − ν_A). (c) is T3. For (d): top-1 is (a), top-n is (c), and top-(n−1) = deg − min, which is subadditive by (b) and (c). For n ≤ 3 these are all the k. ∎ *Lean:* `max_triangle`, `min_triangle`, `top_nminus1`, `dominance_rank3`.
 For **n = 4** the middle inequality (k = 2) is not covered by this argument. It was checked **exhaustively over F₂ with levels ≤ 2**: A runs over the 15 GL₄(F₂)-orbit representatives, which is WLOG by T0, and B, C over all 513 filtrations, giving 3,947,535 triples. Also over F₂ with levels ≤ 1, and by Q/F₃/F₅ sampling. No violation was found. For general n, (d) follows from T5 together with the triangle inequality for the vector-valued distance on the Bruhat–Tits building of GL_n(K((t))) (Kapovich–Leeb–Millson). That is quoted from the literature, not re-proved here.
 *Sharpness.* Equality and strict inequality both occur (F₂ n = 4, L = 2: 78,133 equal, 3,869,402 strict). The naive entrywise sharpening "sorted pos(A,C) ≤ sorted pos(A,B) + sorted pos(B,C) componentwise" is **false**: over F₂, n = 2, there are filtrations with pos(A,B) = (0,1), pos(B,C) = (−1,0), pos(A,C) = (0,0). Lean: `naive_entrywise_fails`.
 *Meaning.* In a ShtukaCondition, A = T(μ/(t₁t₂)), B = T(μ/t₁), C = T(μ) straddle two consecutive legs. When legs a_i < a_{i+1} are moved together (`BandFunction.moveLeg`), the fused type pos(V_{i−1}, V_{i+1}) is ≼ l_i + l_{i+1}, with the same degree. This is the shape of the support bound for Hecke convolution. Checked on all 3-leg chains over F₂ for n = 2, 3, 4 (E4).

**T5 (`pos` = `IsInv` of Rees lattices).** Let O = K⟦t⟧ (an equal-characteristic DVR containing K, as `reesLattice` requires `[Algebra K O]`). Then for all A, B:
 **IsInv(reesLattice A, reesLattice B, pos(A,B))**, and pos(A,B) is the unique multiset with this property.
*Proof.* With the common basis of T0 and dual basis e_k of Kⁿ, the condition ℓ(x) ∈ t^jO for all ℓ ∈ A_j (all j) reads x_k ∈ t^{i_k}O. So reesLattice A = ⊕ O t^{i_k}e_k and reesLattice B = ⊕ O t^{j_k}e_k = ⊕ O t^{j_k−i_k}(t^{i_k}e_k). This is the `IsInv` shape with a = (j_k − i_k). Uniqueness is uniqueness of elementary divisors over a DVR. ∎
*Independent verification.* The verifier does not use a common basis here. It takes a separate adapted basis for each filtration, forms the relative matrix of the two Rees lattices (entries c_{kl}·t^{j_l−i_k}), and computes elementary divisors from determinantal divisors. For a minor with rows R and columns C the valuation is Σ_C j − Σ_R i whenever det(c_{RC}) ≠ 0. The result was compared with the dimension-count `pos`: **150/150 agree** over Q and F₃, n = 2, 3, 4.
*Consequence.* ShtukaCondition leg types are exactly Cartan relative positions of 𝔾_m-fixed points of Gr_{GL_n} over K((t)). This is the precise sense in which they are "modification types at a leg" (Rem. 2.6(b)). It lives in **equal characteristic**, over K⟦t⟧, not over ℤ_p.

## 3. ShtukaCondition: normal form, leg balance, minimal legs

**3.1 Normal form** (re-derived; Door 5 and Door 10B already proved it, including in Lean). Assume `dense`, `compact`, `left_const`, `strictMono`, `modification`. Then T is the step function equal to 0 on (0,a₁], to V_r on (a_r, a_{r+1}], and to 0 on (a_m, ∞), with l_r = pos(V_{r−1}, V_r) and V₀ = V_m = 0.
*Proof sketch.* Let J = (a_r, a_{r+1}] and ν ∈ J. Let ξ\* = inf{ξ : T ≡ T(ν) on (ξ,ν]}, and suppose ξ\* > a_r. By `left_const`, T ≡ T(ξ\*) on some (η, ξ\*]. By density pick t ∈ 𝒯 ∩ (1, min(1+ε, ν/ξ\*)) and set μ = tξ\*. Then μ ∈ (ξ\*, ν] avoids all windows, so T(ξ\*) = T(μ/t) = T(μ) = T(ν). This contradicts minimality. For the end intervals use `compact`. For μ ∈ (a_r, ta_r] the window clause gives pos(T(a_r), T(a_r⁺)) = l_r. ∎
`type_ne` ⇔ V_{r−1} ≠ V_r, by T2.

**3.2 Leg balance.** Σ_r typeDeg l_r = Σ_r (c(V_r) − c(V_{r−1})) = c(0) − c(0) = 0. *Lean:* `telescope`, `leg_balance`. *Verified* on all 3-leg F₂ chains (E3).

**3.3 Minimal configurations (new census).**
* m = 0: T ≡ 0. **m = 1 is impossible**: the only chain is 0 → 0, whose type is 0ⁿ, violating `type_ne` (Lean `no_one_leg`).
* m = 2: V₁ ≠ 0 is arbitrary, l₁ = type(V₁) ≥ 0 and nonzero, and **l₂ = −l₁** (Lean `first_leg_nonneg`, `two_legs`). Every nonnegative nonzero multiset occurs (E2; 5, 9 and 14 types for n = 2, 3, 4 at levels ≤ 2).
* m = 3: **Theorem.** Σ_r |l_r|₁ ≥ 4. For every n ≥ 2 the 3-leg type sequences of weight exactly 4 are exactly these five (padded with zeros):
  `((0,1),(−1,1),(−1,0))`, `((0,1),(0,1),(−2,0))`, `((0,1),(0,1),(−1,−1))`, `((0,2),(−1,0),(−1,0))`, `((1,1),(−1,0),(−1,0))`.
  *Proof.* |l₁|₁ = c(V₁) ≥ 1, |l₃|₁ = c(V₂) ≥ 1, and |l₂|₁ ≥ max(1, |c(V₂) − c(V₁)|). If c(V₁) = c(V₂) then l₂ ≠ 0 has degree 0, so |l₂|₁ ≥ 2. Hence weight ≥ 4. Equality forces {c(V₁), c(V₂)} ⊆ {1, 2}, so types are (0…0,1), (0…0,2) or (0…0,1,1). The cases (1,1), (1,2) and (2,1) give 1, 2 and 2 configurations, each realized by T1. ∎ For n = 1 only 2 occur, because the (1,1) types need n ≥ 2. *Verified* exhaustively over F₂ for n = 2, 3, 4 at levels ≤ 2 (levels ≤ 2 suffice since c ≤ 2); check E5.
* General realizability is "a chain of contingency tables from 0ⁿ back to 0ⁿ" (T1). This is equivalent to the integer-walk criterion of Door 4 and is not re-proved here.

## 4. S1: what `low` + `short` + `unique` determine

**Reading of the field.** `unique` says: for every Y : I → Boxes satisfying `LowLattice Y s` and the `short`-type bound Vec Y (Frob) (θa) at almost all good primes, and every admissible truncation (n,t) (with `I.Modulus n`, t ≤ n), Z(s i)(n i)(t i) and Y i (n i)(t i) are `(W.generic I).Same`. So the invariant it fixes is **the generic-sameness class of the box family s ↦ Z(s) at admissible truncations**, as the unique class meeting the height and shortness constraints. It does **not** fix the trace functional (fixed separately by `tr x = trace x`), Z at any single place or truncation outside the ultrafilter-generic sense, or anything at non-admissible (n,t). It is a characterization axiom. Nothing in `ShtukaOf` derives it from `low` and `short`, and proving such a derivation is exactly the content `RepresentationHasShtuka` asks for.

**Finite-rank abstraction** (the analogues used: height = covolume normalization; short = stability under a generating set G of operators; trace duality = the trace form on the order generated by G):

**Theorem R1 (bounded-index pinning).** Let R = ℤ[G] ⊆ M_n(ℤ) with N·M_n(ℤ) ⊆ R. Every R-stable full lattice L ⊆ ℚⁿ satisfies **c·N·ℤⁿ ⊆ L ⊆ c·ℤⁿ**, where c = content(L). If covol(L) = V is fixed (low height), then c^n·[cℤⁿ : L] = V with [cℤⁿ : L] | Nⁿ, so only finitely many L occur, all at index ≤ Nⁿ from cℤⁿ.
*Proof.* M_n(ℤ)·v = gcd(v)·ℤⁿ, so M_n(ℤ)·L = cℤⁿ. Then cNℤⁿ = N·M_n(ℤ)·L ⊆ R·L ⊆ L. ∎ *Verified* for R = ℤ + N·M₂(ℤ), N = 2, 3, 4, 6, over all HNF lattices of index ≤ 2N²: the content-1 stable lattices number 4, 5, 10, 20, with maximum index N.

**Theorem G (trace-duality pinning; sharp).** Let R be an order in a ℚ-algebra with nondegenerate trace form and R^∨ its trace dual. Every order O ⊇ R satisfies **R ⊆ O ⊆ O^∨ ⊆ R^∨** and [O:R]²·|disc O| = |disc R|. Hence [O:R]² ≤ |disc R|, and O = R is forced iff |disc R| = 1.
*Proof.* Elements of an order are integral, so tr(O·O) ⊆ ℤ, i.e. O ⊆ O^∨. Dualizing R ⊆ O gives O^∨ ⊆ R^∨. The index identity is the discriminant transformation rule. ∎ *Lean:* `index_sq_le`, `unique_of_unit_disc`.
 *Sharp instance (Eichler).* R_N = {[[a,b],[Nc,d]]} = ℤ⟨1, E₁₁, E₁₂, N·E₂₁⟩ has disc −N² and |R_N^∨/R_N| = N². This was checked for N = 2..6 by enumerating every subgroup of R^∨/R and testing closure under multiplication. The orders between R_N and R_N^∨ number 3, 3, 6, 3, 9. The maximum index is exactly N. For prime N there are **exactly two** maximal orders, M₂(ℤ) and its diag(1,N)-conjugate, with **[O₁ : O₁∩O₂] = N**. Both contain the short generators, are integral, and differ. So uniqueness holds only up to index N = √|disc R|, and this bound is attained. *Lean:* `eich_mul`, `eich_one`, `RN_in_both`, `Oprime_not_integral`. For matrix-unit generators (disc M₂(ℤ) = −1) the order is unique (check G6; this is Door 4's case).

**Minimal counterexamples.**
* *Axiom 1 (height) dropped:* n = 1. Every cℤ is stable under every integer operator, and [ℤ : cℤ] = c is unbounded (Lean `drop_height_family`). n = 1 is minimal, since n = 0 is trivial.
* *Axiom 5 (shortness) weakened* to the non-generating set {E₁₁}: n = 2. The lattices bℤ ⊕ (V/b)ℤ (V = 36: 9 of them) all have covolume V and are E₁₁-stable, with [L₁ : L₁∩L_b] = b. The full generator set rejects some of them (Lean `drop_short_family`, `full_short_rejects`). **n = 2 is minimal:** in rank 1, covol(cℤ) = c already pins L, so shortness is vacuous (check R3).

## 5. S2: modifications at legs — what matches and the exact obstruction

**Exact matches** (theorems above): (i) the local type at a leg is a Cartan relative position of lattices (T5). (ii) Degree is conserved, Σ deg l_r = 0 (§3.2). (iii) Fusing colliding legs obeys dominance ≼ l_i + l_{i+1} (T4). (iv) Two filtrations always split simultaneously (T0). So **non-commutativity of two filtrations is not an obstruction**. The first genuinely non-split data appear with three filtrations, which is where T4 becomes strict.

**Theorem S2-Obs.** In every ShtukaCondition the composite of the leg modifications is the **identity** of the fixed K-space D: V_m = V₀ = 0 (§3.1). All T(μ) are K-linear filtrations of one D. The "Frobenius" t acts on the **parameter** μ ∈ ℝ_{>0}, through μ ↦ μ/t with t → 1⁺, and never on coefficients. In Scholze's Def. 2.5 / Rem. 2.6(a) the chain must close with **E_m ≅ F_S^\*E₁** (l.641–649). Degree conservation is blind to this difference: for any twist σ with c(σV₀) = c(V₀), a chain closing at σV₀ has the same Σ deg = 0 (Lean `balance_blind_to_twist`). So no degree-type invariant can certify the bridge. Precisely, the missing data are:
 (a) a **σ-semilinear closing isomorphism** V_m ≅ σ^\*V₀ for a nontrivial Frobenius-type σ. The definition has no slot for it;
 (b) legs as **divisors Γ_i on a curve X_S**. In ShtukaCondition a leg is a real scale a_i ∈ ℝ_{>0}, and there is no global Cartier divisor;
 (c) **mixed characteristic**. By T5 the leg geometry is over K⟦t⟧ ⊇ K with char K = 0, not over ℤ_p or a global ring.
Whether (a)–(c) can be supplied (for instance via the adelic `FramedDatum` g ∈ GL_n(𝔸), Defs.lean l.280–283) is **open**. Nothing here proves or disproves it.

## 6. S3: the real place, quaternionic descent, and 𝒯 ≤ ℝ_{>0}

**S3-a (what 𝒯 sees).** ShtukaCondition's archimedean data are the parameter μ ∈ ℝ_{>0} and the dense subgroup 𝒯 acting by dilation. There is no complex conjugation, no real form and no H in the definition. Any homomorphism χ : W_ℝ → ℝ_{>0} kills j: j² = −1 and (−1)² = 1 give χ(j)⁴ = 1, and ℝ_{>0} is torsion-free (Lean `torsion_free`, in log coordinates). So 𝒯-equivariant data factor through |·| : W_ℝ → ℝ_{>0} and cannot see the sign α² = ±1 that separates D_λ = ℝ from D_λ = H (l.3024–3026, l.3044).

**S3-b (normalization dichotomy; minimal obstruction).** A comparison must send a jet jump j to a slope. Write the twice-slope as s = k·j with k ∈ ℤ (twice-slopes are integers because slopes lie in ½ℤ, l.3009).
 * k even ⇒ every slope is integral, D_λ = ℝ, and **no quaternionic object of Isoc_ℝ is ever reached** (Lean `normalization_even`).
 * k odd ⇒ Alpoge's simple bar (type 1 :: 0^{n−1}, `IsSimple`, l.199–200) has gr₁ ≅ ℂ¹ in an odd grade. It would need an antilinear α with α² = −1 on ℂ¹, which is **impossible**: α(v) = a·v̄ gives a·ā = |a|² ≥ 0 ≠ −1 (Lean `no_quaternionic_line`, `bar_grade_one_dim`, `normalization_odd`). In general α² = −1 on ℂ^d forces d even, because det(A·Ā) = |det A|² ≥ 0 while det(−I_d) = (−1)^d (verified on d = 1..4). d = 2 is realized by j = [[0,−1],[1,0]] (Lean `quaternionic_plane`; 20 solutions in the {−1,0,1}+i{−1,0,1} box).
 So every normalization either misses all half-integral slopes or makes the basic generator of the gln theory non-liftable. Census of liftable types for k odd (levels ≤ 3): 2/4, 5/10, 8/20 and 14/35 for ranks 1–4.

**S3-c (exact functorial comparison on finite-leg filtrations, and its limit).** Fix K ⊆ ℝ and k even (k ≠ 0). The functor G_k(V) = (⊕_j gr_j V ⊗ ℂ in grade kj, α = complex conjugation) sends real jet filtrations of rank n (n = 2, 3 or any n) to Isoc_ℝ, since α² = 1 = (−1)^{kj}. On objects, **the isomorphism class of G_k(T(μ)) is exactly the type pos(0, T(μ))**, and the type is recovered from it. Along a chain, deg of each leg equals the change of the G_k-degree. **G_k forgets relative position.** In rank 2 take A = B = a line and B′ a different line, all of the same type. Then G_k(B) ≅ G_k(B′), but pos(A,B) = (0,0) while pos(A,B′) = (−1,1). So legs are invisible to any construction that factors through gr into the semisimple category Isoc_ℝ. This matches Scholze's own caveat (l.3068–3070) that Isoc_F "sees only … a small part of the picture."

**Minimal closing axiom (Q), conditional.** Add to ShtukaCondition: K ⊆ ℝ, together with antilinear α_j on gr_j T(μ) ⊗ ℂ satisfying α_j² = (−1)^{kj} (k odd) and compatible with every leg modification. Then G_k lands in Isoc_ℝ and reaches both D_λ = ℝ and D_λ = H. (Q) forces odd jumps to occur with even multiplicity, which excludes the bar. (Q) is exactly the datum S3-b shows to be missing. It is **not** claimed that (Q) recovers VB(FF_ℝ), (Spec ℤ)^Weil, or Exp. 9.6.

## 7. Q2.2: tensor complexity — honest scope

Neither `mit_gln_full_text.txt` nor the two Lean sources used contain an arithmetic tensor-complexity lower bound. The only tensor ingredient visible is the box tensor `V.tensor W s (W.β R) n t` in `ShtukaTheory.shtuka` (Challenge.lean l.28282–28283), plus the module names "GaussianModel" on the MIT page. The bare operator inequality actually present in `ShtukaOf` is the `algebra` field: **Vec x a ∧ Vec y b ⇒ Vec (x·y) (a+b)**, i.e. additive levels under products, with Vec characterized by trace duality. Its finite form is: for integer matrices with the row-sum operator norm, ‖XY‖ ≤ ‖X‖·‖Y‖, and ‖X⊗Y‖ = ‖X‖·‖Y‖ **exactly** (180 random cases). This is sharp (J = all-ones 2×2: ‖J²‖ = ‖J‖² = 4). The naive sharpening ‖XY‖ ≤ max(‖X‖,‖Y‖), i.e. levels max(a,b) instead of a+b, is **false** (J: 4 > 2). This is a small true statement, **not** the tensor-complexity bound the brief asked for. That bound could not be located in the provided sources.

## 8. Verification receipts

**Python** (`verify_shtuka_bedrock.py`; imports `sys`, `fractions`, `itertools`, `math`; AST: 0 `assert`, 0 float literals). See `R4.txt` for the exact counts and SHA-256. All three modes `-I -B`, `-I -O -B` and `-I -B -W error` exit 0 with byte-identical stdout and 0 stderr bytes. Full output: `verify_stdout.txt`. Highlights: 272,158 F₂ pos pairs; 3,947,535 + 22,445 + 43,560 + 864 = 4,014,404 F₂ triples (n = 4 L = 2, n = 4 L = 1, n = 3, n = 2); 315 Q/F₃/F₅ samples; 150 independent Rees comparisons; complete order enumeration for N = 2..6. **36/36 adversarial mutations rejected.** They cover the sign, swapped indices, the c-offset, the toNat clamp, dominance reversal, Rees shifts, one-leg and duplicated-leg chains, stability and disc constants, the quaternionic line, normalization, tensor sharpening, and source-audit facts.

**Lean** (`ShtukaJugendtraumBedrock.lean`, `import Init` only, 34 theorems, 0 proof holes, 0 custom axioms). The build ran under `flock ~/.cache/aletheia-pools/lean.lock` + `systemd-run --user --scope -p MemoryMax=8G`: `lake build` exit 0; strict re-elaboration `lake env lean -DwarningAsError=true` exit 0; `lake env leanchecker --fresh ShtukaJugendtraumBedrock` exit 0. Axiom audit (`Audit.lean`): every theorem uses a subset of {propext, Classical.choice, Quot.sound}, and 8 use none. `Classical.choice` enters through `omega`/`simp`. Details are in `lean_receipt.txt`.

What Lean certifies: the contingency-table model (T1–T3), telescoping and leg balance, twist-blindness, the abstract triangle and n ≤ 3 dominance arithmetic, Eichler closure and embedding, the index/disc arithmetic, the counterexample families, and the S3 parity/normalization/torsion facts. **Not** in Lean: T0 (common splitting over a field), Lemma 4.1, T5, and the ShtukaCondition normal form (that one is in Door 10B's Lean). These are proved on paper here and checked by the verifier.

## 9. Novelty relative to prior local work

Already established elsewhere and only re-derived here: the normal form/chain equivalence, conservation, m ≥ 0, antisymmetry and the two-leg law (Door 5, Door 10B); the integer-walk feasibility of leg lists (Door 4); rigidity from four matrix units (Door 4); Kramers parity J² = −1 on odd grade (Door 6, as cited in Door 24). Doors 34 and 50 treat `ShtukaOf` integral comparison and Sym/Γ functoriality, and do not overlap.

**New here:**
* T4: the triangle/dominance law with the n ≤ 3 proof, the n = 4 exhaustive check, and refutation of the naive sharpening;
* T5: `pos` = `IsInv`∘`reesLattice`, an internal bridge between two definitions of the same gln file, independently verified;
* the exact weight-4 census of 3-leg configurations for all n;
* the precise reading of `unique` as a field;
* R1 and G with the sharp Eichler bound (two maximal orders at index N) and minimality of the counterexamples;
* S2-Obs with twist-blindness;
* the S3 normalization dichotomy (bar non-liftable versus no quaternionic slopes);
* the fact that the gr-functor forgets legs;
* closing axiom (Q).

## 10. Scope limits (honest)

* No equivalence, functor or implication between `ShtukaCondition`/`ShtukaOf` and Scholze's (Spec ℤ)^Weil-shtukas is claimed. Scholze gives no definition of the latter in the text (l.3064: no direct description over number fields), so a theorem comparing the two cannot even be stated yet. Every bridge statement above is either an exact theorem about one side, or an obstruction naming a datum that is absent.
* The S1 results concern a **finite-rank abstraction** (lattices, orders, covolume) and not the ultrafilter/heighted-place objects `LowLattice`, `Vec` and `Same`, whose definitions were not unfolded here.
* T4(d) for n ≥ 5 rests on a cited building-theoretic inequality. The n = 4 middle case is verified only over F₂ (exhaustively) and by sampling over Q/F₃/F₅.
* The F_p computations model the CharZero statements only through field-independence (T0–T3 and T5 are field-independent; the Q runs are the char-0 instances).
* The tensor-complexity request (Q2.2) could not be met from the sources (§7).
