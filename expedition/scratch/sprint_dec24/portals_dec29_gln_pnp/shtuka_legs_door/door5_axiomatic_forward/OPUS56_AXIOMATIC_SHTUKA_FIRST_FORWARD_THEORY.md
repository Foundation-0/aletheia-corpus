# Forward theory from `(ShtukaCondition, ShtukaOf)` taken as axioms (LPI-425)

**Scope.** Pure mathematics and Lean 4 only (`--scope pure-lean`). There is no ML content.
**Date.** 2026-12-29.
**Directive.** Take the two definitions as axioms and work forward. Do not try to prove that they exist.

## Sources read verbatim for this report

| Source | What was used |
|---|---|
| `raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean` (= `constantterm/gln@9924a35`, `Results/Clauses/Shtukas/Defs.lean`) | `JetFiltration` (l.14), `d`/`m`/`pos` (l.60–68), `BandFunction`, `legs`, `type`, `rk`, `moveLeg`, `IsBars`, and `ShtukaCondition` (l.221–235) |
| `raw_shtuka_src/Motives_Statement_RepresentationHasShtuka.lean` (= Challenge l.28650–28690) | `GoodPrime`, `FrobAt`, `AtPrimes`, `ShtukaOf`, `RepresentationHasShtuka` |
| `scholze_jugendtraum/Challenge.lean` | `Index`, `SizeLE`, `HasSize` (l.27732–27759); `Fibre` (28088); `Fibre.Same` (28118); `Bdd` (28144); `Vec` (28149); `IsLattice` (28152); `generic`/`fibre` (28167/28169); `HeightLE`/`Low`/`LowLattice` (28182–28189); `SmallTrace` (27550); `ZerosArePoints₂.quaternions` (19011) |
| `raw_shtuka_src/Motives_Shtuka_Defs.lean` | `Core`, `Facts`, `IsShtuka`, `ZFacts`, `Changes` (`map`/`restrict`/`project`/`product`), `HasShtukas` |
| `raw_shtuka_src/Motives_RepresentationHasShtuka.lean` | proof of `theoremD`: where `ss` (semisimplicity) enters, and the uses of `generic_finer`, `nearly_isLattice` and `Bdd.comp` |
| `scholze_jugendtraum/Jugendtraum_fulltext.txt` | Lecture I (pp. 6–15, incl. footnote 6); Defs 3.2–3.6 (pp. 24–26); Lecture VI (pp. 51–55); Lecture VII (pp. 56–59); Lecture VIII (pp. 60–64) |
| `../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt` | abstract, Theorem 1.2, and the proof sketch for exceptional groups (fulltext l.1–30, 205–400) |
| `OPUS56_ABSOLUTE_SHTUKA_LEGS_AUDIT.md`, `PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md`, `SHTUKACONDITION_AND_SCHOLZE_MO_REPORT.md`, `SCHOLZE_JUGENDTRAUM_T0_SUMMARY.md` | the layer names S1/S2/S3 and the prior findings that I build on |

## Artifacts produced in this directory

| File | What it is | How to reproduce |
|---|---|---|
| `opus56_forward_checks.py` | 1011 exact-arithmetic checks, groups C1–C10 (sympy rationals/symbols, seeded). sha256 `4bb8160b…` | `uv run --no-project --with sympy python -I opus56_forward_checks.py` → `PASS 1011 checks` (≈15 s) |
| `OPUS56_AxiomaticShtukaTargets.lean` | The gln definitions copied character for character, the Chapter 4 theorems **stated** (`sorry`), and one theorem **proved**: `upperTriangular_no_frobenius_form`. sha256 `9fb0e1fc…` | Typechecked with Lean v4.36.0 + Mathlib (the project `../../../opus56_d4_schureig_lean`): `lake env lean <file>`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the proved theorem and adds `sorryAx` for the stated ones |

There are also parallel files in this directory that I did **not** write: `verify_shtukacondition_moduli.py`, `exact.py` and `astra_door5_axiomatic_forward.log`, produced by a parallel agent. I read the source and saw a PASS line in its log, but **I did not rerun it**. Where I cite it, I say so.

## Truth classes

These follow the prior audit.

| Class | Meaning |
|---|---|
| **T4** | Proved here from the verbatim definitions, or a standard theorem |
| **T3** | True under a reading or a named hypothesis that I state explicitly |
| **T2** | An observation or analogy that depends on definitions I did not read |
| **T1** | A label only, or false |

---

## 0. Answer

1. **Minimal axiom set (Ch. 1).**
   - Five of the seven `ShtukaOf` fields carry independent content: `low`, `value`, `frobenius`, `short` and `unique`.
   - `scale` (Axiom 2) can be derived from `low + short + unique` at all scales, plus one hidden hypothesis **H1** (insensitivity to fibre depth). Lemma 1.2 is the other ingredient; it is proved here from the definitions.
   - The three clauses of `algebra` (Axiom 7) can be derived from `unique` only under hypotheses **H3–H6**: join, tensor and dual closure of `LowLattice`, plus generic-to-local transfer.
   - `unique` can only ever yield statements of the form "Φ(Z) ~gen Z" (the rigidity ⇒ invariance meta-lemma R).
   - Therefore `frobenius` (Axiom 4), which compares Z at the different scales p^j·s with no growth bound on j, and does so in local fibres, is **not** a consequence. It needs a cross-scale input of the `Scaling.TheoremC` kind.
   - `value` (Axiom 3) is also not a consequence. Only its "nearly all places" weakening follows from `low`.
2. **Tannakian (Ch. 2).**
   - Given a tensor height bound (H⊗), uniqueness forces Z(V₁⊗V₂) ~ Z(V₁) ⊠ Z(V₂) restricted to the diagonal image algebra. The repository already **assumes** this as the class field `HasShtukas.changes.product`.
   - Duals Z(V^∨) are **not well-posed** inside `RepresentationHasShtuka` when the weight is positive. `SmallTrace` demands integer traces, but tr ρ^∨(Frob_p) = a_p/p. Only Tate-twisted duals make sense.
   - Tannakian G-shtukas for G₂, F₄, E₆, E₇, E₈ follow formally only from two missing lemmas, **ML-1** (naturality for all G-maps) and **ML-2** (central idempotents have size 0, an analogue of the Künneth standard conjecture).
   - The exceptional groups bring no extra difficulty.
   - None of this closes the number-field exceptional-group gap. Liu (2612.0205) goes from parameter to automorphic form, and no axiom here produces an automorphic form.
   - The leg configuration space of `ShtukaCondition` is contractible, so moving legs produces **no monodromy**, and hence no excursion operators.
3. **Extensions and BSD (Ch. 3).**
   - Theorem 3.1 (Dieudonné): the radical of the trace form on a finite-dimensional algebra in characteristic 0 is its Jacobson radical.
   - Consequently, for any non-semisimple ρ, the trace-duality clause of Axiom 7 makes every nilpotent element a vector of **every** exponent. Under a discreteness hypothesis H-disc, `ShtukaOf(ρ)` is then **unsatisfiable**.
   - For Kummer and Selmer extensions it is worse: **no** functional τ works at all, because the image algebras are not Frobenius algebras. This is proved in Lean for the 2×2 case.
   - The algebraic BSD rank equals dim Ext¹_g(ℚ_ℓ, V_ℓE). That space is carried *entirely* by non-semisimple objects, exactly the ones `ShtukaOf` excludes.
   - Semisimplicity is load-bearing. Selmer, Stark and BSD data are precisely what it removes.
4. **Classification (Ch. 4).**
   - The adversarial conjecture is **PROVED, verbatim**: `ShtukaCondition` ⟺ T is the band function of a chain 0 = P₀, P₁, …, P_m = 0 with pos(P_{i−1}, P_i) = l_i.
   - Corollaries:
     - 𝒯 is a **dummy parameter**: the solution set is the same for every dense subgroup.
     - The positions of the legs are irrelevant; only their order matters.
     - With no legs, the only solution is 0.
     - rk T = −Σ deg(l_i)·log a_i.
     - Non-emptiness is equivalent to the existence of a labelled ℤⁿ_{≥0} excursion.
     - There are continuous moduli: a cross-ratio appears for n = 2, m = 5.
   - `left_const` is load-bearing when n ≥ 2 (there is an explicit counterexample) and redundant when n = 1.
   - Generalizations:
     - With r ≥ 2 parameters and constant types, there are **no solutions at all**. The repaired version is classified by compactly supported cellular cocycles, and in it the condition Σ deg = 0 is exactly the obstruction class in H¹_c(ℝ).
     - The idelic version collapses to the 1-D one: the Ẑ^× direction is forced to be constant.
5. **Non-arithmetic models (Ch. 5).**
   - **Model I** (ℤ_ℓ-orders and the Bruhat–Tits building) is an *exact* model of the stripped axioms. In it, uniqueness holds ⟺ A_ρ is semisimple, Axiom 6 is Schur's lemma / uniqueness of stable lattices, and Axiom 7 picks out the self-dual (maximal) orders.
   - **Model II** (Oseledets) is exact for the encoding and an analogy for Axioms 5 and 6. Correction to the brief: *dilation* is rescaling of the cocycle, and *time* is Frobenius transport.
   - **Model III** (operator algebras): the rank layer is exact; the abelian measure algebra and ⊕ II₁ give models of `TensorPowers`.
   - **"Frobenius = Tomita–Takesaki σ_t on a II₁ factor" is FALSE.** The trace's modular group is trivial, and every automorphism of a II₁ factor preserves τ. The correct object is the trace-scaling flow on a II_∞ core, the Takesaki dual of a III₁ modular flow.
   - Bruhat–Tits ↔ II₁ is a surface analogy only.
6. **Top 3 forward theorems (Ch. 6):**
   1. the classification theorem with its G-version;
   2. "trace duality forces semisimplicity" together with Ext-blindness;
   3. rigidity ⇒ equivariance, with consistency and independence of the axioms through Model I.
7. **Scholze ↔ Alpöge (Ch. 7).**
   - Genuine shadows:
     - S1 Axiom 4 has exactly the (F × p)^ℤ coupling of Scholze's T^Weil_S = (T_S × ℝ_{>0})/(F_S × q)^ℤ.
     - S3 legs are the ℝ_{>0}-coordinates of Scholze's legs in ^W X.
     - The S3 type `pos` is the 𝔾_m-fixed affine-Grassmannian relative position.
   - Irreconcilable obstructions:
     - S3 keeps **only** the ℝ_{>0}-direction, which Scholze notes is the direction in which the cohomology is *constant* (p. 25).
     - S1's trace self-duality has no twist, no shift and forces semisimplicity. Cartier duality has a nontrivial dualizing twist (ℤ_p(1), or O(−1) on the twistor-ℙ¹) and is non-semisimple.
     - Real ranks are not integer ranks, so there is no rank-preserving functor to VB(FF_ℝ).
     - Gestalten have no counterpart.
   - One curiosity (T2): the D_{1/2} = ℍ of Theorem 9.5 matches the quaternionic J (J² = −1) in `ZerosArePoints₂.quaternions`.

---

## 1. Minimal axiomatic distillation

### 1.1 The seven fields, as stated in Lean

`ShtukaOf W ρ θ tr Z I s` (Challenge l.28665) has these fields. Throughout, φ_{ω,s} := `W.fibre I ω s`. **Note that the depth of the local fibre is the scale s itself.**

| # | Field | Content |
|---|---|---|
| A1 | `low` | `W.LowLattice (Z ∘ s) s` |
| A2 | `scale m n t` | `HasSize m 0 → Modulus n → t ≤ n → (W.generic I).Same (Z (m·s) n t) (Z s n t)` |
| A3 | `value ω F Δ` | `FrobAt ω F → (W.fibre I ω Δ).IsLattice (Z ∘ s)`, for **every** depth Δ |
| A4 | `frobenius ω F j` | with s′ = p^j·s: Bdd_{φ_{ω,s}}(Z∘s′, Z∘s, conj F^j, 0) and its inverse. **No growth bound on j** |
| A5 | `short` | `AtPrimes … (φ_{ω,s}).Vec (Z∘s) ρ(F) (θ·a)` |
| A6 | `unique Y` | `LowLattice Y s → AtPrimes(… Vec Y ρ(F) (θa)) → ∀ n t, Modulus n → t ≤ n → generic.Same (Z s n t) (Y n t)` |
| A7 | `algebra` | in φ_{ω,s}, at nearly all good places: (i) `Vec Z 1 0`; (ii) `Vec Z x a → Vec Z y b → Vec Z (xy) (a+b)`; (iii) `Vec Z x a ↔ Bdd Z β (z ↦ tr(z·x)) a` |

**Definitions from Challenge.lean that the deductions below depend on:**
- `HasSize m 0`: m > 0 eventually, and log m / U → 0.
- `Low y s := ∀ m, HasSize m 0 → HeightLE y (s/m)`.
- `HeightLE y H := ∃ z, generic.Same y z ∧ ∀ᶠ i, height(z i) ≤ H_i √U_i`.
- `Same y z := ∀ ε>0, ∀ᶠ c→0⁺, ∀ᶠ i, dist(red_c y_i, red_c z_i) ≤ ε√U_i`.
- `fibre ω Δ` has `red c i = W.red (ω i) (c·Δ i)`.
- `Bdd Y Y′ f a := ∀ n t t′ …, SizeLE(ℓ^t/ℓ^{t′}) (−a) → Mor(Y n t, Y′ n t′, f)`.
- `Vec Y x a := Bdd β Y (1 ↦ x) a`.

### 1.2 The stripped interface `AxiomaticShtukaSystem`

Fix an index I, a scale s, the ambient algebra A = `Spanned ρ`, and the class 𝔅 of box families.

> 𝒞_s := { Y ∈ 𝔅 : `LowLattice Y s` ∧ `Short_{s,θ}(Y)` }, where `Short_{s,θ}(Y)` is the A5 predicate with Y in place of Z∘s.
>
> **Core axioms:** (A1 ∧ A5) Z∘s ∈ 𝒞_s; and (A6) ∀ Y ∈ 𝒞_s, Y ~ Z∘s. Here ~ is `generic.Same` at every admissible (n, t).

**Lemma R (rigidity ⇒ invariance; T4).** Let Φ : 𝔅 → 𝔅 map 𝒞_s into 𝒞_s. Then Φ(Z∘s) ~ Z∘s.
*Proof.* Φ(Z∘s) ∈ 𝒞_s, so A6 applies. ∎

**Corollary (the reach of A6; T4).** Any consequence of A6 has the form "some transform of Z is generically `Same` as Z". To reach a *local-fibre* statement, a *cross-scale* statement, or a statement *at a fixed exponent*, a further principle is needed.

### 1.3 Two facts proved from the definitions

**Lemma 1.1 (`Same` is an equivalence relation; T4).**
- Symmetry: `dist` is symmetric.
- Transitivity: apply the triangle inequality with ε/2 each, and intersect two `∀ᶠ` filters.
∎

**Lemma 1.2 (low height is invariant under subexponential rescaling; T4).** If `HasSize m 0`, then `Low y s ⟺ Low y (m·s)`.

*Proof.*
1. Assume `Low y (m s)`, and let m″ satisfy `HasSize m″ 0`.
2. Then m·m″ also satisfies `HasSize · 0`:
   - it is positive eventually;
   - log(m m″)/U = log m/U + log m″/U → 0.
3. `Low y (ms)` applied to m′ = m m″ gives `HeightLE y (ms/(m m″))`.
4. That is `HeightLE y (s/m″)`, because m_i ≠ 0 eventually and `HeightLE` depends on H only 𝒰-eventually.
5. The converse is the same argument with 1/m, which also satisfies `HasSize · 0`.
∎

### 1.4 Which axioms are redundant: deduction or obstruction, and the exact hidden hypotheses

**Hidden hypotheses.** I did not read the definitions behind these, so each is stated explicitly.

| Name | Hypothesis | Status |
|---|---|---|
| **H1** | Fibre-depth insensitivity. If `HasSize m 0`, then `(W.fibre I ω (m·s)).Vec Y x b → (W.fibre I ω s).Vec Y x b` | Plausible via `Fibre.antitone`/`antitone_meet` (monotone in c·Δ). **Not** formal: m may be unbounded, so c ↦ c·m_i is not a reparametrisation of 𝓝[>]0 |
| **H2** | Galois-translation stability. For g ∈ G_K, conj_{ρ(g)} preserves `LowLattice`, and it carries the places and exceptional sets of A5 at ω to those at g·ω, with the same sizes | Plausible from `law` (Haar-distributed anchors) |
| **H3** | Join closure. There is a join Y ⊔ X on boxes such that `LowLattice` is closed under ⊔ with low lattices (via `ht_submod`: ht(X⊔Y) ≤ ht X + ht Y, a factor 2 absorbed by `HasSize m 0`), and `Vec` is monotone in the target | **Doubtful in strong form** (§1.5): `IsLattice` contains quadratic identities (`Box.opp`, `State.cancel`) |
| **H4** | Generic-to-local transfer. A generic `Bdd` implies `Bdd` in φ_{ω,s} for nearly all ω | Used in the proof of `theoremD` as `(W.generic_finer _).bdd` (T3: name seen in a proof, statement not read) |
| **H5** | Tensor closure. Y, Y′ low ⇒ the image of Y⊗Y′ under multiplication is low at scale s | Not read |
| **H6** | Dual closure. Y ∈ 𝒞_s ⇒ Y^∨ := {z : tr(z·Y) ⊆ β, bounded} ∈ 𝒞_s, and `Vec Y x b ⟺ Bdd Y β (tr(·x)) b` holds for Y = Y^∨ | **Requires tr to be nondegenerate** (Ch. 3) |

**Deduction table.**

| Axiom | Can it be derived from A1, A5, A6? | Proof, or the exact obstruction | Class |
|---|---|---|---|
| A2 `scale` | **YES**, from A1, A5, A6 at scales s **and** m·s, plus H1 | Put Y := Z∘(m s). `LowLattice Y s` follows from the instance at m·s by Lemma 1.2 (the `IsLattice` part does not depend on scale). `Short_{s,θ}(Y)` follows from the instance at m·s by H1. A6 at s then gives `Same (Z s) (Z (ms))`, and Lemma 1.1 makes it symmetric. **Inside a single (I, s) instance this is not derivable**: the derivation uses the quantifier ∀ s of `RepresentationHasShtuka` | T3 (H1) |
| A3 `value` | **NO** | A6 concludes only generic `Same`. A3 asserts `IsLattice` in the local fibre at *every* FrobAt place and *every* depth Δ, including Δ ≤ 0. The derivable weakening A3⁻ (nearly all ω, Δ/s negligible) follows from A1 through the library lemma `nearly_isLattice`, which is applied to `z.low` in `theoremD` | T4 for the obstruction; T3 for A3⁻ |
| A4 `frobenius` | **NO**, even with conjugation invariance (H2) | (i) Lemma R with Φ = conj_{ρ(g)} gives only conj_g(Z∘s) ~ Z∘s, which is Galois equivariance *at a fixed scale*. (ii) A4 compares Z∘(p^j s) with Z∘s, where p^j has **no** growth bound. So p^j fails `HasSize · 0`, and the two lie in *different* uniqueness classes 𝒞_{p^j s} and 𝒞_s. No single instance of A6 relates them. (iii) A4 is a local-fibre `Bdd` at exponent 0, whereas A6 gives generic `Same`. The missing input is the cross-scale local statement, which is the content of the separately stated `Scaling.TheoremC` (reduction at ω of the scale-p·s object, twisted by frob ω⁻¹, equals the scale-s one) | T4 (obstruction) |
| A7(i) unit | YES under H3 + H4 | Y := Z ⊔ β·1 is low (H3) and short (target monotonicity), so Y ~ Z. Then generically 1 ∈₀ Z, and in nearly all local fibres by H4 | T2 |
| A7(ii) multiplicativity | YES under H5 + H4 + `Bdd.comp` | Z·Z ∈ 𝒞_s by H5 (shortness is inherited through 1 ∈ Z), so Z·Z ~ Z, i.e. multiplication is `Bdd` at exponent 0. Composing `Bdd` adds exponents; the proof of `theoremD` uses `.comp … .mono (add_comm ..)`. This gives exponent a+b | T2 |
| A7(iii) trace duality | YES under H6 + H4 | Lemma R with Φ = (·)^∨ gives Z^∨ ~ Z, then transfer by H4. **H6 fails whenever tr is degenerate**, which happens exactly for non-semisimple ρ (Thm 3.1) | T2; the failure mode is T4 |
| A6 | independent of A1, A5 | Model I (§5.1) with a non-semisimple A_ρ satisfies A1 and A5 but not A6 | T4 in Model I |
| A1, A5 | independent existence data | — | T4 |

**Minimal axiom set (answer).**

> `AxiomaticShtukaSystem` := **{A1 `low`, A3 `value`, A4 `frobenius`, A5 `short`, A6 `unique`}**.
> - A2 becomes redundant once H1 holds and the system is posed for all scales.
> - A7 becomes redundant once H3–H6 hold.
> - A7 is **not** redundant in general. In Model I, with A_ρ ⊗ ℚ a non-split division algebra, A1, A5 and A6 hold but A7 fails at exponent 0 (§5.1, Prop. 5.3).
>
> The PI's slogan "1 + 5 ⇒ 6 characterises the object" is correct as a uniqueness statement. "Transport, multiplicativity and duality are additional properties of the uniquely characterised object" is correct, but only multiplicativity and duality are *consequences* of uniqueness, and only under H3–H6. Transport (A4) is genuinely additional data.

### 1.5 An adversarial dichotomy

**Proposition 1.3 (T2).** Suppose H3 holds in the strong form: `LowLattice` is closed under binary joins of *arbitrary* low lattices, and `Short` is upward closed. Then A6 forces Z∘s to be the generic **maximum** of all low lattices.
- For any low X, X ⊔ Z ∈ 𝒞_s, hence X ⊔ Z ~ Z.
- Then Z depends on ρ only through the ambient module `Spanned ρ` and s, and A5 becomes a property of ρ alone.

So either (a) strong join closure fails in W, or (b) Z is a canonical "maximal low lattice" that does not depend on Frobenius data.

My expectation is (a). `IsLattice.box` requires `Box`, whose field `opp` is the quadratic identity pairing(Y,Y) + 2·pairing(Y,Λ) + pairing(Λ,Λ) = 0 (Challenge l.28140; `State.cancel` is l.28135), and a join need not preserve it.

**Falsifiable target for Neon:** decide whether `Box` is preserved by the flag join.

---

## 2. Forward Theorem 1: Tannakian structure and reductive G-shtukas

### 2.1 What `ShtukaOf` is attached to

Z lives in `W.Boxes ℤ_ℓ (Spanned ρ)`, where `Spanned ρ` = A_ρ = ℤ_ℓ[ρ(G_K)] ⊂ End(V). It lives in the **image algebra**, not in V. So the Tannakian question must be asked about ρ ↦ (A_ρ, Z_ρ).

**Proposition 2.0 (T4).** Putting the structure on A_ρ rather than V is what makes uniqueness possible for reducible semisimple ρ.
- On V, the stable lattices of ρ = ρ₁ ⊕ ρ₂ include Λ₁ ⊕ ℓ^kΛ₂ for every k ∈ ℤ, an unbounded family. For *any* reducible ρ with a stable subspace W, the family (Λ ∩ W) + ℓ^kΛ is unbounded.
- Meanwhile End(Λ₁ ⊕ ℓ^kΛ₂) ∩ A_ρ is **independent of k**, because A_ρ is block diagonal.

### 2.2 Tensor products

**Theorem 2.1 (⊗-compatibility from uniqueness; T3, under H⊗).** Let ρ₁ and ρ₂ satisfy the hypotheses of `RepresentationHasShtuka` with exponents θ₁ and θ₂.
1. **Hypotheses pass to the tensor product (T4).** ρ₁₂ := ρ₁ ⊗ ρ₂ satisfies them with θ₁ + θ₂:
   - Traces are multiplicative: |tr ρ₁₂(F_u)| ≤ C₁C₂·N(u)^{θ₁+θ₂}, and the trace is in ℤ.
   - The tensor product of semisimple representations is semisimple in characteristic 0 (Chevalley).
   - Continuity and almost-everywhere unramifiedness are preserved.
2. **The image algebra (T4).** A₁₂ ⊆ A₁ ⊗ A₂ is the image of ℤ_ℓ[G] under g ↦ ρ₁(g) ⊗ ρ₂(g). This is the "diagonal".
3. **The hypothesis.** Assume **H⊗**: (Z₁ ⊠ Z₂)|_{A₁₂} is a `LowLattice` at scale s, and `Bdd`-exponents add under ⊠.
4. **Conclusion.** Then ρ₁₂(F) = ρ₁(F) ⊗ ρ₂(F) has size θ₁a + θ₂a in it, so it lies in 𝒞_s(ρ₁₂). A6 for ρ₁₂ gives
   > **Z(V₁ ⊗ V₂) ~gen (Z(V₁) ⊠ Z(V₂))|_{A₁₂}.**

**Repository status (T4, read verbatim).** `HeightedPlaceSystem.HasShtukas.changes : Changes W` contains the field `product`. It gives `Bdd (tensor W V s Y) (tensor W V₁ s (tensor W V₂ s Y)) assoc 0` and its inverse whenever ρ(g) = ρ₁(g) ⊗ ρ₂(g) and tr = tr₁·tr₂.

So ⊗-compatibility is **assumed as a class axiom on W** (presumably discharged by the constructed instance, which I did not read). It is not derived from `unique`. `Changes.map` (functoriality along O → O′ with a trace identity up to an integer factor m), `Changes.restrict` and `Changes.project` complete a functoriality API.

### 2.3 Duals: ill-posed without a twist

**Proposition 2.2 (T4).**
1. A_{ρ^∨} = A_ρ^T ≅ A_ρ^{op}.
2. If ρ is pure of weight w ≥ 1 with integer traces, ρ^∨ generally **fails** the trace hypothesis of `RepresentationHasShtuka`. That hypothesis is `SmallTrace (ρ σ) r := ∃ a : ℤ, trace = a ∧ |a| ≤ r` (Challenge l.27550).
3. Example: for V = V_ℓ(E), tr ρ^∨(F_p) = a_p/p ∉ ℤ when p ∤ a_p.
4. So "Z(V^∨) ~ Z(V)^∨" is not well-posed. The correct statement is twisted: Z(V^∨(w)) versus Z(V)^T ⊠ Z(ℚ_ℓ(w)). For E it is untwisted through the Weil pairing V_ℓ(E)^∨(1) ≅ V_ℓ(E).
5. This **reduces to ⊗-compatibility plus the transpose**.

Axiom A7(iii) is a *different* duality: an internal self-duality of A_ρ under the trace form. Ch. 3 and Ch. 7 come back to it.

### 2.4 Symmetric and exterior powers (T3)

- Sym^k and ∧^k are summands of V^{⊗k}, cut out by e = (1/k!)Σ(±)σ.
- e is ℓ-integral iff ℓ > k. Otherwise the index is bounded by ℓ^{v_ℓ(k!)}.
- That constant is absorbed by `Bdd` at exponent 0: by `IsLattice.smul`, integers of size 0 are `Bdd` at 0.
- The projection A_{V^{⊗k}} → A_{Sym^k V} is an algebra map with a trace identity up to an integer factor, which is exactly the shape of `Changes.map`.

### 2.5 Reductive G, including G₂, F₄, E₆, E₇, E₈

**Definition.** For ρ : G_K → G(ℚ_ℓ), a *G-ShtukaOf* is the family (Z_{r∘ρ})_{r ∈ Rep G}.

**Theorem 2.3 (formal Tannakian closure; conditional).** Assume:
- ⊗ (Thm 2.1);
- functoriality (`Changes.map`/`restrict`);
- duality with twist (Prop. 2.2);
- **H-int**: the characters of r(ρ(F)) are integers for the representations r used;
- **ML-1 (naturality).** Every G-equivariant map r₁ → r₂ induces a box morphism of exponent 0 between Z_{r₁∘ρ} and Z_{r₂∘ρ}, including maps between multiplicity spaces, which are *not* algebra maps of the image algebras;
- **ML-2 (idempotents).** Central idempotents of A_{r∘ρ} ⊗ ℚ_ℓ are vectors of exponent 0 in Z_{r∘ρ}.

Then r ↦ Z_{r∘ρ} is a ⊗-functor. By Chevalley's theorem, G is the stabiliser in GL(V) of finitely many tensors t_α ∈ ⊕ V^{⊗a} ⊗ V^{∨⊗b}, so the G-structure is recovered as the stabiliser of the Galois-invariant tensors t_α inside Z. For G₂ ⊂ GL₇ this is a single 3-form.

**Status of the two missing lemmas.**
- ML-2 is the S1 analogue of **algebraicity of Künneth projectors (Standard Conjecture C)**. Through Peter–Weyl and Chebotarev, e_χ = dim χ ∫ χ̄(g)ρ(g)dg is a limit of Frobenius averages, which is the mechanism of the repository's `spread`/`average`. But each ρ(F) has size θ·log p, which is not 0, so ML-2 does **not** follow from A5. **Open.**
- **Exceptional groups add no difficulty beyond ML-1 and ML-2**, because Chevalley's theorem is uniform. Automatic facts (T4):
  - r∘ρ is semisimple for all r ⟺ the Zariski closure of ρ(G_K) is reductive (characteristic 0);
  - the trace bounds pass to r∘ρ with θ_r = θ · (the largest |weight| of r).

> **Answer to the question as posed.** "Does A6 automatically force ⊗, duals, Sym/∧ and hence Tannakian G-shtukas?"
> - ⊗: **yes, modulo H⊗**, and the repository assumes it anyway as `changes.product`.
> - Duals: **no**. They are ill-posed without a Tate twist.
> - Sym and ∧: **yes, up to bounded index**.
> - Tannakian G-shtukas: **not without ML-1 and ML-2**.

### 2.6 Comparison with Liu, arXiv 2612.0205 §10–12

**What Liu proves.** Verbatim from the abstract: *"what we prove is reciprocity for all quasi-split reductive groups in all characteristics: Any semisimple Langlands parameter corresponds to an automorphic representation."*
- This is **parameter ⇒ automorphic** over function fields.
- For exceptional groups and triality D₄, the proof (fulltext l.310–381) goes as follows:
  - lift to characteristic 0;
  - take a Hecke eigensheaf;
  - specialise;
  - control f_F by the Whittaker coefficient (Thm 12.9);
  - kill the defect complex by a Chern class of the adjoint bundle with several Hecke modifications "moving to one general point x₀" (Thm 10.13, Lemma 10.12).

**What the axioms supply instead.** Axiomatic G-`ShtukaOf` goes *parameter ⇒ lattice family Z in A_ρ*. That is the same direction as Liu, but it produces **no function on G(K)\G(𝔸_K)** and carries no Hecke action.

To close number-field reciprocity one would need **ML-Aut**: a functor from (G-)`ShtukaOf` data to automorphic functions on which Hecke or excursion operators act through ρ.

**What the S3 layer has and lacks.**
- It has the correct *shape* for Bun_n: `FramedDatumOrbit` = GL_n(ℚ)\(GL_n(𝔸) × BandFunction)/K.
- It lacks:
  - cohomology;
  - eigensheaves;
  - Whittaker coefficients;
  - Chern classes;
  - fusion of legs. `CanMove` forbids crossing, and `strictMono` forbids coincidence.

**Theorem 2.4 (no monodromy from moving legs; T4).**
1. The ordered leg configurations {0 < a₁ < ⋯ < a_m} ⊂ ℝ^m_{>0} form, in log coordinates, an open convex cone. So the space is contractible and π₁ = 1.
2. By Cor. 4.4, the solution set is canonically independent of the positions of the legs.
3. In V. Lafforgue's theory, excursion operators come from π₁((X∖N)^m) acting through partial Frobenius. Here that group is trivial.
4. **Hence moving legs in `ShtukaCondition` cannot produce any Galois action.**

> **Verdict for §2.6.** Axiomatic G-`ShtukaOf` + `ShtukaCondition` moving legs does **not** close the number-field exceptional-group gap. The objects contain no automorphic side and no monodromy. The verdict **`VOCABULARY_ONLY_NO_BRIDGE`** (prior audit) is confirmed, and Thm 4.6 extends it to G. The one exact local dictionary entry, relative position = affine Grassmannian type, persists for every reductive G.

---

## 3. Forward Theorem 2: extensions, Selmer groups, BSD and Stark

### 3.1 Semisimplicity is exactly non-degeneracy of the trace form

**Theorem 3.1 (Dieudonné; T4).** Let A be a finite-dimensional algebra over a field of characteristic 0 acting faithfully on V. Then rad(⟨x,y⟩ = tr_V(xy)) = J(A).

*Proof.*
1. **rad ⊆ J.** If tr(xy) = 0 for all y, then tr(x^k) = 0 for all k ≥ 1, so x is nilpotent (characteristic 0, Newton identities).
2. rad is a two-sided ideal: tr(x·yz) = 0, and tr(yx·z) = tr(x·zy) = 0. So rad is a nil ideal, hence rad ⊆ J.
3. **J ⊆ rad.** If x ∈ J, then xy ∈ J is nilpotent, so tr(xy) = 0.
∎

Moreover, A ⊗ ℚ_ℓ = ℚ_ℓ[ρ(G)] is semisimple ⟺ ρ is semisimple. A faithful semisimple module forces J = 0, and conversely a semisimple algebra has only semisimple modules.

**Corollary 3.2 (A7(iii) collapses on the radical; T4 from the definitions).** Let ρ be non-semisimple and tr = trace (as `RepresentationHasShtuka` requires). Let x ∈ J(A_ρ ⊗ ℚ) ∩ A_ρ be nonzero; such x exist after multiplying by a power of ℓ.
- The map z ↦ tr(z·x) is **identically zero**.
- The zero map is `Bdd` at every exponent: `Mor` with `shear 0 = id` is `Same` of a box with itself.
- So A7(iii) asserts `Vec (Z∘s) x b` **for every b ∈ ℝ**, in every good fibre.

**Hidden hypothesis H-disc** ("a fibre lattice has no nonzero vector of arbitrarily negative exponent").
- For b ≪ 0, `Bdd` requires `Mor(β_t, Y_{t′})` for *all* t, t′ ≤ n.
- This should contradict `IsLattice` once n > v_ℓ(x).
- **Not proved: it depends on the definition of `Flag`.**

**Corollary 3.3 (T3, under H-disc).** For every non-semisimple ρ, `ShtukaOf(ρ)` with tr = trace is unsatisfiable, because A3 and A7 are incompatible. **The hypothesis `ρ.IsSemisimpleRepresentation` in `RepresentationHasShtuka` is necessary.** It is also used in the proof (`theoremD` passes `ss` into `E.small _ I ss`).

### 3.2 Kummer and Selmer extensions: no functional τ works

**Theorem 3.4 (T4; Lean-proved for the 2×2 case).** Let B = {y ∈ M₂(K) : y₁₀ = 0}. For **every** linear τ : M₂(K) → K there is x ∈ B, x ≠ 0, with τ(x·y) = 0 for all y ∈ B.

*Proof.*
- Write α := τ(E₀₁) and γ := τ(E₁₁).
- If α = γ = 0, take x = E₀₁. Otherwise take x = γE₀₁ − αE₁₁.
- For y ∈ B one has x·y = y₁₁·x, so τ(xy) = y₁₁(γα − αγ) = 0.
- Lean: `LPI425.upperTriangular_no_frobenius_form`, axioms `[propext, Classical.choice, Quot.sound]`.
∎

**Kummer extension.** For a ∈ K^× not torsion, the Kummer extension E_a of the 1-motive [ℤ → 𝔾_m] is 0 → ℚ_ℓ(1) → E_a → ℚ_ℓ → 0, with ρ(g) = [[χ(g), c(g)], [0, 1]].
- It is geometric and unramified outside ℓ·supp(a).
- tr ρ(F_v) = N v + 1 ∈ ℤ, with θ = 1.
- **The only hypothesis of `RepresentationHasShtuka` that it fails is semisimplicity.**
- Its image algebra is all of B. Check C7.kummer_dim3 confirms this with random χ and c.
- So by Theorem 3.4, A7(iii) is degenerate **for every τ, not only the trace**.

The brief's direction 0 → ℚ_ℓ → E → ℚ_ℓ(1) → 0 corresponds to H¹(K, ℚ_ℓ(−1)). Its geometric part is expected to vanish for weight reasons, so the arithmetically meaningful Kummer direction is the one above.

**Selmer extension.** For P ∈ E(K) non-torsion, 0 → V_ℓE → E_P → ℚ_ℓ → 0.
- Assume V_ℓE is irreducible with End = M₂ (non-CM, Serre).
- Then the image algebra is the parabolic [[M₂, V], [0, ℚ_ℓ]] of dimension 7.
- *Proof.* A ∩ J ≠ 0 since the extension is non-split. It is a left M₂-submodule of the irreducible module V, so it equals J.
- C7.selmer confirms dimension 7, and that det(λ(e_ie_j)) ≡ 0 as a polynomial in λ ∈ ℚ⁷.
- This algebra is Morita-equivalent to the path algebra of A₂, which is hereditary and not self-injective. So it is **not Frobenius** (T4), and no τ gives a non-degenerate pairing.

**Control cases** (checked in C7):
- Semisimple M₂ × ℚ_ℓ: the trace form is non-degenerate.
- Dual numbers {a + bN} (an extension of χ by χ): this algebra *is* Frobenius, via the functional b, but it is trace-degenerate. Here semisimplicity could be weakened to "A_ρ is Frobenius, with τ a Frobenius form". That would require dropping `tr = trace` from `RepresentationHasShtuka`.

### 3.3 Where semisimplicity is load-bearing, and where it can be removed

| Place | Verdict | Reason |
|---|---|---|
| A7(iii) with tr = trace | **Load-bearing** | Thm 3.1 + Cor 3.2 |
| A7(iii) with an arbitrary τ | Load-bearing for Kummer and Selmer | Thm 3.4 (non-Frobenius) |
| A7(iii) | Removable when A_ρ is Frobenius and τ is a Frobenius form | dual-number example |
| A6 (in Model I) | **Load-bearing** | Prop. 5.2: uniqueness ⟺ A_ρ semisimple |
| The `Small` predicate in the proof of `theoremD` | Load-bearing in the proof as written | `E.small _ I ss` (the definition of `Small` was not read) |
| A1, A2, A5 alone | Not obviously load-bearing | No trace form enters. Open |

### 3.4 What `ShtukaOf(V_ℓE)` can and cannot know about BSD

**Proposition 3.5 (dependence on isomorphism class; T3 under H-nat).** H-nat: W's box machinery is natural under ℤ_ℓ-algebra isomorphisms. Then:
- an isomorphism ρ ≅ ρ′ via γ carries A_ρ → A_{ρ′}, ρ(F) ↦ ρ′(F), and tr ↦ tr;
- A6 gives Z_{ρ′} ~ conj_γ Z_ρ;
- so every ~gen-invariant of Z is an invariant of the isomorphism class of ρ.

By Chebotarev and Brauer–Nesbitt, that class is determined by the traces at good primes.

**Corollary 3.6 (informationally complete, mechanistically empty).**
- By Faltings, the traces of V_ℓE determine E up to K-isogeny. So rank E(K), an isogeny invariant, **is determined** by Z_{V_ℓE}.
- But the determination passes through Faltings and is non-constructive. **No axiom yields a formula** for the rank, the regulator or Sha.

**Theorem 3.7 (no structure at ℓ; T4 from the definitions).**
- `FrobAt` requires `GoodPrime`, whose field `rep` says inertia at every place above p acts trivially.
- V_ℓE is ramified at ℓ, so ℓ is never good.
- So **no axiom refers to ρ|_{G_{K_v}} for v | ℓ**.
- The Bloch–Kato condition H¹_f(K_v, V) (crystalline at v | ℓ) can be expressed only by first recovering ρ from Z through traces, i.e. *through ρ*, never through shtuka structure.

**Theorem 3.8 (Selmer lives in Ext; T4, standard).**
1. H¹_f(K, V_ℓE) = H¹_g(K, V_ℓE). At v ∤ ℓ, H¹(K_v, V_ℓE) = 0 because E(K_v)[ℓ^∞] is finite. At v | ℓ, the weights rule out φ-fixed vectors in D_cris(V*(1)).
2. H¹_g(K, V_ℓE) = Ext¹ in geometric representations of ℚ_ℓ by V_ℓE.
3. dim H¹_f = rank E(K) + corank Sha[ℓ^∞].
4. Every nonzero class is a **non-split, non-semisimple** E_c with parabolic image algebra, to which Thm 3.4 applies.
5. Meanwhile E_c^{ss} ≅ V_ℓE ⊕ ℚ_ℓ for every c, so semisimple `ShtukaOf` data cannot distinguish the classes.

The same holds for Stark and Kummer: H¹_f(K, ℚ_ℓ(1)) = O_K^× ⊗ ℚ_ℓ is realised by the E_a, which Thm 3.4 excludes.

> **Brutal summary.** The algebraic side of BSD, and the Stark units, live **exactly** in the non-semisimple extensions that the axioms provably cannot accommodate. Semisimplicity removes precisely the Selmer data.
>
> **The fix is a research programme, not a lemma:** "mixed `ShtukaOf`", with a weight filtration whose graded pieces are semisimple `ShtukaOf`s, and **ML-Ext**: construct Ext¹_{Sht}(Z_{ℚ_ℓ}, Z_V) and a shtuka Abel–Jacobi map E(K) ⊗ ℚ_ℓ → Ext¹_{Sht}. Status: open.

---

## 4. Forward Theorem 3: classification and moduli of `ShtukaCondition`

### 4.1 The classification theorem: the adversarial check is PROVED verbatim

In what follows, P_0 = 0 denotes the `instZero` filtration (W⁰ = ⊤, W¹ = ⊥), and bands are (a_i, a_{i+1}], with a₀ := 0 and a_{m+1} := ∞.

**Theorem 4.1 (T4).** `ShtukaCondition 𝒯 T a l` holds **iff** all of the following hold:
- 𝒯 is dense;
- a is strictly increasing;
- l_i ≠ 0ⁿ for every i;
- there are jet filtrations 0 = P₀, P₁, …, P_{m−1}, P_m = 0 such that
  - T = P_i on (a_i, a_{i+1}] for every i, and
  - pos(P_{i−1}, P_i) = l_i for i = 1, …, m.

The Lean statement `LPI425.shtukaCondition_iff_chain` typechecks against the verbatim definitions.

*Proof of "⇒".*
1. **Shrink ε.** Shrink ε so that (1+ε)a_i < a_{i+1}. The hypothesis is ∃ε and remains true for any smaller ε.
2. **Fix a point and a left neighbourhood.** Fix ξ in an open band (a_i, a_{i+1}).
   - `left_const` gives ν < ξ with T constant on (ν, ξ].
   - Replace ν by ν′ := max(ν, (a_i + ξ)/2).
   - Choose δ > 0 with ξ(1+δ) < a_{i+1}, (1+δ)·a_i < ν′ and δ < ε.
3. **Right neighbourhood.** Let η ∈ (ξ, ξ(1+δ)).
   - The interval (η/ξ, min(η/ν′, 1+δ)) is a nonempty open subset of (1, 1+δ). By `dense`, it contains some t ∈ 𝒯.
   - η lies in no window (a_j, t·a_j]: t·a_i < (1+δ)a_i < ν′ < ξ < η, and η < ξ(1+δ) < a_{i+1}; windows of other legs lie further away.
   - So `modification`(A) gives T(η) = T(η/t).
   - η/t ∈ (ν′, ξ], so T(η) = T(ξ).
4. **Local constancy.** Hence T is locally constant at ξ.
5. **Constancy on bands.** The open band is connected, so T is constant on it.
6. **Right endpoints.** `left_const` at a_{i+1} extends the constant to a_{i+1}.
7. **Outer bands.** On (0, a₁] and (a_m, ∞), `compact` provides points where T = 0, so P₀ = P_m = 0.
8. **Types.** For μ ∈ (a_i, t·a_i] we have μ/t ∈ (a_{i−1}, a_i] (because t < a_i/a_{i−1}). So `modification`(B) reads pos(P_{i−1}, P_i) = l_i.

*Proof of "⇐".*
- `compact` holds by construction, and `left_const` holds because the bands are left-open and right-closed.
- Take ε with (1+ε)a_i < a_{i+1}.
- (A): if μ avoids every window, then μ and μ/t lie in the same band.
- (B): as in step 8.
∎

**Lemma 4.0 (T4; checked in C1, 700 checks).**
1. pos(P, Q) = 0ⁿ ⟺ P = Q.
2. pos(0, P) = the weight multiset of P, and pos(P, 0) is its negative.
3. Σ pos(P, Q) = c(Q) − c(P).
4. pos is GL_n(K)-invariant under `JetFiltration.comp`.

The proof uses a common splitting basis of two filtrations: pos = {w_Q(e_k) − w_P(e_k)}.

**Corollaries (T4).**
- **4.2 (𝒯 is a dummy).** For any dense 𝒯′, `ShtukaCondition 𝒯 T a l → ShtukaCondition 𝒯′ T a l`. *The choice of the dense subgroup (ℚ_{>0}, ⟨2,3⟩, ⟨e,π⟩, …) carries no information.* (Lean: `independent_of_dense_subgroup`, stated.)
- **4.3 (no legs).** m = 0 ⇒ T ≡ 0. (Lean: `no_legs_trivial`, stated.) Contrast Drinfeld's Thm 2.2 (Jugendtraum p. 16), where shtukas with no legs form a rich category, equivalent to VB(X). Here compact support kills everything.
- **4.4 (leg positions do not matter).** For fixed (n, l), the solution sets for any two strictly increasing a, a′ are in canonical bijection: keep P and move the cuts. `BandFunction.moveLeg` realises this.
- **4.5 (legs are genuine).** `type_ne` ⟺ P_{i−1} ≠ P_i. So the `BandFunction.legs` of T are exactly {a_i}, and `type a_i = l_i`.

**Theorem 4.6 (G-version; T3).**
- Replace `JetFiltration K n` by G-filtrations of a fibre functor, i.e. ⊔_λ G/P_λ, and replace `pos` by the relative position in W\X_*(T) (Bruhat decomposition for parabolics, Kempf).
- The proof of Theorem 4.1 is purely order-theoretic in μ and goes through verbatim.
- G₂ and E₈ are no different from GL_n here.

**Theorem 4.7 (degree formula; T4).**
- rk T = ∫ c(T μ) dμ/μ = −Σ_i deg(l_i) · log a_i.
- wt T = ∫ c(T μ) dμ = −Σ_i deg(l_i) · a_i.
- Σ_i deg(l_i) = 0, which is why rk is invariant under global dilation a ↦ λa.

*Proof.* rk = Σ_{i=1}^{m−1} c(P_i) log(a_{i+1}/a_i). Abel summation, together with c(P_i) − c(P_{i−1}) = deg l_i (Lemma 4.0(3)), gives the formula. ∎

C3 checks this exactly (84 checks, comparing coefficients of log a_i). For a `FramedDatum`: deg = −log|det g|_𝔸 + Σ deg(l_i) log a_i.

**Proposition 4.8 (non-emptiness criterion; T4).** Solutions exist ⟺ there are labelled vectors w⁽⁰⁾ = 0, w⁽¹⁾, …, w⁽ᵐ⁾ = 0 in ℤⁿ_{≥0} with sort(w⁽ⁱ⁾ − w⁽ⁱ⁻¹⁾) = l_i.

*Proof.*
- ⇐: put all the P_i on one standard basis.
- ⇒: for each consecutive pair, a common splitting basis gives a bijection of weight multisets; compose these bijections. Chains need not be simultaneously split, but labelled walks always exist.
∎

C4 verifies the walk on random **non-split** chains (42 checks). Necessary conditions: l₁ ≥ 0, l_m ≤ 0, and Σ deg = 0.

The feasible set of types is *not* given by the Horn/Littlewood–Richardson inequalities, which govern general lattices rather than 𝔾_m-fixed ones. The parallel agent's script reports "nonconvex Horn gaps"; I did not rerun it.

**Proposition 4.9 (moduli; T4, with T3 for (c)).**
- **(a) As a variety.** Sht(n; l) = {(P₁, …, P_{m−1}) : pos conditions}. It is a finite union of locally closed subvarieties of products of partial flag varieties, since each pos-condition is a GL_n-orbit (Bruhat cell) condition. GL_n(K) acts, and the isomorphism classes are the orbits.
- **(b) Small cases.**
  - m = 2: a single orbit G/P_{l₁}. The simplest example of the exposition is ℙ^{n−1}.
  - n = 2, m = 5, types (0,1), (−1,1)³, (−1,0): chains of four lines with consecutive lines distinct. For pairwise distinct lines the **cross-ratio** is a GL₂-invariant, so the orbit space contains a copy of K ∖ {0, 1} and is not discrete. C5 verifies the types, the invariance and five distinct orbits.
- **(c) Dictionary.** Through `reesLattice`, jet filtrations correspond to lattices ⊕ t^{w_k}O e_k ⊆ Oⁿ with *constant* e_k, i.e. the loop-rotation (𝔾_m)-fixed points of Gr_{GL_n}. So Sht(n; l) is the 𝔾_m-fixed locus of the fibre of the convolution Grassmannian Gr_{l₁} ×̃ ⋯ ×̃ Gr_{l_m} over the base point, restricted to Λ ⊆ Oⁿ. The prior audit's `check_pos_rees.py` (40/40) supports this.

**Proposition 4.10 (necessity of each field; T4).**

| Field | Necessary? | Why |
|---|---|---|
| `left_const` | **Necessary for n ≥ 2** | n = 2, 𝒯 = ℚ_{>0}, legs 1 < 2. Put T(μ) = L₁ if μ ∈ ℚ ∩ (1, 2], T(μ) = L₂ if μ ∈ (1, 2] ∖ ℚ, and 0 otherwise. Then `modification` holds, since μ ∈ ℚ ⟺ μ/t ∈ ℚ for t ∈ ℚ, and every line has type (0,1) from 0. But T is not piecewise constant. C6 checks this exactly with √2 |
| `left_const` | **Redundant for n = 1** | Each type then determines the next filtration uniquely, and 𝒯-dilation chains reach every point of a band from its window |
| `compact` | Necessary | Without it, P₀ and P_m are free |
| `dense` | Necessary | For 𝒯 = 2^ℤ and ε < 1, `modification` is vacuous |

### 4.2 Generalizations

**(i) Multi-parameter: ℝ^r_{>0}.**

**Theorem 4.11 (no-go; T4).** Consider the naive r-parameter `ShtukaCondition` with r ≥ 2: dilations in each coordinate, legs the hyperplanes H_{k,i} = {μ_k = a_{k,i}}, **a constant type l_{k,i} along each hyperplane**, and compact support. If at least one leg exists, it has **no solutions**.

*Proof.* Pick μ in the window of H_{1,i}, but with μ₂ outside the support box. Then T(μ/t e₁) = T(μ) = 0, so pos = 0 ≠ l_{1,i}. ∎

**Theorem 4.12 (repaired version; T4).** Let types be functions on wall facets, allowed to be 0.
1. The 1-D argument, applied coordinatewise, makes T constant on the cells of the arrangement.
2. **For n = 1**, the admissible facet labellings are exactly the compactly supported cellular 1-cocycles on the dual grid that are coboundaries of a nonnegative function.
3. H¹_c(ℝ^r) = 0 for r ≥ 2, so the only conditions are local (around each codimension-2 face) plus nonnegativity.
4. For r = 1, H¹_c(ℝ) = ℤ, and **the obstruction class is Σ deg(l_i), which explains the condition Σ deg = 0** of Theorem 4.7.
5. For n ≥ 2, facet types do not determine the cell labelling. Example: around a vertex take 0, L₁, L₂, L₃. Every L₃ ∉ {L₁, L₂} gives the same four types.

The parallel agent's script also reports a holonomy example with equal types and the failure of a naive Yang–Baxter rule. I did not rerun it.

**(ii) The idele class group C_ℚ = 𝔸^×/ℚ^× ≅ ℝ_{>0} × Ẑ^× (T4).**
- The prime idele ϖ_p maps to (p⁻¹, ι_p), where ι_p has component p⁻¹ at ℓ ≠ p and 1 at p.
- The principal finite idele q ∈ ℚ_{>0} maps to (q⁻¹, 1).
- **So ShtukaCondition's 𝒯 = ℚ_{>0} is literally the image of the principal finite ideles** (a T3 reading of an unstated intent).

*Twisted idelic condition.* T : ℝ_{>0} × Ẑ^× → JetFil, factoring through (ℤ/N)^×, required to satisfy T(μ/q, u·q) = T(μ, u) off the legs and pos = l_i on them, for q ∈ ℚ_{>0} prime to N with 1 < q < 1+ε.

**Theorem 4.13 (collapse; T4).** Every solution has T(·, u) independent of u, and each T(·, u) is a 1-D solution.

*Proof.*
- {q ≡ 1 (mod N)} is dense near 1, so each fibre is a band function by Thm 4.1.
- Rationals q → 1 exist in every residue class mod N, and they identify the band values of fibre u with those of fibre u·q.
∎

> **The Galois (Ẑ^× ≅ Gal(ℚ^ab/ℚ)) direction carries no information. Infinitesimal dilations erase Frobenius**, exactly as in Cor. 4.2.

**(iii) Jugendtraum.** See Ch. 7, rows 1–3. In summary, S3 is Scholze's (Spec F_p)^Weil = (T^♯_x × ℝ_{>0})/(F × p)^ℤ with three things removed:
- F (K carries no Frobenius);
- the quotient by p^ℤ (replaced by compact support);
- the global geometry (replaced by jets at one point).

---

## 5. Forward Theorem 4: non-number-theoretic models

**Preliminary remark (T4).** `ShtukaCondition` is already non-arithmetic: K is any field of characteristic 0, and by Theorem 4.1 its models are exactly chains of filtrations. The question is therefore (a) which natural sources produce solutions, and (b) what models the *stripped `ShtukaOf`* of §1.2 has.

### 5.1 Model I: orders and the Bruhat–Tits building, with Kempf–Ness and HN

**Model I(orders), at a single level.** Fix H = ρ(G_K) ⊂ GL(V), compact, and A = ℤ_ℓ[H].
- Boxes: ℤ_ℓ-orders O ⊂ A ⊗ ℚ_ℓ.
- Vec(O, x, a) ⟺ x ∈ ℓ^{−a}O.
- low: every order.
- short at θ = 0: O ⊇ A.
- ~: bounded index.
- A2 and A4 hold trivially (no scale; F ∈ H preserves O).

**Proposition 5.1 (consistency; T4).** When A ⊗ ℚ_ℓ ≅ ∏ M_{n_i}(ℚ_ℓ) with V multiplicity-free, any maximal order Z ⊇ A satisfies A1, A5, A6 and A7.
- A7(iii) holds exactly at exponent 0, because M_n(ℤ_ℓ) is unimodular for the trace form. C8 finds Gram determinant ±1.
- A non-maximal order, e.g. the Iwahori order, has discriminant −ℓ² (C8). **A7 picks out the maximal orders.**

**Proposition 5.2 (uniqueness ⟺ semisimplicity; T4).** The set of orders containing A is bounded ⟺ A ⊗ ℚ_ℓ is semisimple ⟺ ρ is semisimple.

*Proof.*
- ⇐: every such order lies in the trace dual A^#.
- ⇒: let J^s be the last nonzero power of the radical, and M := A(A ∩ J^s)A. Then O_k := A + ℓ^{−k}M is an order for every k, since (J^s)² = 0. This family is unbounded. Non-semisimple algebras have no maximal orders (Reiner).
- C10 checks that O_k is a ring for k = 0, …, 5 in the Kummer algebra.
∎

> In Model I, A6 *is* semisimplicity, and the same wall appears that Ch. 3 found through A7.

**Proposition 5.3 (A7 is independent of A1 + A5 + A6; T4 in Model I).**
- Take A ⊗ ℚ_ℓ = D, a quaternion division algebra, acting on V = D.
- The maximal order O_D is unique, so A6 holds.
- τ = tr_V = 2·trd, and O_D's trace dual is ½𝔓⁻¹ ≠ O_D. So A7(iii) fails at exponent 0.
- In S1's asymptotic regime, a bounded-index discrepancy may be invisible, so this independence is *exact-level only*.

**Schur / Bruhat–Tits reading (T4).**
- On V-lattices, Fix(H) in the building is non-empty (Bruhat–Tits fixed point theorem for compact groups acting on complete CAT(0) spaces).
- It is **bounded ⟺ V is irreducible**: a stable W gives the ray (Λ ∩ W) + ℓ^kΛ.
- Archimedean analogue: an H-invariant inner product is unique up to scalar ⟺ V is absolutely irreducible (Schur). C8 checks this: the invariant form space has dimension 1 for the 2-dim irreducible representation of S₃, and dimension 2 for triv ⊕ sign.

So **A6 is the S1 abstraction of Schur's lemma and of uniqueness of stable lattices** (the latter is the input to Ribet's lemma).

**HN / Kempf–Ness / Grayson–Stuhler encoding (T4 for the encoding).** Every ℝ-filtration with slopes x_j and ranks r_j yields a `ShtukaCondition` solution. Such filtrations include:
- the HN filtration of a vector bundle;
- the canonical filtration of a Euclidean lattice;
- the filtration of Kempf's optimal 1-parameter subgroup.

The encoding: legs at b < e^{x_min} and at e^{x_j}; T(μ) has W¹ = span of the pieces with x_j ≥ log μ; the types are (1ⁿ) at b and ((−1)^{r_j}, 0^{n−r_j}) at e^{x_j}.

Then **rk T = deg E − n·log b**. C9 checks this exactly (27 checks).

The order-one band functions with `IsBars`/`IsBarcode` (Defs.lean) are exactly **persistence barcodes**, with `bar α b a` an interval module. The uniqueness in Kempf–Ness (the minimum of a convex function along an orbit) uses the same mechanism as the CAT(0) fixed-point uniqueness above. That is an analogy (T3) for KN, and exact for BT.

### 5.2 Model II: the Oseledets multiplicative ergodic filtration

**Setting.** (Ω, μ, σ) ergodic, A : Ω → GL_n(ℝ) with log⁺‖A^{±1}‖ ∈ L¹.
- V^λ(x) = {v : limsup (1/N) log‖A^{(N)}(x)v‖ ≤ λ}.
- Equivariance: A(x)V^λ(x) = V^λ(σx).

**Exact layer (T4).**
- x ↦ T_x, the encoding of §5.1 applied to the annihilators in `Forms`, is a measurable family of solutions with legs at e^{λ_j}.
- By GL-invariance of pos (Lemma 4.0(4)), T_{σx} = T_x ∘ A(x)⁻¹ is again a solution with the same types.

**Analogy layer (T3).** The A5 form "ρ(F) ∈_{θa} Y with tolerance HasSize-0" matches "v ∈ V^λ ⟺ ‖A^{(N)}v‖ ≤ e^{Nλ + o(N)}". The dictionary:

| `ShtukaOf` | Oseledets |
|---|---|
| U | time N |
| θa | λ |
| subexponential multipliers | tempered o(N) errors (Lyapunov norms) |
| A6 uniqueness | the Oseledets filtration is intrinsically defined by growth (tautological uniqueness) |

**Corrections to the brief.**
- **Dilation** μ ↦ μ/t corresponds to *rescaling the cocycle* A ↦ tA, which shifts every exponent by log t. It does not correspond to the time flow.
- **Time** σ corresponds to the *Frobenius transport* A4.
- **Bifurcations**, i.e. exponents colliding as parameters vary, are *legs colliding*. `strictMono`/`CanMove` forbid exactly that. So bifurcations are the excluded "fusion" events, not the legs.

### 5.3 Model III: operator algebras, checked ruthlessly (Law 5)

**(a) The rank layer: an exact model, with one correction.**
- `TensorPowers` (Results/Clauses/Defs/Shtuka.lean) requires:
  - complete *modular* lattices L m;
  - rk monotone and modular, with rk ⊥ = 0;
  - a chain T₁ with rk(T₁ w) = w for every w ∈ ℝ, so rk ⊤ = ∞.
- **Correction.** The projection lattice of a vN algebra is modular ⟺ the algebra is finite (T4). So the II_∞ factor (R ⊗ B(ℓ²), Tr) is **not** a model: its projection lattice is not modular.
- **Exact models (T4).**
  - The Lebesgue measure algebra of ℝ: T₁(w) = [0, w], L m the measure algebra of ℝ^m, `ext` = cylinder pullback.
  - Non-commutatively, M = ⊕_{k≥1} R (countably many hyperfinite II₁ factors) with Tr = Σ τ_k. This algebra is finite, so its projection lattice is modular, and it has continuous traces of every value. `ext` is x ↦ x ⊗ 1, a normal injective *-homomorphism and hence a complete lattice homomorphism.
- **S1's `System`.** It has rk ⊤ = 1 and `Exact`: rk(inl X ⊓ inr Y) = rk X·rk Y.
  - In a II₁ factor this is multiplicativity of τ ⊗ τ, since p⊗1 ∧ 1⊗q = p⊗q.
  - `events` needs a Gaussian measure algebra, which is available as a diffuse masa (T3: I have not checked the ~50 `HeightedPlaceSystem` axioms).
  - The tracial ultraproduct ∏_𝒰 M_{n_i}(ℂ), n_i → ∞, is a II₁ factor (T4). This is the operator-algebraic shadow of S1's `Index` with normalised ranks.

**(b) "Frobenius = Tomita–Takesaki σ_t dilating Murray–von Neumann dimension": FALSE on II₁ (T4).**
1. σ^τ_t = id for the trace.
2. For φ = τ(h·), σ^φ_t = Ad h^{it} is inner and τ-preserving.
3. **Every** automorphism of a II₁ factor preserves its unique normal tracial state. So no automorphism of any kind dilates continuous dimension.

**(c) The correct operator-algebraic object (T4).**
- On the hyperfinite II_∞ factor, a trace-scaling flow θ_s with Tr∘θ_s = e^{−s}Tr exists, because the fundamental group F(R) = ℝ_{>0} (Murray–von Neumann).
- By Takesaki duality, R_{0,1} ⋊_θ ℝ ≅ R_∞ (III₁), and θ is dual to the modular flow (Connes–Takesaki flow of weights).
- So "dilation of continuous dimension = Frobenius" is **the trace-scaling flow on the II_∞ core, which is the Takesaki dual of a type III₁ modular flow**, not σ_t on a II₁ factor.
- 𝒯 can be matched with a fundamental group: Popa showed that every countable subgroup of ℝ_{>0} is F(M) for some separable II₁ factor M (Invent. Math. 2006; cited from memory). By Cor. 4.2, this match **carries no information**.

**(d) The honest arithmetic operator-algebra bridge (T4 for the facts).**
- Connes' scaling action of C_ℚ on the adele class space 𝔸_ℚ/ℚ^×: periodic orbits of length log p, the Deninger dictionary that Jugendtraum p. 8 also invokes.
- Bost–Connes: partition function ζ(β), Ẑ^× symmetry.
- **Zero occurrences** of `VonNeumann|Tomita|KMS|Bost` in Challenge.lean, `fetched_gln/` or `raw_shtuka_src/` (grep). The repository uses none of this.

**(e) Bruhat–Tits ↔ II₁: SURFACE ANALOGY.** Both are "spaces of norms", but there is no operator isomorphism. The exact Bruhat–Tits statement is the order/lattice model of §5.1.

| Model | Exact? | Which axioms |
|---|---|---|
| I: orders and the BT building | **Exact** | stripped A1–A7 at a single level; A6 ⟺ semisimple; A7 ⟺ self-dual order |
| I′: HN / Grayson–Stuhler / barcodes | **Exact** (encoding) | order-one `ShtukaCondition`; rk = deg − n log b |
| II: Oseledets | Exact for the encoding and equivariance; **analogy** for A5/A6 | — |
| III: measure algebra, ⊕ II₁ | **Exact** for the `TensorPowers` rank axioms | not the Frobenius part |
| III: "σ_t = Frobenius on II₁" | **FALSE** | — |
| III: trace-scaling on II_∞ ↔ dilation | Exact object, **information-free** match | — |

---

## 6. Research programme: the top 3 forward theorems

**Ranking criteria:** cleanliness, then depth, then whether the result can be checked now.

### #1. Classification of `ShtukaCondition`, and its G-version (5–10 pp.)

**Statements.**
- Thm 4.1 / 4.6, with Cor. 4.2–4.5.
- The degree formula, Thm 4.7.
- The non-emptiness criterion, Prop. 4.8.
- The moduli results, Prop. 4.9, including the cross-ratio.
- The necessity of each field, Prop. 4.10.
- The multi-parameter no-go and its cocycle repair, Thms 4.11–4.12.
- The idelic collapse, Thm 4.13.
- No monodromy from legs, Thm 2.4.

**Non-vacuity.** The exposition's two-leg bar; random chains (C2, 120 checks); the cross-ratio family (C5).

**Lean.**
- Stated and typechecked: `shtukaCondition_iff_chain`, `independent_of_dense_subgroup`, `no_legs_trivial`, `rk_formula`.
- Next targets, in order of difficulty:
  1. `pos_self_iff` (Lemma 4.0(1));
  2. `no_legs_trivial` (the density argument alone);
  3. "⇐" of the iff;
  4. "⇒";
  5. `rk_formula` (Lebesgue integral on `PositiveReals`).

**Honest novelty.** The mathematics is elementary. Its value is that it settles definitively that S3's dilation "Frobenius" carries no arithmetic information.

### #2. Trace duality forces semisimplicity; the Ext-blindness of axiomatic shtukas (5–8 pp.)

**Statements.** Thm 3.1, Cor. 3.2–3.3, Thm 3.4 (no Frobenius form for Kummer and Selmer image algebras), Thms 3.7–3.8 (Selmer = Ext¹_g, which semisimple `ShtukaOf` cannot see), and Prop. 5.2.

**Non-vacuity.** E_a for a non-torsion; E_P for a non-torsion point on a non-CM curve; the control cases in C7.

**Lean.**
- **Proved:** `upperTriangular_no_frobenius_form`.
- Next:
  - Dieudonné's rad(trace form) = `Ring.jacobson` in characteristic 0, for subalgebras of `Module.End`;
  - non-Frobenius-ness of block-parabolic algebras;
  - an abstract "A7(iii) ⇒ J-elements are vectors of every exponent" over a stripped `Bdd` interface.

### #3. Rigidity ⇒ equivariance, with consistency and independence of the axioms (8–15 pp.)

**Statements.** Lemma R; the deduction table of §1.4 with H1–H6 made explicit; Lemma 1.2; Props 5.1–5.3 (Model I is a model; A6 ⟺ semisimple; A7 independent); Prop. 2.0 (why A_ρ rather than V); the dichotomy of Prop. 1.3.

**Non-vacuity.** M_n(ℤ_ℓ) is unimodular, and the Iwahori discriminant is −ℓ² (C8).

**Lean.**
- A structure `AxiomaticShtukaSystem` (A1, A3–A6 as fields over an abstract `Bdd`/`Same` interface);
- `rigidity_invariance` (one line);
- `Low_iff_low_mul` (Lemma 1.2 against the verbatim `Index`/`HasSize`/`HeightLE`);
- `Matrix.trace` unimodularity of M_n(ℤ).

**Honourable mentions:**
- the II_∞ / measure-algebra model of `TensorPowers` (§5.3a);
- the Oseledets encoding (§5.2).

---

## 7. Scholze's `Jugendtraum.pdf` against Alpöge's three shtuka layers

**Context.** Scholze's own words: "The relation to the contents of this course is not clear to me" (p. 15, fn. 6). The MO edit of 29.12.26 says: "The relation, if any, remains unclear to me". Below, **shadow** means a structure-preserving correspondence of pattern, and **obstruction** means a provable mismatch.

| # | Scholze (verbatim locus) | Alpöge layer | Relation | Class |
|---|---|---|---|---|
| 1 | T^Weil_S ≅ (T_S × ℝ_{>0})/(F_S × q)^ℤ, where ℝ_{>0} is the torsor of norms N and Frobenius rescales the norm \|·\| ↦ \|·\|^q (Def 3.6, p. 26). (Spec F_p)^Weil = (T^♯_x × ℝ_{>0})/(F × p)^ℤ (p. 53) | **S1** A4: Z(p^j s) ≅ conj_{ρ(F^j)} Z(s) in the fibre at ω | **Shadow.** Both are equivariance under the *coupled* pair (Frobenius on coefficients, multiplication of the ℝ_{>0}-coordinate by p). There is no functor: S1 has no X^Weil and no bundles | T3 |
| 1′ | the same | **S3** `ShtukaCondition`: dilation by t ∈ 𝒯 with t → 1 | **Obstruction.** No F acts on K, so only "× t" survives, and by Cor. 4.2 the coupling is absent entirely | T4 |
| 2 | Legs = points x_i : S → ^W X = (X^perf × ℝ_{>0})/(F_X × q⁻¹)^ℤ (Defs 3.3, 3.5). The cohomology f_! Sat_V "is constant in the R_{>0}-directions, and so one gets a sheaf on (X^perf/F_X)^m" (p. 25) | **S3** legs a_i ∈ ℝ_{>0} | **Shadow:** a_i is the ℝ_{>0}-coordinate of a leg. **Obstruction:** S3 keeps *only* the direction that Scholze identifies as cohomologically constant, and drops X^perf/F_X, where the Galois information lives. Cor. 4.4 (solutions independent of leg positions) is the precise S3 counterpart of "constant in the R_{>0}-directions". Thm 2.4: no monodromy | T3 (shadow), T4 (obstruction) |
| 3 | Modifications bounded by Sat_V; relative position in the B_dR^+ or Witt affine Grassmannian (Rem 8.6) | **S3** `pos` | **Exact local entry**: pos = relative position of 𝔾_m-fixed lattices (Prop. 4.9(c)), for GL_n and, by Thm 4.6, for any G | T4 for GL_n via Rees; T3 for G |
| 4 | Real FF curve = **twistor-ℙ¹** (Def 9.2). VB(FF_ℝ) = ⊕ O(λ)^{n_λ} with λ ∈ ½ℤ; HN splits; D_λ = ℝ or ℍ (Thm 9.5) | S1/S2: real-indexed `Flag`, the `hn` operator with axioms `harderNarasimhan_shift/oplus/chart`, continuous ranks | **Shadow:** a shared HN formalism, and HN filtrations on FF_ℝ encode into `ShtukaCondition` with legs at e^{½ℤ} (§5.1). **Obstruction:** VB(FF_ℝ) has integer ranks and slopes in ½ℤ, while the GaussianModel has rk ∈ ℝ (Gaussian measures). So there is **no rank-preserving functor** | T4 (obstruction) |
| 4′ | D_{1/2} = ℍ = End(O(½)) | `ZerosArePoints₂.quaternions` (Challenge l.19011): ∃ J antilinear isometric with J² = −1 on H1, together with `translate` scaling by √(e^z) | **Curiosity:** the Hasse invariant ½ ∈ Br(ℝ) appears on both sides. There is no functor | T2 |
| 5 | **Cartier vs coherent duality** (Exp. 8.1): RHom(RΓ_c E, 𝔾_m) ≅ RΓ(E^∨ ⊗ L)[1], with L = ℤ_p(1) p-adically (p. 58) and L = O(−1), anti-ample, on FF_ℝ (p. 61). In the archimedean case the Cartier dual of ℝ is ℝ[−1] (p. 60) | **S1** A7(iii): Vec Z x b ⟺ tr(·x) : Z → β bounded at b | **Shadow:** in both, an object is its own dual under a pairing into a canonical object (β ↔ 𝔾_m). **Obstructions:** (i) A7(iii) has *no* dualizing twist and *no* shift, at the same exponent b, whereas Scholze's needs L ≠ O; (ii) A7(iii) is linear duality into ℤ_ℓ, whereas Cartier duality is RHom(−, 𝔾_m); (iii) A7(iii) cannot tell the archimedean case from the non-archimedean one, though Scholze stresses that they differ; (iv) A7(iii) **forces semisimplicity** (Thm 3.1), whereas Cartier duality is an anti-equivalence on a large *derived, non-semisimple* category | T4 for (iv); T3 for the rest |
| 6 | **Gestalten** = the opposite of Stefanich rings (O(X)₀, O(X)₁, O(X)₂, …); transmutation T → Gest/[∗]_D (pp. 51–52) | S1 `Spaces`/`System`: complete rank lattices L Ω with rk ∈ [0, 1] and `Exact` | **Surface analogy only.** One side is ∞-categorical, D(ℤ)-linear and stable (it has Ext); the other is a modular lattice with a real dimension function (no Ext). The only shared pattern is "trade a functor S ↦ X_S for a single object" (Scholze p. 52) against S1's ultrafilter `Index` (Łoś) | T1/T2 |
| 7 | Shtukas with **no legs** ↔ VB(X) via Lang (Def 2.1, Thm 2.2) | S1 has no legs (prior audit); it attaches a lattice-with-Frobenius to each Galois representation | **Shadow:** "local system ↦ leg-free shtuka" (the Lang/Katz direction). **Obstruction:** Lang/Katz is a p-adic (F_q-coefficient) correspondence, while S1 uses ℓ ≠ p, for which no Lang-type correspondence exists | T3 |
| 8 | Exp. 9.6: Isoc_ℚ → VB((Spec ℤ)^Weil ×_{Spec ℤ} Spec ℚ); Kottwitz's Isoc_F as "generic shtukas" | S1 per-ρ Z_ρ | No match. Isoc_ℚ is a semisimple Tannakian gerbe on the isocrystal side, while S1 is on the Galois (LocSys) side | T3 |

> **Net Law-5 verdict for Ch. 7.**
> - Genuine shadows: rows 1, 2 and 3. The (F × p)-coupling of S1 Axiom 4, the ℝ_{>0}-coordinate of the legs, and the type of a modification.
> - Irreconcilable obstructions: rows 1′, 2, 4, 5 and 6.
>   - S3 retains only the cohomologically constant ℝ_{>0}-direction.
>   - S1's self-duality is untwisted and forces semisimplicity, whereas Cartier duality is twisted and derived.
>   - Real ranks are not integer ranks.
>   - Gestalten have no counterpart.
> - **Neither side constructs moduli of shtukas with cohomology over Spec ℤ.** Scholze says so ("I cannot currently construct the theory", p. 14). Alpöge's S1 replaces moduli by per-ρ lattice families, and S3 is a moduli of filtration chains over a field with no cohomology.

---

## Verification ledger

| Claim | Method | Result |
|---|---|---|
| `pos` facts (Lemma 4.0) | C1, exact, n = 1–4 | 700 PASS |
| Thm 4.1 "⇐", and detection of non-band T | C2, exact probes, t ∈ ℚ near 1 | 120 PASS |
| rk formula | C3, exact log-coefficients | 84 PASS |
| Labelled-walk criterion on non-split chains | C4 | 42 PASS |
| Cross-ratio moduli | C5 | 16 PASS |
| `left_const` counterexample | C6 (exact √2) | 2 PASS |
| Trace radical / non-Frobenius (Kummer, Selmer) / controls | C7, symbolic determinants | 10 PASS |
| Unimodularity, Iwahori discriminant, Schur | C8 | 4 PASS |
| HN encoding, rk = deg − n log b | C9 | 27 PASS |
| Unbounded orders in the Kummer algebra | C10 | 6 PASS |
| Lean: the statements typecheck against the verbatim defs; `upperTriangular_no_frobenius_form` proved | Lean v4.36.0 + Mathlib, `#print axioms` | proved: `[propext, Classical.choice, Quot.sound]`; 4 stated theorems use `sorryAx` |

## Limits

- **Proofs here, not in Lean.** Thm 4.1 is proved in prose and checked numerically only in the "⇐" direction. "⇒" is a proof, not a computation, and its Lean form is still `sorry`.
- **Hidden hypotheses unverified.** H1–H6, H⊗, H-disc, H-int, H-nat and ML-1, ML-2, ML-Aut, ML-Ext are named but not settled. They depend on the S1 definitions of `Flag`, `Mor`, the flag join and the instance `HasShtukas`, none of which I read.
- **Proof bodies not read.** I did not read the bodies of `nearly_isLattice`, `generic_finer`, `Small`, or the `HasShtukas` instance.
- **Liu.** Read at the level of the abstract and the proof sketch only. §10–12 internals come from the prior audit.
- **Citations from memory.** Popa's fundamental-group theorem, Reiner on maximal orders, and Dieudonné's criterion are cited from memory, not re-fetched.
- **Parallel files not rerun.** `verify_shtukacondition_moduli.py` and `exact.py` belong to a parallel agent and were not rerun by me.
- **Pending upstream checks.** Every statement that gln's theorems are *proved* still depends on the pending MIT `comparator` and Lean paranoid runs. The last stamp seen was 06:34 UTC: 4 of 8 checks passed, nothing rejected.

# VERDICT: AXIOMATIC_SHTUKA_FORWARD_THEORY_MAPPED
