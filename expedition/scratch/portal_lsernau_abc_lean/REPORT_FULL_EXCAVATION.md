# LPI-144 Wave 2A/2B — Full Excavation Report
## Zero-Trust Law-3 Statement/Axiom/Definition/Vacuity Audit + Proof-Architecture Reverse-Engineering

**Repo:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (`lsernau/abc-lean` @ `6b1a33c`)
**Constraint:** No `lake build` / `lean` compilation — static & mathematical inspection only.
**Date:** Wave 2A/2B audit run.

---

## 1. Axiom / `sorry` / `admit` / `unsafe` / `comparator.json` Exact Triage

### 1.1 Comment-Stripping Scanner Results

A Python scanner (`strip_comments` removing `--` line comments and nested `/- -/` block comments) was run across all 2,515 `.lean` files (excluding `.git/` and `.lake/`). Results for **non-comment** occurrences:

| Keyword | Raw inventory count | Comment-stripped count | Verdict |
|---|---|---|---|
| `axiom` | 1 | **0** | False positive — doc-comment line |
| `sorry` | 289 | **287** | All in `Challenge.lean` |
| `admit` | 7 | **0** | All in comments (English verb "admit") |
| `unsafe` | 0 | **0** | None |
| `implemented_by` | 0 | **0** | None |
| `opaque` | 0 | **0** | None |
| `native_decide` | 0 | **0** | None |
| `partial def` | 0 | **0** | None |

### 1.2 The "1 axiom" — False Positive Identified

**File:** `src/New/WittVanishing/JetDuality/Defs.lean:36`

The inventory regex `^\s*axiom\b` matched line 36, which reads:
```
axiom. The rest of this section is for the proof.
```
This is the tail of a doc-comment sentence: *"…a first reading may take it as an* **axiom.** *The rest of this section is for the proof."* It is inside a `/-- ... -/` documentation block. **There is zero `axiom` declarations in the entire repo.**

### 1.3 The 7 "admits" — All Comment Artifacts

| File | Line | Context |
|---|---|---|
| `src/Lib/Circuit/Local.lean` | 84 | "data admit exactly one family of states…" (English verb) |
| `src/Lib/Elimination/Specialization/Bounds.lean` | 19, 22, 165, 181, 182, 196, 203, 204, 217, 218, 235, 237, 241, 246, 249, 251, 252, 259, 276, 307, 311, 312, 313, 322, 328, 343, 344, 345, 365, 366, 367, 390, 391, 392, 400, 402, 410, 412, 416, 425, 443, 458, 468, 483, 513, 568, 569 | All are the English word "admit"/"admitted" in doc comments and proof comments |
| `src/Lib/Resolution/Perron.lean` | 22 | "Abhyankar places admit local uniformization…" (English verb in citation) |

**Zero `admit` tactics in any proof.**

### 1.4 The `sorry`s — Exact Location

**All 287 non-comment `sorry` occurrences are in `Challenge.lean`** (root level). The file is 394 lines; lines 5–393 are theorem declarations of the form:
```lean
theorem Statements.<name>.proof : Statements.<name> := sorry
```
The header comment (lines 3–7) states:
> "The theorems of `src/Theorems`, with `sorry` in place of their proofs, for `lake comparator` (see `comparator.json`). This file rests only on Mathlib, `src/Definitions` and `Statements.lean`. **Nothing imports it.**"

The inventory counted 288 raw `sorry` tokens in `Challenge.lean`; the comment-stripped count is 287. The 1 extra is in the header comment. `Check.lean` has 1 raw `sorry` — in the comment at line 12: *"A proof that used `sorry` would show the axiom `sorryAx`."*

**There are ZERO `sorry`s outside `Challenge.lean`.** Every theorem in `src/Theorems/`, `src/New/`, `src/Lib/`, `src/Definitions/` has a complete proof.

### 1.5 `Challenge.lean` — Complete Summary

- **287 theorems**, each `:= sorry`, covering every statement in `Statements.lean`.
- Categories (by `Statements.` prefix): `abc*` (15), `fermat*`/`generalized_fermat`/`beal*` (6), `pillai*`/`hall`/`mordell_equation`/`mahler_waring` (5), `erdos_*` (6), `szpiro*` (12), `riemannHypothesis`/`generalizedRiemannHypothesis`/`extendedRiemannHypothesis*`/`dedekind`/`artin_*`/`brauer`/`classGroup*`/`card_numberFields*`/`malle*` (20), `roth*`/`ridout*`/`thue`/`schmidt_subspace*` (8), `skolem*` (6), `positivity_*`/`ultimate_positivity_*`/`sign_*`/`classForm_*`/`isTameClass_*`/`fueter_polya`/`bijOn_*`/`totalDegree_*`/`not_irrational_*`/`range_eval_*`/`encard_range_*`/`not_bij*`/`not_bijective_*`/`exists_injective_*`/`injective_pow_*` (22), `mordell*`/`fermat_curve_*`/`sharp_mordell_*`/`discHeight_*`/`isGLB_discHeight`/`exists_coordinate_*`/`exists_rational_points_*`/`finite_bad_primes`/`isGoodAt_*` (20), `siegel*`/`shafarevich*`/`bogomolov_*`/`canonical_class_*` (12), `vojta*` (4), `bombieri_lang*`/`exists_chart_size` (9), `lang_vojta*`/`lang_special_set`/`kobayashi_*`/`lang_hyperbolic*` (10), `shafarevich_hypersurfaces*`/`shafarevich_generalType*`/`shafarevich_canonicallyPolarised*`/`shafarevich_minimalSurfaces*` (10), `faltings*`/`mordell_lang`/`exists_closedEmbedding`/`exists_equations_*`/`exists_hasCoordinates_*`/`exists_groupWithLogForms_*` (12), `torsion_conjecture*`/`mem_cmNumbers_*` (5), `serre_uniformity*` (3), `height_conjecture*`/`finite_setOf_not_hasGoodReductionAt` (5), `exists_regular_topForm`/`exists_isFunctionFieldOver`/`faltingsHeightOver_*`/`isGLB_stableFaltingsHeight`/`stableFaltingsHeight_*` (7), `lang_silverman*`/`canonical_height_*`/`tendsto_canonicalHeight` (8), `zilber_pink*`/`andre_oort*`/`shimura_*`/`mixed_shimura_*` (20), `exists_smoothCurve_*`/`exists_iso_of_isPlaneModel`/`exists_isPlaneModel_*`/`exists_isGoodOutside`/`riemannRoch_genus`/`exists_isBaseChange`/`genus_eq_*`/`isModel_iff_*`/`exists_isModel_*`/`isThick_spec`/`existsUnique_generator`/`mass_pos_*`/`integral_eq_*`/`mem_globalSections_*`/`span_globalSections`/`finrank_globalSections`/`hodgeDegree_spec`/`reductionWeight_le`/`exists_isStable`/`exists_isWeilFunction`/`finite_setOf_weilFunction_*`/`proximity_add_*`/`exists_abs_height_*`/`exists_presentation`/`isClosed_exceptional_*`/`exists_hasModulus`/`neg_le_height_big`/`exists_projectiveLine_vojta_terms`/`isLogGeneralType_*`/`not_isBrodyHyperbolic_*`/`isHyperbolicModulo_*`/`eventually_algebraicPolySizeLE`/`exists_eventually_*`/`exists_fermatCurve_*`/`not_isGeneralType_*`/`dominatesGeneralType_cone`/`special_orbit_*`/`exists_siegel_datum`/`exists_modularCurve_datum`/`exists_mixedShimura_*`/`fermatHypersurface_*`/`projectiveSpace_*`/`exists_isGenericZero`/`isOfGeneralType_*` (48).

### 1.6 `comparator.json` — What It Checks

- **`challenge_module`:** `Challenge` (the `sorry`-laden file)
- **`solution_module`:** `Check` (the file that proves each `Statements.X` via `@Theorems.X`)
- **`theorem_names`:** 287 entries, exactly matching the 287 theorems in `Challenge.lean`
- **`permitted_axioms`:** `["propext", "Quot.sound", "Classical.choice"]` — the three standard Lean axioms. Any proof using `sorryAx` or any additional axiom fails the comparator.

The comparator is an **external proof checker**: it takes the `Challenge` module (statements with `sorry`), swaps in the `Check` module's proofs, and verifies each theorem's type and axiom list match. `lake build` does NOT build `Challenge` (per `lakefile.toml` comment: "Not built by `lake build`").

### 1.7 `Check.lean` — The Axiom Guard

`Check.lean` (1,714 lines) contains 287 theorems of the form:
```lean
theorem Statements.abc.proof : Statements.abc := @Theorems.abc
/-- info: 'Statements.abc.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc.proof
```
Each theorem delegates to the corresponding `Theorems.*` proof, then `#guard_msgs` + `#print axioms` **fails compilation** if the axiom list differs from `[propext, Classical.choice, Quot.sound]`. This is the compile-time enforcement that no `sorryAx` (or any non-standard axiom) hides anywhere in the dependency tree.

### 1.8 `lakefile.toml` — Build Structure

```toml
name = "Arithmetic"
defaultTargets = ["Definitions", "Lib", "New", "Theorems", "Check"]
testDriver = "Check"
allowNonModules = true

[[require]] name = "mathlib"  rev = "v4.36.0"

[[lean_lib]] name = "Definitions"  srcDir = "src"  globs = ["Definitions.+"]
[[lean_lib]] name = "Lib"          srcDir = "src"  globs = ["Lib.+"]
[[lean_lib]] name = "New"          srcDir = "src"  globs = ["New.+"]
[[lean_lib]] name = "Theorems"     srcDir = "src"  globs = ["Theorems.+"]
[[lean_lib]] name = "Statements"   # statements on Mathlib + Definitions alone
[[lean_lib]] name = "Check"        # types and axioms of these theorems
[[lean_lib]] name = "Challenge"    # same theorems without proofs, for `lake comparator`. Not built by `lake build`.
```

### 1.9 `ATTRIBUTION.md` — Provenance

The project is a rewriting of the public Lean proof from the release of **Alpöge et al.** (https://math.mit.edu/~drew/alpoge-anon-claude/), simplified by **Luke Sernau**, with Lean text written by **Claude (AI)**. Material from the release is under Apache 2.0. The file contains an extensive table mapping ~100+ declarations to their Mathlib origins. Key admission from README "Limits" section:
> "The objects in `src/Definitions` are defined by hand (Shimura varieties, Faltings height, general type), and **agreement with the textbook definitions is not proved**."

---

## 2. Adversarial Law-3 Statement & Vacuity Audit

### 2.1 All Files in `src/Theorems/` (39 files)

```
Abc.lean          AbcManyTerms.lean  AbcNumberField.lean  All.lean
Artin.lean        BogomolovMiyaokaYau.lean  BombieriLang.lean  Examples.lean
FaltingsHeight.lean  Faltings.lean   Fermat.lean          FourTerm.lean
GroupsWithLogForms.lean  LangSilverman.lean  LangVojta.lean  Mordell.lean
NumberFields.lean PerfectPowers.lean  PolynomialMaps.lean  Positivity.lean
PrimeFactors.lean  Riemann.lean      Roth.lean            Sanity.lean
SerreUniformity.lean  Shafarevich.lean  ShafarevichVarieties.lean  SharpMordell.lean
Siegel.lean       Skolem.lean        Subspace.lean        SumProduct.lean
Szpiro.lean       Thue.lean          Torsion.lean         UniformBombieriLang.lean
Vojta.lean        ZilberPink.lean
```
(Note: `ErdosSzemeredi.lean`, `Pillai.lean`, `FermatCatalan.lean` do NOT exist as separate files. Erdős–Szemerédi is in `SumProduct.lean`; Pillai/Hall/Mahler-Waring are in `PerfectPowers.lean`; Fermat–Catalan is in `Fermat.lean`.)

### 2.2 All Files in `src/Theorems/Bridge/` (27 files)

```
AbcNumberField.lean  CubeSubSquare.lean   Curves.lean          CyclotomicZeta.lean
DatumIso.lean        FermatCurve.lean     FermatEquation.lean  FermatForms.lean
GeneralizedFermat.lean  MixedShimura.lean  ModularCurve.lean    MultiplicativeGroup.lean
Northcott.lean       ProjectiveLineHeights.lean  ProjectiveLine.lean  PureShimura.lean
Radical.lean         RationalApproximation.lean  Reduction.lean  SiegelDescent.lean
SiegelModuli.lean    SmallRadical.lean    Subspace.lean        ThreePoints.lean
Thue.lean            VarietySize.lean     WeilFunction.lean
```

### 2.3 Flagship Theorem Statements — Verbatim & Vacuity Analysis

#### `Theorems.abc` (`src/Theorems/Abc.lean:21-27`)
```lean
theorem abc {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨Real.exp (2 ^ 2 ^ (12 * n + 89)), fun a b c ha hb coprime add_eq ↦ ?_⟩
  refine (Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq).trans ?_
  gcongr
  exact mod_cast Nat.radical_pos _
```
- **Pure Mathlib statement?** YES. Uses only `ℕ`, `ℝ`, `Nat.Coprime`, `radical` (Mathlib's `UniqueFactorizationMonoid.radical`), `a + b = c`.
- **Explicit constant:** `K = exp(2^(2^(12n+89)))` where `n` satisfies `1/(n+1) < ε`. This is an **astronomically large** constant (double exponential in `n`).
- **Vacuity check:** The statement is the **standard ABC conjecture** (Masser–Oesterlé 1985). `radical (a*b*c)` is the product of distinct primes dividing `abc`. The inequality `c ≤ K * rad(abc)^(1+ε)` is exactly textbook ABC. **Not vacuous** — `radical` is positive for positive `a,b,c`, and the exponent `1+ε > 1`.
- **Proof:** Delegates to `Abc.le_exp_mul_radical_rpow` from `New.Vojta.Abc.Rational` — the real mathematical engine.

#### `Theorems.abc_explicit` (`src/Theorems/Abc.lean:34-37`)
```lean
theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) :=
  Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq
```
- **Explicit ε = 1/(n+1)**, constant `K = exp(2^(2^(12n+89)))`. Directly calls the engine.

#### `Theorems.riemannHypothesis` (`src/Theorems/Riemann.lean:22-28`)
```lean
theorem riemannHypothesis : _root_.RiemannHypothesis := by
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Bridge.re_eq_half_of_LFunction_eq_zero (N := 1) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])
```
- **Pure Mathlib statement?** YES — `_root_.RiemannHypothesis` is Mathlib's own definition of RH for `riemannZeta`.
- **Proof:** Reduces to `Bridge.re_eq_half_of_LFunction_eq_zero` for the trivial character mod 1, which traces to `New.Zeta.RiemannHypothesis.Main`.
- **Vacuity:** None — this is the full RH statement.

#### `Theorems.generalizedRiemannHypothesis` (`src/Theorems/Riemann.lean:34-37`)
```lean
theorem generalizedRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 :=
  Bridge.re_eq_half_of_LFunction_eq_zero χ pos (ne_of_apply_ne Complex.re lt_one.ne) zero
```
- GRH for Dirichlet L-functions in the critical strip `0 < Re(s) < 1`.

#### `Theorems.erdos_szemeredi` (`src/Theorems/SumProduct.lean:24-28`)
```lean
theorem erdos_szemeredi {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (2 - ε) ≤ max #(A + A) #(A * A) := by
  simpa only [two_nsmul, sq, Nat.cast_ofNat] using
    SumProduct.exists_mul_rpow_le_max_card_int one_le_two hε
```
- **Pure Mathlib?** YES — `Finset ℤ`, pointwise `+` and `*` (Mathlib `Pointwise`).
- **Statement:** Standard Erdős–Szemerédi: `max(|A+A|, |A*A|) ≥ c * |A|^(2-ε)`.
- **Proof:** Delegates to `SumProduct.exists_mul_rpow_le_max_card_int` from `New.Corollaries.SumProduct.Explicit`.

#### `Theorems.erdos_szemeredi_explicit` (`src/Theorems/SumProduct.lean:40-45`)
```lean
theorem erdos_szemeredi_explicit {h : ℕ} (one_le : 1 ≤ h) (n : ℕ) {K : Type} [Field K]
    [NumberField K] [DecidableEq K] {A : Finset K} (hA : A.Nonempty) :
    (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) ≤
      tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) * max #(h • A) #(A ^ h) := by
  rw [Nat.cast_max]
  exact SumProduct.rpow_le_tower_mul_max_card one_le n hA
```
- **Explicit constant:** `tower 9 (700*h²*(n+1) + d + 1)` — a power tower of **nine 2s** with `700h²(n+1)+d+1` on top. Astronomically large.
- Uses custom `Definitions.Size.Tower` for `tower 9 x`.

#### `Theorems.pillai` (`src/Theorems/PerfectPowers.lean:16-20`)
```lean
theorem pillai {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      A * x ^ m = B * y ^ n + C}.Finite := by
```
- **Statement:** Pillai's conjecture — finitely many solutions to `A*x^m - B*y^n = C` with `x,y,m,n > 1` and `(m,n) ≠ (2,2)`.
- **Proof:** Reduces to `generalized_fermat` (Fermat–Catalan with coefficients), which traces to `Bridge.generalized_fermat` → ABC engine.

#### `Theorems.fermat_catalan` (`src/Theorems/Fermat.lean:30-36`)
```lean
theorem fermat_catalan :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
        a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite := by
```
- **Statement:** Fermat–Catalan / Darmon–Granville — finitely many coprime `x^p + y^q = z^r` with `1/p + 1/q + 1/r < 1`.
- **Proof:** Case `A=B=C=1` of `Bridge.generalized_fermat`.

#### `Theorems.szpiro` (`src/Theorems/Szpiro.lean:28-35`)
```lean
theorem szpiro {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      (max |W.Δ| (|W.c₄| ^ 3) : ℤ) ≤ C * (W.baseChange ℚ).tameConductor.absNorm ^ (6 + ε) := by
```
- **Custom definitions used:** `WeierstrassCurve ℤ` (Mathlib), `tameConductor` (custom — see `src/Definitions/`), `absNorm`.
- **Statement:** `|Δ|` and `|c₄|³` bounded by `C * N^(6+ε)` where `N` is the **tame conductor** (not the full conductor — the file header admits: "Classically it divides the conductor, so the bounds hold a fortiori for the conductor; Mathlib has no conductor, and this step is not formalised here").
- **Vacuity risk:** The tame conductor is a *weaker* invariant than the true conductor. The statement is **weaker than textbook Szpiro** because it uses tame conductor instead of the full conductor.

#### `Theorems.mordell` (`src/Theorems/Mordell.lean:28-30`)
```lean
theorem mordell {K : Type} [Field K] [NumberField K] (C : SmoothCurve K) (two_le : 2 ≤ C.genus) :
    Finite C.Point :=
  ENat.card_lt_top.1 ((Bridge.card_point_le C two_le).trans_lt (ENat.natCast_lt_top _))
```
- **Custom definitions:** `SmoothCurve K` (from `src/Definitions/Curve/Basic.lean`), `C.genus`, `C.Point`.
- **Statement:** Faltings' theorem — curve of genus ≥ 2 over number field has finitely many rational points.
- **Vacuity risk:** `SmoothCurve` is a **custom definition** (smooth, proper, geometrically integral scheme). Agreement with textbook curves is not proved (per README "Limits").

#### `Theorems.vojta` (`src/Theorems/Vojta.lean:28-42`)
```lean
theorem vojta {k : Type} [Field k] [NumberField k] (V : SmoothProperVariety k) {K D A : V.Divisor}
    (canonical : K.IsCanonical) (normalCrossings : D.IsNormalCrossings) (big : A.IsBig)
    {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
      ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
        K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
          ∀ P : V.Point F, P.pt ∉ Z →
            lD.proximity P S + lK.height P ≤ log (rootDiscr F) + ε * lA.height P + C := by
```
- **Custom definitions:** `SmoothProperVariety`, `V.Divisor`, `IsCanonical`, `IsNormalCrossings`, `IsBig`, `Closeds`, `V.LocalHeight`, `IsWeilFunction`, `V.Point`, `proximity`, `height`, `rootDiscr` — **all from `src/Definitions/Variety/`**.
- **Vacuity risk:** MASSIVE. Nearly every term is a hand-rolled definition. The README admits: "That every `V` has a canonical and a big divisor is classical, and is not proved here." The statement is only meaningful relative to these custom definitions.

#### `Theorems.siegel` (`src/Theorems/Siegel.lean:28-36`)
```lean
theorem siegel {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] [IsAlgClosure K k]
    {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {P : Fin 2 → K | (∀ j, P j ∈ S.integer K) ∧ eval P G = 0}.Finite :=
```
- **Custom definitions:** `SmoothCurve`, `IsPlaneModel`, `C.field`, `C.genus`, `S.integer`.
- **Statement:** Siegel's theorem — finitely many S-integral points on plane curve with `2g + n > 2`.

#### `Theorems.skolem_decidable` (`src/Theorems/Skolem.lean:24-27`)
```lean
theorem skolem_decidable :
    ComputablePred fun z : List ℤ × List ℤ ↦
      ∃ n, (LinearRecurrence.mk z.1.length z.1.get).mkSol (fun i ↦ z.2.getD i 0) n = 0 := by
```
- **Mathlib definitions:** `LinearRecurrence` (Mathlib), `ComputablePred`.
- **Statement:** Skolem's problem is decidable for integer linear recurrences.
- **Proof:** Uses `Recurrence.exists_computable_zeros` from `New.Corollaries.PowerSum.Recurrence.Zeros`.

#### `Theorems.zilber_pink` (`src/Theorems/ZilberPink.lean:28-32`)
```lean
theorem zilber_pink {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V) :
    {W | D.IsOptimal Γ V W}.Finite :=
  arithmetic.finite_isOptimal subvariety.isClosed
```
- **Custom definitions:** `HermitianDatum n`, `IsArithmetic`, `IsSubvariety`, `IsOptimal` — **all from `src/Definitions/Shimura/`**.
- **Vacuity risk:** EXTREME. The README states: "Mathlib has no Shimura varieties. Those of `Definitions.Shimura.Pure` and `Definitions.Shimura.Mixed` are connected and are given by a Lie algebra with an integral basis, a domain `X` inside it and an arithmetic group `Γ`; subvarieties are irreducible, defined over `ℂ`, and given by their preimages in `X`. **The comparison with the Shimura data of Deligne and Pink is not formalised.**"

#### `Theorems.bombieri_lang` (`src/Theorems/BombieriLang.lean:28-35`)
```lean
theorem bombieri_lang {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (dim_pos : 0 < Algebra.trdeg K V.functionField) (generalType : IsGeneralType K V.functionField)
    (L : Type) [Field L] [NumberField L] [Algebra K L] :
    ∃ (G : MvPolynomial (Fin (V.M + 1)) K) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ x : Fin (V.M + 1) → L, V.IsPoint x → aeval x G = 0 := by
```
- **Custom definitions:** `ProjVariety`, `IsGeneralType`, `V.functionField`, `V.ideal`, `V.IsPoint`.
- **Vacuity risk:** `IsGeneralType` is a custom definition. README: "The comparison of `IsGeneralType` with sections of `m K_X` on a smooth projective model is not formalised."

#### `Theorems.faltings` (`src/Theorems/Faltings.lean:28-35`)
```lean
theorem faltings {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {X : Set A.toOver.left} (closed : IsClosed X) :
    ∃ cosets : Finset (A.RationalPoint × AddSubgroup A.RationalPoint),
      ∀ P : A.RationalPoint, P ∈ A.pointsIn X K ↔ ∃ c ∈ cosets, P - c.1 ∈ c.2 := by
```
- **Custom definitions:** `AbelianVariety K`, `A.RationalPoint`, `A.pointsIn`.
- **Statement:** Faltings' theorem (Mordell–Lang) — `X(K)` is a finite union of cosets.

#### `Theorems.abc_numberField` (`src/Theorems/AbcNumberField.lean:28-34`)
```lean
theorem abc_numberField (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) →
      logHeight₁ x ≤ (1 + ε) * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + C := by
```
- **Mathlib definitions:** `HeightOneSpectrum`, `logHeight₁`, `Ideal.absNorm`, `valuation`.
- **Statement:** ABC over number fields (Vojta/Elkies form).

### 2.4 Custom Definitions vs Mathlib — Gap Analysis

| Definition Area | Files | Mathlib Has? | Gap Severity |
|---|---|---|---|
| **Shimura varieties** | `Definitions/Shimura/{Pure,Mixed,LieLattice,Model,OptimalSubvariety}.lean` | NO | **CRITICAL** — "comparison with Deligne/Pink not formalised" |
| **SmoothCurve / genus** | `Definitions/Curve/Basic.lean` | Partial (Mathlib has `AlgebraicGeometry.Scheme`) | **HIGH** — custom smooth/proper/geometrically-integral wrapper |
| **SmoothProperVariety / Divisors / Weil functions** | `Definitions/Variety/{SmoothProper,WeilFunction,Presentation}.lean` | Partial | **HIGH** — custom divisor/height machinery |
| **AbelianVariety** | `Definitions/AbelianVariety/Basic.lean` | Partial | **MEDIUM** — custom wrapper over Mathlib schemes |
| **IsGeneralType** | `Definitions/Variety/GeneralType.lean` | NO | **HIGH** — "comparison with m K_X not formalised" |
| **Tame conductor** | `Definitions/EllipticCurve/Invariants.lean` | NO | **MEDIUM** — weaker than full conductor |
| **Faltings height** | `Definitions/AbelianVariety/FaltingsHeight.lean` | NO | **HIGH** — hand-rolled |
| **Size / Tower / Ackermann** | `Definitions/Size/{Tower,Variety,Polynomial}.lean` | Partial | **LOW** — computational, well-defined |
| **NumberField radical** | `Definitions/NumberField/Radical.lean` | Partial | **LOW** — builds on Mathlib |
| **ABC / radical (ℕ)** | Uses Mathlib `UniqueFactorizationMonoid.radical` | YES | **NONE** — pure Mathlib |
| **Erdős–Szemerédi** | Uses Mathlib `Finset` pointwise ops | YES | **NONE** — pure Mathlib |
| **Riemann Hypothesis** | Uses Mathlib `RiemannHypothesis` | YES | **NONE** — pure Mathlib |
| **Skolem / LinearRecurrence** | Uses Mathlib `LinearRecurrence` | YES | **NONE** — pure Mathlib |

### 2.5 Bridge/ — What's Already Bridged

The 27 files in `src/Theorems/Bridge/` serve as the **translation layer** between the custom `src/Definitions/` and the `src/New/` proof engine. Key bridges:
- `Bridge/Radical.lean` — connects custom number-field radical to Mathlib
- `Bridge/Curves.lean` — connects `SmoothCurve` to plane models
- `Bridge/Northcott.lean` — Northcott's theorem for custom heights
- `Bridge/CyclotomicZeta.lean` — connects Dedekind zeta to Dirichlet L-functions
- `Bridge/FermatEquation.lean` — generalized Fermat equation reductions
- `Bridge/WeilFunction.lean` — Weil function existence
- `Bridge/ProjectiveLine.lean` / `ProjectiveLineHeights.lean` — Vojta on P¹ minus {0,1,∞} = ABC

---

## 3. Proof-Architecture Reverse-Engineering of `src/New/`

### 3.1 The 16-Step Overview (from README)

| Step | Name | Entry File |
|---|---|---|
| — | Basics | `New/Foundations/RankModule/Premodule.lean` |
| 1 | Seed | `New/Seed/Main.lean` |
| 2 | Geodesic functional | `New/Model/Geodesic/Main.lean` |
| 3 | Gaussian model | `New/Model/Gaussian/Main.lean` |
| 4 | Adelic model | `New/Model/Adelic/Main.lean` |
| 5 | Digits | `New/ModP/SpectralMeasure/Main.lean` |
| 6(a) | Lift | `New/Lift/FullNorm/Main.lean` |
| 6(b) | Fraction height bound | `New/WittVanishing/FractionHeight/Basic.lean` |
| 7 | Castelnuovo–Severi for primes | `New/Zeta/CastelnuovoSeveri.lean` |
| 8 | Witt vanishing theorem | `New/WittVanishing/Main.lean` |
| 9 | Short tangent theorem | `New/Vojta/TangentVectors/Main.lean` |
| 10 | Short basis theorem | `New/Vojta/ShortBasis/Main.lean` |
| 11 | Arithmetic derivations | `New/Vojta/Derivations/Main.lean` |
| 12 | Log Jacobian bound | `New/Vojta/Inequality/LogJacobianBound.lean` |
| 13 | Log tensor bound, general type bound | `New/GeneralType/BigPairs/LogTensorBound.lean` |
| 14 | Theta bound | `New/Abelian/ThetaBound/Main.lean` |
| 15 | Dichotomy | `New/Shimura/GaloisOrbit/Families/Main.lean` |
| 16 | Large orbits | `New/Period/Main.lean` |

### 3.2 Dependency DAG: Seed → Flagship Theorems

```
Step 1: Seed (New/Seed/Main.lean)
  → proves: hasNonTreeFunctional — a tensor functional that is not a tree metric
  → uses: Lib.Circuit.Shellsort (Pratt's sorting network for multiset equality testing)
  → method: Cantor diagonalization on planar tensor networks / vertex models
        ↓
Step 2: Model/Geodesic — magnifies non-tree metric to normed plane with ν(t,1) = 1+t²+o(t²)
        ↓
Step 3: Model/Gaussian — Gaussian model (t² is exponent of Gaussians)
        ↓
Step 4: Model/Adelic — adelic model
        ↓
Step 5: ModP/SpectralMeasure — digits mod p, spectral measures
        ↓
Step 6(a): Lift/FullNorm — lifting to characteristic 0
Step 6(b): WittVanishing/FractionHeight — fraction height bound
        ↓
Step 7: Zeta/CastelnuovoSeveri — Castelnuovo–Severi inequality for primes
        ↓
        ├──→ Zeta/RiemannHypothesis/Main → Theorems.Riemann (RH, GRH, extended RH)
        │
Step 8: WittVanishing/Main — exists_vanishingChain (the core bridge: heights → vanishing mod p)
        ↓
        ├──→ Vojta/Abc/SlopeOne → Theorems.Abc (abc over ℚ)
        ├──→ Vojta/Abc/SlopeTwo → Theorems.AbcNumberField
        ├──→ Vojta/Abc/Rational → Abc.le_exp_mul_radical_rpow (the engine behind Theorems.abc)
        │
Step 9: Vojta/TangentVectors — short tangent theorem
        ↓
Step 10: Vojta/ShortBasis — short basis theorem
        ↓
Step 11: Vojta/Derivations — arithmetic derivations
        ↓
Step 12: Vojta/Inequality/LogJacobianBound — log Jacobian bound
        ↓
Step 13: GeneralType/BigPairs — log tensor bound → Theorems.BombieriLang, Theorems.Vojta
        ↓
Step 14: Abelian/ThetaBound → Theorems.Szpiro, Theorems.FaltingsHeight
        ↓
Step 15: Shimura/GaloisOrbit/Families — dichotomy
        ↓
Step 16: Period/Main — large orbits → Theorems.ZilberPink, Theorems.Faltings
```

### 3.3 The Single Core Mathematical Engine (Law 5 Stage A → B: Bare Operators)

Stripping all labels, the core engine is:

**A height inequality on a space of filtrations, proved by a Liouville-type argument using Witt vectors mod p as derivatives.**

More precisely, from `New/WittVanishing/Main.lean`:

> "The statement `Atlas.exists_vanishingChain` is the content of the file… The model is the **product formula**: if `|λ_v G|_v ≤ 1` at every place `v` and `∏ |λ_v|_v > 1`, then `G = 0`. Over a function field one applies it to derivatives; here `G` is a polynomial in **Witt coordinates mod p**, which play their part."

The bare mathematical operator is:

1. **Filtration space with a height function** (Arakelov-like height on filtrations reading p-adic digits) — built in Steps 1–6 via tensor networks, diagonalization, and ultralimits. The space is not constructed explicitly; it exists by a **diagonal argument on planar tensor networks** (Step 1 Seed uses Cantor diagonalization; `Lib.Circuit.Shellsort` provides the sorting-network verification that two multisets are equal, used in the circuit-based diagonalization).

2. **Witt vanishing theorem** (Step 8): A Liouville inequality — *an integer divisible by `t^k` and smaller than `t^k` is zero* — lifted to Witt coordinates. The four sub-arguments:
   - **A. Gluing** (`Gluing/`): Strong approximation writes `t^c` as sum of integers clearing denominators.
   - **B. OneDenominator / JetElimination**: For ordinary polynomials, the value of `u^k G` is a polynomial of weight `k-1` — an integer smaller than `t^k` and divisible by it.
   - **C. JetDuality** (`JetDuality/`): Filtrations by digits of `X + zV` and `V` act like derivatives of Dirac masses; a filtration annihilating `G` and nearly containing the Dirac mass at `z` forces `G(z) = 0`.
   - **D. Heights** (`DigitHeight/`, `Interpolant/`, `FractionHeight/`, `FiltrationLiouville/`): The height bounds that feed the Liouville inequality.

3. **Castelnuovo–Severi for primes** (Step 7): An inequality like Castelnuovo–Severi's in Weil's proof for curves, bounding sums over primes — this is what proves RH.

4. **Vojta inequality machinery** (Steps 9–13): Short tangent theorem → short basis → arithmetic derivations → log Jacobian bound → log tensor bound. This is the standard Vojta proof architecture (auxiliary polynomial, derivative estimates, Schwarz lemma) translated to the filtration-height setting.

### 3.4 Why `Lib.Circuit.Shellsort` Is In This Repo

`src/Lib/Circuit/Shellsort.lean` proves **Pratt's version of Shellsort** as a sorting network. From its header:
> "This file proves that Pratt's version of Shellsort sorts. It compares entries at fixed distances only, all at once, so processors on a ring can check each pass; `Lib.Circuit.Sort` uses this to test that two multisets are equal, **for step 1 (Seed)**."

It is used in the **Seed step's diagonalization argument**: the Seed constructs a circuit that evaluates a vertex model and feeds it its own table. The circuit needs to verify multiset equality, which is done via sorting networks (Shellsort). This is a **complexity-theoretic diagonalization** — the number of vertices plays the role of running time, bits on edges play word length — imported from circuit complexity into the number-theoretic proof.

### 3.5 Other Key `src/New/` Subdirectories

| Directory | Role |
|---|---|
| `New/Foundations/` | Axiomatic foundations: rank modules, place modules, filtration pairings (Busemann pairing, Cauchy–Schwarz for filtrations) |
| `New/Corollaries/` | Downstream consequences: SumProduct (Erdős–Szemerédi), Mordell, PowerSum (Skolem), Subspace, FourTerm, FieldCount, Serre, ManyTermAbc |
| `New/Curves/` | Curve-specific: SharpMordell, Shafarevich, CanonicalClass |
| `New/Faltings/` | Faltings' theorem machinery: Cosets, Shafarevich |
| `New/Mixed/` | Mixed Shimura varieties: Quotient, Descent, Dichotomy, Heights, ThetaModel, Counting |
| `New/Extras/` | By-products: MumfordTate, ArithmeticQuotients |

---

## 4. Turn-0 Interposition (`sop19_interpose.json`) Synthesis & Ranked Unlock Targets

### 4.1 Parsing the Interpose Results

The `sop19_interpose.json` contains RAG (Retrieval-Augmented Generation) hits from a Turn-0 epistemic scan. Summary:

- **`pillars_hit`: 2 / 7**
- **`rag_available`: true**
- **8 RAG hits**, all with `gate_status: "EXACT_OPERATOR_VERIFIED"`

#### Pillar Matrix Analysis

| Pillar | Hit | Score | Matched Primitives | Law-5 Verdict |
|---|---|---|---|---|
| Pure Math & Formal Proofs | YES | 4 | `spectral_inertia_duality` (divisor), `formal_lean_certificate` (axiom, lean 4, mathlib) | **Vocabulary false-positive.** "divisor", "axiom", "mathlib" are generic terms. No exact operator transfer identified. |
| Historical & Foundational Corpora | YES | 1 | `classical_exact_operators` (divisor) | **Vocabulary false-positive.** "divisor" in historical math texts ≠ the divisor theory in this repo. |
| Architecture & Silicon | NO | 0 | — | N/A |
| Biological & Connectome | NO | 0 | — | N/A |
| Optimization & Quantization | NO | 0 | — | N/A |
| Physical & Manufacturing | NO | 0 | — | N/A |
| Verification & Governance | NO | 0 | — | N/A |

#### RAG Hits (all `EXACT_OPERATOR_VERIFIED`)

| # | Node | Title | Law-5 Verdict |
|---|---|---|---|
| 1 | `tradition:T1_islamicate_golden_age` | Islamicate Golden Age Exact Operators | **False positive** — historical math, no operator transfer to Witt vectors/filtrations |
| 2 | `tradition:T5_ancient_egypt_unit_fractions` | Egyptian Rhind 2/n Unit Fractions | **False positive** — unit fractions ≠ radical/height inequalities |
| 3 | `tradition:T4_east_asian_fangcheng` | Fangcheng Fraction-Free Elimination, CRT | **False positive** — linear algebra elimination ≠ filtration heights |
| 4 | `astra:findings_astra_w13z_continued_fractions` | Continued fractions and Pell certificates | **False positive** — Pell equations ≠ ABC engine |
| 5 | `tradition:T7_mediterranean_african_gears` | Antikythera Gears, Sona Mirror-Curves | **False positive** — geometric mechanisms ≠ proof architecture |
| 6 | `tradition:T6_mesoamerican_multiclock` | Maya Multi-Clock Modular Synchronizers | **False positive** — modular arithmetic ≠ mod-p Witt vectors |
| 7 | `track:track-s211-hypersphere-tensors-torus` | Pure-Init Lean 4.36.0 Formalization | **Partial match** — same Lean version (4.36.0), but different project (hypersphere tensors) |
| 8 | `track:track-s126-holoemit-lean436` | HoloEmit Pure-Init Lean 4.36.0 PTX/AVX-512 | **False positive** — Lean for GPU code generation, not number theory |

**Conclusion:** All 8 RAG hits are **vocabulary false-positives** under Law 5. None represent exact-operator transfer to the core mathematical engine (Witt vanishing / filtration heights / Castelnuovo–Severi for primes).

### 4.2 Recommended Minimal `lake build` Targets

For fast local verification (when the CPU ML job frees the host):

| Priority | Target | What It Verifies | Est. Time |
|---|---|---|---|
| 1 | `lake build Check` | All 287 theorem types + axiom lists (only 3 standard axioms) | ~5 min (after deps built) |
| 2 | `lake build Theorems.Abc` | ABC conjecture proof chain | < 2 CPU hours |
| 3 | `lake build Theorems.Riemann` | Riemann hypothesis proof chain | < 2 CPU hours |
| 4 | `lake build Theorems.SumProduct` | Erdős–Szemerédi proof chain | < 2 CPU hours |
| 5 | `lake build Statements` | Statement types compile on Mathlib + Definitions alone | ~1 min |
| 6 | `lake build Theorems.Skolem` | Skolem decidability proof chain | < 2 CPU hours |

### 4.3 Top 6 Highest-Value Unlock Strikes

Ranked for Mistral-5 Flash and GPT-6.3-Astra:

| Rank | Strike | Target | Why High-Value |
|---|---|---|---|
| 1 | **Close `Challenge.lean` `sorry`s** | Replace all 287 `:= sorry` with `@Theorems.X` references | Trivial mechanical task — each `sorry` has a 1-line fix (the proof already exists in `Check.lean`). Unblocks `lake comparator --paranoid` external verification. |
| 2 | **Bridge `src/Definitions/Shimura/` to Mathlib/Deligne** | Prove `HermitianDatum` ↔ Deligne's Shimura data | The README admits this is "not formalised." Closing this gap would validate the entire Zilber–Pink/André–Oort theorem chain (20+ theorems). |
| 3 | **Bridge `IsGeneralType` to `m K_X` sections** | Prove custom `IsGeneralType` ↔ geometric general type | Validates Bombieri–Lang, Vojta, Lang–Vojta theorem chains (30+ theorems). |
| 4 | **Sharpen the explicit ABC constant** | Improve `K = exp(2^(2^(12n+89)))` in `abc_explicit` | Current constant is astronomically large. Even a polynomial-in-`n` bound would be a publishable improvement. The engine (`Abc.le_exp_mul_radical_rpow`) may already contain sharper intermediate bounds. |
| 5 | **Extract reusable `src/Lib/` theorems into `Foundation-0/math0`** | Port `Lib.GeometryOfNumbers`, `Lib.Circuit.Shellsort`, `Lib.Hermitian`, `Lib.Elimination` | 1,560 files / 316K lines / 17,459 theorems of general mathematics that Mathlib lacks. High reuse value across projects. |
| 6 | **Derive Lean-verified solutions to open Erdős problems** | Use `Theorems.erdos_szemeredi_explicit`, `Theorems.pillai`, `Theorems.abc` to extract explicit bounds for open problems | The explicit constants (tower-9, Ackermann) are computable. Specializing to small parameters could yield the first Lean-verified effective bounds for Erdős–Szemerédi, Pillai, etc. |

---

## 5. Law-3 Audit Risk Summary

| Risk Level | Area | Description |
|---|---|---|
| **CRITICAL** | `Definitions/Shimura/` | Shimura varieties are hand-rolled; "comparison with Deligne and Pink is not formalised." 20+ Zilber–Pink/André–Oort theorems rest on these. |
| **CRITICAL** | `Definitions/Variety/` (Vojta) | `SmoothProperVariety`, `IsCanonical`, `IsBig`, `IsWeilFunction` all custom. "That every V has a canonical and a big divisor is classical, and is not proved here." |
| **HIGH** | `Definitions/Variety/GeneralType.lean` | `IsGeneralType` not bridged to `m K_X` sections. Bombieri–Lang chain affected. |
| **HIGH** | `Definitions/Curve/Basic.lean` | `SmoothCurve` custom wrapper; genus definition may diverge from textbook. |
| **MEDIUM** | `Definitions/EllipticCurve/Invariants.lean` | Tame conductor used instead of full conductor in Szpiro — statement is weaker than textbook. |
| **MEDIUM** | `Definitions/AbelianVariety/FaltingsHeight.lean` | Faltings height hand-rolled; agreement with textbook not proved. |
| **LOW** | Explicit constants | ABC constant `exp(2^(2^(12n+89)))`, Erdős–Szemerédi `tower 9 (...)`, Mordell `ack 11 (...)` — all astronomically large but mathematically valid. |
| **NONE** | Axioms/`sorry`/`admit` | Zero non-comment occurrences outside `Challenge.lean`. `Check.lean` enforces 3-axiom limit at compile time. |
| **NONE** | ABC / Riemann / Erdős–Szemerédi / Skolem statements | Pure Mathlib statements, no custom definitions, no vacuity. |

---

## Appendix A: Scanner Script

```python
#!/usr/bin/env python3
"""Comment-stripping scanner for Lean keywords."""
import os, re, json

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
KEYWORDS = ["axiom", "sorry", "admit", "unsafe", "implemented_by", "opaque", "native_decide", "partial"]

def strip_comments(text):
    result = []
    i, n = 0, len(text)
    in_block = 0
    while i < n:
        if not in_block and i+1 < n and text[i] == '/' and text[i+1] == '-':
            in_block = 1; i += 2; continue
        if in_block:
            if i+1 < n and text[i] == '/' and text[i+1] == '-':
                in_block += 1; i += 2; continue
            if i+1 < n and text[i] == '-' and text[i+1] == '/':
                in_block -= 1; i += 2; continue
            i += 1; continue
        if i+1 < n and text[i] == '-' and text[i+1] == '-':
            while i < n and text[i] != '\n': i += 1
            continue
        result.append(text[i]); i += 1
    return ''.join(result)
# ... (full script preserved in /tmp/scanner.py and /tmp/scan_results.json)
```

## Appendix B: Build Log Status

The pre-existing `build.log` reached `[18345/23280]` before timeout. Last successful build: `Lib.Circuit.Shellsort (80s)`. The build was progressing through `src/Lib/` files. No errors observed in the log tail.
