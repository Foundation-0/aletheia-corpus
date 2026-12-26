# SUBQ EXCAVATION BLUEPRINT — `1337isnot1337/bsd-further`

Checkout: `scratch/portals/bsd_further_1337/repo`, HEAD `7dea51c0` (main; the nano audit used `c6d510e4`, not present in this clone). Toolchain `leanprover/lean4:v4.34.1`, Mathlib pinned `d13f23b7`. No `lake build`/`lake update`/`lake exe cache get` was run in this session; the warmed `.olean` tree (`9,590` oleans, build log at `9581/9803`) was only read.

## 1. Architecture of `bsd-further`

Scale: 14,083 `.lean` files, ~1.93M lines (STATUS.md: 14,071 reachable modules, 1,933,705 lines after a 7.43% reduction from upstream). It is a Mathlib-based development, not Pure-Init.

### 1.1 The Weak BSD proof chain (`OAI/NumberTheory/BSD/WeakBSD.lean`, 133 lines)

Endpoint: `WeierstrassCurve.Affine.Rat.weakBSD : NumberField.WeakBSD E` for `E : Affine ℚ` `[E.IsElliptic]`. The statement (`WeakBSD`):

- `HasMeromorphicContinuation E L := Meromorphic L ∧ ∀ s, 3/2 < s.re → L s = E.LSeries s`
- `NumberField.WeakBSD E := ∃ L, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`

The proof is a four-stage composition:

1. `RankCircuits.LT.modularity E` → an `Atlas A` plus `hp : ∀ q, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q` (modularity supplies the modular form; `hp` is the local-polynomial transport hypothesis).
2. `BSD.RADCOM.C09.Energy.Elliptic.continuation hA hp` → `L` with `hL : RankCircuits.HW.IsLFunction E L`, agreement `hseries` with `E.LSeries` on `Re s > 3/2`, and a growth estimate (discarded).
3. `BSD.RADCOM.Join.arithmetic E _ L hL` → `(a, ha : analyticOrderAt L 1 = a, hr : (a : Cardinal) ≤ rank E.Point)`.
4. `BSD.rank_lower BSD.RADCOM.Join.LowerShort E L hL a ha` → `(a : Cardinal) ≤ HW.pointRank E`; combined with `hr` by `le_antisymm`, then `Module.finrank_eq_of_rank_eq h` and `meromorphicOrderAt_eq` finish.

`atlas_tune` (private, lines 38–59) transports local polynomials at every prime: it rewrites `E.LFunction` to `A.tune` through `A.coeff_euler (primesEquiv (R := 𝓞 ℚ))`, using the `adicCompletion` residue-field equivalence (`Nat.card_zmod`) and `EC.localPair_transport` at each place. `rank_lower` (lines 63–79) finds a short Weierstrass model `W` (`HW.exists_short`), maps it to an integral `RADCOM.Curve C`, and converts an `a`-dimensional independent family `P` from `RADCOM.LowerShort` into a cardinal rank lower bound via `Module.le_rank_iff`.

Comparator: exactly one code-level `sorry` in the repo, at `ComparatorChallenges/BSD.lean:57` (`WeierstrassCurve.Affine.Rat.weakBSD` in the independent challenge copy). It is intentional, is never imported by the solution, and is not a proof gap. No `axiom`, `native_decide`, or top-level `unsafe`; 203 `partial def`s are all meta/tactic parsers (`RankCircuits/XTrop`, `XL/Silk`, `RADCOM/C02/Dusk/Buy.lean`). `checks/Proof.lean` and `checks/Density.lean` run `Lean.Util.CollectAxioms` and fail unless the allowlist is `[propext, Classical.choice, Quot.sound]`.

### 1.2 `RADCOM.C02.Witt` and `Witt.Chains` (exact-operator length calculus)

`Ainf p := W p (Cp p)` (`RankCircuits/WBase.lean:239`) is a Witt-vector ring, and everything in `BSD/RADCOM/C02/Witt/*` is linear algebra over it. `Witt/Base.lean` defines:

- `Length.Kills (L U : Submodule (Ainf p) M) (w : ℝ) := ∀ x ∈ U, theta p w • x ∈ L` (kill the subquotient by `θ(w)`),
- `Length.Gen L x y := ∃ a : Ainf p, y - a • x ∈ L` (divisibility modulo `L`),
- `structure Layer (tight : Prop) (L U : S) (v : ℝ) : Prop` with `le`, `total` (uniseriality: any two elements of `U` are `Gen`-comparable mod `L`), `nonneg`, `kills`/`lower` (the weight `v` is the exact infimum scalar depth killing the layer), and `strict` (tight mode: cyclic of annihilator `(p, θ(v))`, tested by `W.Deep 1 v`),
- `inductive Chain (tight : Prop) (L : S) : S → ℝ → Prop` with `refl : Chain tight L L 0` and `step : Chain tight L U a → Layer tight U V b → Chain tight L V (a+b)`.

`Witt/Chains.lean` (268 lines, `public import ...Witt.Layer`) is the chain algebra:

- `Chain.le`, `nonneg`, `kills` (a chain of weight `a` kills every attained weight `b > a`), `trans`, `loose` (tight → loose), `fg_iff` (in tight mode, finite generation transports across the chain).
- `structure Link L U L' U'` (isomorphism of subquotients witnessed by a relation `rel : M → N → Prop` with `mem/mem'`, `hit/hit'`, additivity, `Ainf`-linearity, and `low : rel x y → (x ∈ L ↔ y ∈ L')`).
- `Link.symm`, `zero`, `sub`, `gen`, `kills`, `layer` (a `Layer` transports across a `Link`), `eq` (if `L = U` then `L' = U'`), `cut` (any intermediate `V` lifts to `V'` splitting the link), `chain` (a whole chain transports).
- `Link.linear`, `image`, `swap` (construction of links from linear maps).
- `Chain.cut` (Schreier refinement: given `V ≤ U`, split a chain into `L ⊔ V` and `L ⊔ V → U` with additive weights, with the f.g. check `tight → V.FG`),
- `Chain.loose_cut`, `Chain.layer_eq`, `Chain.unique_loose`, `Chain.unique` (**the length of a chain between fixed endpoints is independent of the filtration**).

This is an exact-operator length/valuation theory (uniserial layers over a Witt ring, with a uniqueness theorem). It is the natural formal home for any rank/valuation wall statement expressed as a filtration.

### 1.3 `HeckeWeil`, `RankCircuits`, `RADCOM.C15`, `TensorRate`

- `HeckeWeil/*` is the analytic/modular side: `AR/*` (e.g. `AR.TitsMetric`, `AR.Rayed`), `T/*` (`T.Norm.Kron`, `T.Width.Hub`, `T.Core.Local`), `M`, `Money`, `Prism`, `Information`, `Window`, `Flats`. It supplies the Hecke/modular-form and L-function infrastructure consumed by `RankCircuits.HW.Model`, `RankCircuits.LT.Coda`, `RankCircuits.XL.Classic.Song` and `RADCOM.C09.Energy`.
- `RankCircuits/*` is the combinatorial/arithmetic engine: `Analytic/HW` (rank model), `LT` (modularity/continuation), `XL/Classic` (Fricke/score formulas), `W*` (`WBase`, `WAction`, `WCompiler`, `W.Slope`, `WAPI`), `XTrop` and `XL/Silk` (meta-level tropical solvers, source of all `partial def`s), `Bose`, `Chip`, `Cash`, `Aero`, `Virtual`. Draft PR #4 `shared-costs` mainly deletes `RankCircuits/Virtual/*` pricing modules.
- `RADCOM/C15/SmallPolynomial.lean` (222 lines) is a self-contained probabilistic-method module importing only four Mathlib files. It defines `structure SmallPolynomial (S : Finset Nat.Primes) (L h : ℕ) (f : ℤ[X]) : Prop` (`h_pos`, `dvd`, `ne_zero`, `degree`, coefficient bound `|f.coeff i| ≤ exp (8h)`, and a congruence of the homogenized polynomial modulo `(X₁X₀^q − X₀X₁^q)` and `q^...`), then `mass`, `transcript`, `homogenize_pow`, `congruence_of_transcript_eq`, `fewer_codes`, `build`, and `exists_many`.
- `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean` (107 lines) imports `PriceLaws` and Mathlib's Behrend module. `Triple.pull` restricts the three-edge tensor to a Behrend 3-AP-free set via `Layout.res_pull`; `Triple.tri` proves `2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)` by a limit passage: `rothNumberNat_spec` gives a 3-AP-free `s ⊆ range n`, the Behrend lower bound gives `s.card` large, the combinatorial restriction gives `w * bits (Fin n × s) ≤ D * bits (Fin 3n)`, and logarithms plus `linarith` pass to the limit.

## 2. Issue #1 feasibility & line-by-line patch plan (`C15/SmallPolynomial.lean`)

Target: `private lemma mass` at lines 32–62. Signature (must not change):

```lean
private lemma mass {P : Nat.Primes → Prop} (hP : ∀ᶠ q in cofinite, P q) (L : ℕ) :
    ∃ S : Finset Nat.Primes, (∀ q ∈ S, P q) ∧
      (∑ q ∈ S, Real.log q.val / q.val) ∈ Set.Icc ((L:ℝ) ^ 2) (L ^ 2 + 1 : ℝ)
```

Feasibility: **high**. The issue is explicitly self-contained; the warmed cache has already built this module successfully (`build_smallpoly.log`: `[2418/2418] Built OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial (4.5s)`). The only consumers are in the same file (`exists_many` line 215) plus downstream `C15` importers, so replay is cheap.

### Patch plan

Keep lines 32–36 (statement, `classical`, `w`). Replace the `by_contra!` block (lines 37–62) with a forward greedy argument in three lemmas:

1. **Divergence of `w`** (reuse current lines 58–62, reversed). Prove `hdiv : ¬ Summable w` where `w q = Real.log q.val / q.val`: if `Summable w`, then `Summable (fun q => 1 / (q.val : ℝ))` by `hw.of_nonneg_of_le` with `1/q ≤ (log 2)⁻¹ * w q` (from `q ≥ 2` and `Real.log_le_log`), contradicting `Nat.Primes.not_summable_one_div`.
2. **Finite `P`-supported set with large sum.** Suppose every `T` with `T ⊆ P` has `∑_{q∈T} w q ≤ B` (`B = L²`). Then the partial sums of `fun q => if P q then w q else 0` are bounded by `B`, and `summable_of_sum_le` (needs pointwise nonnegativity, from `q ≥ 2`) gives summability, hence `Summable w` by `congr_cofinite` using `hP` (cofinite). Contradiction. Hence `∃ T, (∀ q ∈ T, P q) ∧ B < ∑_{q∈T} w q`.
3. **Greedy stopping lemma** (new, ~12 lines): for a finite `T` and `B : ℝ` with `B ≤ ∑_{q∈T} w q` and `∀ q ∈ T, 0 ≤ w q ∧ w q ≤ 1`, there is `S ⊆ T` with `∑_{q∈S} w q ∈ Set.Icc B (B+1)`. Induction on `T`:
   - `T = ∅`: `B ≤ 0` forces `B = 0`; take `S = ∅`.
   - `T = cons q T'`: if `B ≤ ∑_{T'} w`, apply the induction hypothesis. Otherwise `∑_{T'} w < B`; then `∑_{T} w = ∑_{T'} w + w q < B + 1` (using `w q ≤ 1`), so `S = T` works since `B ≤ ∑_{T} w` by hypothesis and `∑_{T} w < B + 1`.
   `w q ≤ 1` is `Real.log_le_self` after `div_le_one`; `0 ≤ w q` from `q ≥ 2`.
4. **`L = 0` case:** `B = 0`, `S = ∅` gives `∑ = 0 ∈ Icc 0 1`; handle with `rcases Nat.eq_zero_or_pos L` first.
5. Assemble: `hP` + step 2 give `T`; step 3 gives `S`; return `⟨S, hS, hmem⟩`.

Before writing Lean, search pinned Mathlib for an existing bounded-subset-sum lemma (e.g. a `Finset.exists_subset_sum_mem_Icc`-style result); if present, step 3 collapses to one call and the patch is a net line reduction. If not, the patch is ~35 lines replacing 26 and its value is clarity plus removal of the intertwined contradiction, not line count. Keep `mass` private, keep `exists_many` unchanged, and re-run `checks/Proof.lean`.

## 3. Issue #2 feasibility & line-by-line patch plan (`TensorRate/Triangle.lean`)

Target: `public lemma tri` at lines 70–103, specifically the extraction at lines 83–88 and the re-derivation of `logS` at line 98. Signature (must not change):

```lean
public lemma tri (p : LabelPrice K S) (a : Fin 3 → S) :
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)
```

Feasibility: **high**; the module is small and all imports (`PriceLaws`, `Mathlib...Behrend`) are warmed.

### Patch plan

1. Insert after line 68 (`open Real Filter Topology`):

```lean
private lemma behrend_log {n : ℕ} (hn : 1 < n) :
    ∃ s : Finset ℕ, (s : Set ℕ) ⊆ Finset.range n ∧ ThreeAPFree (s : Set ℕ) ∧
      0 < s.card ∧ Real.log n - 4 * Real.sqrt (Real.log n) ≤ Real.log s.card
```

2. Proof: `obtain ⟨s, hs, card, free⟩ := rothNumberNat_spec n`; refine `⟨s, hs, free, ?_, ?_⟩`.
   - Positivity: rewrite `card`; `Behrend.roth_lower_bound` gives `(n:ℝ) * exp (-4√(log n)) ≤ s.card`; the left side is positive (`exp_pos`, `hn`).
   - Log bound: the same lower bound, then `Real.log_le_log` (positivity of both sides) and `Real.log_mul`, `Real.log_exp` to turn `log (n * exp (-4√(log n)))` into `log n - 4√(log n)`.
3. In `tri`, replace lines 83–88 (`obtain ⟨s, hs, card, free⟩` … `Nonempty`) with

```lean
  obtain ⟨s, hs, free, spos, logS⟩ := behrend_log (n := n) (by omega)
```

   keeping `have hn' : 0 < n := by omega` and `have : NeZero n := ⟨hn'.ne'⟩` and deriving `Nonempty (s : Type)` from `spos`. Delete the `large`/`logS` lines 84–88 and line 98 (`rw [log_mul ..., log_exp] at logS`), since `logS` is now already in the exact form consumed by the final `linarith`.
4. Re-elaborate the `linarith only [h, mul_le_mul_of_nonneg_left logS ...]` step; coercions (`s.card` vs `(s.card : ℝ)`) and the `log_mul` side conditions are the only likely breakage. This is isolation of the existing quantitative Behrend input, not a new asymptotic constant.

## 4. Zero collision with Draft PR #4 `shared-costs`

At the recorded refs in this checkout (`origin/main` = `7dea51c0`, `origin/shared-costs` = `ffdb469a`), `git diff --stat origin/main...origin/shared-costs` for each of `C15/SmallPolynomial.lean`, `TensorRate/Triangle.lean`, `BSD/WeakBSD.lean`, `BSD/AtlasEuler.lean`, `RADCOM/C02/Witt/Chains.lean` is **empty**. PR #4 changes 267 files, mostly deleting `RankCircuits/Virtual/*` pricing modules. This is a textual check at fixed refs only, not integration compatibility with future branch state; a fresh check is required before proposing.

## 5. Law-5 evaluation of unique high-value bridges

Law 5 discipline used here: a bridge is labelled EXACT only for algebra that can be kernel-checked from definitions; anything depending on analysis, geometry, finiteness of Sha, RH, or an unproved identification is HYPOTHESIS and cannot be smuggled into a PR title or theorem statement.

### Terra bridge 1: rank sensor vs leading-term sensor (`BSD/LeadingTerm/SensorSeparation.lean`)

- **Proven exact algebra:** over a field, for `g` with `g 0 ≠ 0`, `(g * f)' / (g * f) = f'/f` and the leading coefficient `c_r` scales by `g 0`. Both are formal-power-series facts (`derivative_mul`, `div`), testable with `f = z^r`, `g = 2`.
- **Unproved hypotheses:** meromorphic order/leading-coefficient identification for `E.LSeries`; `c_r ≠ 0`; the smoothed explicit-formula observable with error `Z₂/T² + 2e^{-T}/T²` (RH-dependent); convergence, normalization, bad Euler factors and zero-sum hypotheses. These are exactly the analytic inputs #284 models, not results of weak BSD.
- **Verdict:** EXACT algebra is a safe standalone lemma; the analytic theorem must be stated conditionally with every hypothesis explicit. Do not claim strong BSD.

### Terra bridge 2: lattice index and isogeny factors (`BSD/LeadingTerm/HeightIndex.lean`)

- **Proven exact algebra:** for a quadratic form `q` with Gram matrix `G`, `4 det G = q(e₁+e₂) q(e₁−e₂) − (q(e₁) − q(e₂))²` (expand `q(e₁±e₂) = q₁+q₂±2b`), and `det(MᵀGM) = det(M)² det G`. Both are checkable linear algebra.
- **Unproved hypotheses:** isogeny invariance of the full `Reg·|Sha|` quotient requires period, Tamagawa, torsion and index laws; #286's `v₂(Q'/Q) = −1` concerns its separately defined `Q` and **must not** be identified with the full BSD quotient without checking definitions/orientations. Cassels–Tate and Selmer-ratio statements are hypotheses, not consequences of weak BSD; finiteness of Sha, rationality and the analytic-to-height comparison remain open.
- **Verdict:** EXACT determinant algebra; everything about BSD quotients is conditional.

### Terra bridge 3: degree-three defect as guarded interface (`BSD/AtlasEuler/SymSquareDefect.lean`)

- **Proven exact algebra:** for `p,a,b : ℤ` with `b = a² − p` and `a² ≤ 4p − 3`: `4p − a² = 3p − b ≥ 3`; `a² ≥ 0` gives `b ≥ −p`; `b ≤ 3p − 3`; and `(1 − pY)(1 − (a² − 2p)Y + p²Y²) = 1 − bY + pbY² − p³Y³` (Sym² local factor with Frobenius trace `b = a² − p`).
- **Unproved hypotheses:** that `AtlasEuler`'s quadratic local factors are symmetric-square factors (Terra explicitly warns not to infer this); the Hasse input `a² ≤ 4p − 3` for the actual curve; a degree-three local-factor adapter; the corrected CM moments `(0,2,3,10)` apply to a specified normalized trace distribution, not automatically to the `RankCircuits` price measure; the Hodge key does not replace the Behrend step in `Triple.tri`.
- **Verdict:** EXACT test vectors; the adapter and Hasse input are separate tasks.

### Our studies #284/#285/#286/#287

- **#284 (Weak BSD / Fable 5.2 deobfuscation & obstruction peel):** the exact part is the scale invariance of `L'/L` and the leading-coefficient scaling used in bridge 1; the smoothed `1/log n` observable with RH-dependent error is an unproved analytic hypothesis. No exact-operator link to `Witt.Chains`.
- **#285 (Sym² E spectral defect, Tate dim = 3 Hodge-primitive key):** the exact part is the local algebra of the Sym² defect and the fixed-line obstruction (pointwise Frobenius-invariant lines cannot be upgraded to a global invariant without a compatibility theorem); identifying the width in `Triple.tri` with a Frobenius trace or Hodge-primitive lattice is unproved. No exact-operator link to `Witt.Chains`.
- **#286 (Strong BSD p-adic valuations, Cassels–Tate, Kodaira–Tamagawa, Weil-étale barrier):** exact only for the small `v₂(Q'/Q)` identity and index algebra; all global statements (Sha finiteness, Cassels–Tate pairing, Weil-étale cohomology barrier) are hypotheses. No exact-operator link to `Witt.Chains`.
- **#287 (Anti-Holospheric Cancellation Dichotomy):** describes an exact decoder/erasure boundary; no concrete `bsd-further` module or caller was identified for it, so it stays a research note, not a bridge.

### #288 and `RADCOM.C02.Witt.Chains`: genuine exact-operator link?

`Witt.Chains` is a length theory for `Ainf p = W p (Cp p)`-modules: a `Chain` is a filtration by uniserial `Layer`s with exact real weights, and `Chain.unique` proves the total weight between fixed endpoints is filtration-independent. The only genuine, non-smuggling link to our #288 Witt-jet rank wall is the following conditional interface:

- **EXACT target theorem:** given a `Chain tight L U a` whose layers are a jet filtration of a Witt module, `Chain.unique` gives a well-defined rank/valuation wall `a` independent of the chosen filtration, and `Chain.kills` gives the lower bound against every attained weight.
- **Unproved hypothesis (must be a hypothesis, never hidden):** that the #288 jet filtration actually instantiates `Layer` for a given `p` and weights, i.e. uniseriality `total`, exact `kills`/`lower`, and the strict/annihilator condition in tight mode. Nothing read in this session proves that; the `Chains` API is about abstract submodules, not jets.
- **What is smuggling and must be refused:** stating "the Witt-jet rank wall equals the RADCOM chain length" or "the sub-22/3 projective `abc` slope is a `Chain` weight" without the `Layer` instance and the constant comparison. The shared word "Witt" is not an operator identity.
- **Verdict:** a real interface (module `BSD/RADCOM/C02/Witt/JetRankWall.lean`), but rank lower than the two issue PRs because it needs an unproved instantiation.

## 6. Ranked Top 2 PRs

### PR 1 (recommended): Issue #1 — rewrite `mass` (`OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial`)

- Module/file: `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`, lines 32–62 (private `mass`); `exists_many` unchanged.
- Theorem contract: `mass` signature exactly as above; `exists_many` exactly as at lines 210–218.
- Why first: issue-labelled `good first issue`/`help wanted`, zero Mathlib-wide dependencies (4 imports), already compiled in `4.5s` / `2418 jobs` against the warmed cache, and zero textual conflict with PR #4.
- Compile-verify: `lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial` (warmed cache; expect <1 min), then replay `C15` importers and `lake env lean checks/Proof.lean` for the axiom allowlist. Estimated total <5 min on this host; no `lake update`/cache get needed.
- Risk: the greedy induction may not be shorter than the current 26 lines unless Mathlib has a bounded-subset-sum lemma; search pinned Mathlib first.

### PR 2 (recommended): Issue #2 — isolate `behrend_log` from `Triple.tri` (`OAI.NumberTheory.Transcendence.TensorRate.Triangle`)

- Module/file: `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`, new private `behrend_log` and lines 83–98 rewired; `Triple.tri` and `Triple.pull` signatures unchanged.
- Theorem contract: `behrend_log {n : ℕ} (hn : 1 < n) : ∃ s : Finset ℕ, (s : Set ℕ) ⊆ Finset.range n ∧ ThreeAPFree (s : Set ℕ) ∧ 0 < s.card ∧ Real.log n - 4 * Real.sqrt (Real.log n) ≤ Real.log s.card`.
- Why second: single-module focused build, all imports warmed, and zero textual conflict with PR #4; it is an isolation of an existing quantitative input, not a new constant, so review risk is low.
- Compile-verify: `lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle` (warmed; expect seconds to ~1 min), replay `TensorRate` callers, `#print axioms Triple.tri`, and `checks/Density.lean`/`checks/Proof.lean` as applicable. Estimated <5 min.
- Risk: coercion/`linarith` breakage in the final log passage; the rest of `tri` should be untouched.

Rank 3+ (not proposed as PRs yet): the Witt `JetRankWall` interface (needs the `Layer` instantiation), then `SensorSeparation` / `HeightIndex` / `SymSquareDefect` as exact-algebra companion lemmas with conditional analytic theorems. PR #4 `shared-costs` is a review/merge candidate, not a PR to write; it is still draft and STATUS.md says the full replay is missing, so merging it as-is would land statically-checked deletions.
