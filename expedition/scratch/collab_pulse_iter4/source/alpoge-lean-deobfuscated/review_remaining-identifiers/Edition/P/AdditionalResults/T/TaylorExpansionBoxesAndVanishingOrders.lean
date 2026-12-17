/- Reading edition
Uses Taylor-type power series embeddings to define leading-exponent sets and box
conditions, relates vanishing orders of linear combinations to algebraicity, and states
dimension-growth, stability and box-construction properties of derivation spaces.
-/

import P.AdditionalResults.U.UniformBoundsDeductionPipeline
import P.AdditionalResults.U.UniformGenerationAndNonDominatingCovers
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter Module MvPowerSeries
section cmFieldPropertiesProof
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure IsTaylorExpansion (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends TranscendenceBasisWithDualDerivations t D where
  const : ∀ f, constantCoeff (τ f) = f
  shiftDerivation : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def filteredWindow {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def filteredSeriesSet (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = filteredWindow τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), IsTaylorExpansion (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ filteredSeriesSet τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def HighOrderVanishingAlgebraic (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (filteredWindow τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def OrderBoundOnPowers (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ filteredSeriesSet τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def leadingExponents [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ filteredSeriesSet τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def growthRate (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def RatiosGenerate (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def inWidth (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := weightedDerivationSpace D m fun _ => 1
variable (k K) in
def HasNonzeroTaggedElement (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), TranscendenceBasisWithDualDerivations (k := k) z D ∧ ∃ g ≠ 0, TaggedIndex D m (fun O => (ht z O)⁻¹) g
end cmFieldPropertiesProof
def ForBoundedPolynomialFamilies (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  PrimeDefects fun k F K _ _ _ _ _ _ => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → ∀ q t D τ U, IsTaylorExpansion t D τ → U.FG → p k F K q τ U
def ForAllSelfFramedSubmodules (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  ForAllFieldExtensions fun k K _ _ _ => FinitenessOverClosure k K → ∀ n t D τ U, IsTaylorExpansion t D τ → U.FG → p k K n τ U
def TaylorExpansionProperties : Prop := (ForAllDerivationBases fun _ _ _ _ _ _ _ _ t D => (∃ τ, IsTaylorExpansion t D τ) ∧ ∀ τ, IsTaylorExpansion t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  ForBoundedPolynomialFamilies fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), filteredWindow τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def TaylorVanishingSymmetry : Prop := ForAllFieldExtensions fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), IsTaylorExpansion (k := k) t D τ → IsTaylorExpansion (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def PowerDimensionGrowth : Prop := ForAllFieldExtensions fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def ZetaTheory : Prop := ForBoundedPolynomialFamilies fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (leadingExponents τ (U : Set K)) ∧ (∀ s ∈ filteredSeriesSet τ (U : Set K), s ≠ 0 → ∃ γ ∈ leadingExponents τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ leadingExponents τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (leadingExponents τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def VanishingOrderBounds : Prop := ForAllSelfFramedSubmodules fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ filteredSeriesSet τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, OrderBoundOnPowers τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ filteredSeriesSet τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ OrderBoundOnPowers τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ filteredSeriesSet τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def RelativeScaledBasisBound : Prop := ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, FinitenessOverClosure F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def HighOrderVanishingDescent : Prop := ForAllSelfFramedSubmodules fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ filteredSeriesSet τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ FinitenessOverClosure F K ∧
  ∀ q (t : Fin q → F) D τ', IsTaylorExpansion (k := k) t D τ' → HighOrderVanishingAlgebraic τ' U a ∧ ∀ T, OrderBoundOnPowers τ U T → OrderBoundOnPowers τ' U T
def VanishingSeriesGenerateIdeal : Prop := ForBoundedPolynomialFamilies fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, HighOrderVanishingAlgebraic τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ filteredSeriesSet τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def FilteredOrderCountingBound : Prop := ForBoundedPolynomialFamilies fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → RatiosGenerate k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ filteredSeriesSet τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (leadingExponents τ ((U ^ (3 * j) :) : Set K)).Finite →
    growthRate F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (leadingExponents τ ((U ^ (3 * j) :) : Set K)).ncard * growthRate F ((U ^ (3 * j) :) : Set K)
def UniformBoxFromLargeDimension : Prop := ∀ n₀, ∃ c, ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → RatiosGenerate k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ FinitenessOverClosure F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def BoxConstructionAssembly : Prop := DualDerivationsAndJacobianChange → TaylorExpansionProperties → PowerDimensionGrowth → ZetaTheory → VanishingOrderBounds → HighOrderVanishingDescent → VanishingSeriesGenerateIdeal → FilteredOrderCountingBound → UniformBoxFromLargeDimension
def BoxStabilityProperties : Prop := PrimeDefects fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def DerivationSpaceBaseChange : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => FinitenessOverClosure k K → GridBoundary F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := F) (j ∘ z) D' → inWidth D' m = span F (j '' inWidth D m)
def DerivationSpaceProperties : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ m, (inWidth D m).FG ∧ (∀ m', inWidth D m * inWidth D m' ≤ inWidth D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', TranscendenceBasisWithDualDerivations (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ inWidth D m ↔ c ^ m * g ∈ inWidth D' m) ∧ (HasNonzeroTaggedElement k K m ↔ inWidth D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ inWidth D m, ∃ g' ∈ inWidth D m, a = g / g'}) K) ∧
  (HasNonzeroTaggedElement k K m → (∀ j > 0, HasNonzeroTaggedElement k K (j * m)) ∧ Box k K (inWidth D (Fintype.card σ * m) : Set K) 1) ∧ (GeneralType2 k K → ∃ m > 0, inWidth D m ≠ ⊥ ∧ RatiosGenerate k (inWidth D m : Set K))
end UniformBounds2
