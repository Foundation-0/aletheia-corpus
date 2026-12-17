/- Reading edition
Defines the hypothesis package for a lifted family of period points along a disc, together
with the bounded-projector, admissibility, complexity-propagation and generator-invariance
statements used in the main reduction.
-/

import P.Siegel.R.ReductionDependencyStatements
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def imaginaryCornerShift (lam : ℝ) (w : Point3 (g + r)) : CoordinateFamily (g + r) := sym w + idempotent_combination_mul g (-((lam : ℂ) * I) • (1 : CoordinateFamily r))
structure ArcReductionData {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* SubFamily (g + r)) (π : Γ →* SubFamily g) (𝒯 : Set (CoordinateFamily (g + r))) (A : Set Γ)
    (a : SubmoduleReindexing (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ siegelBlockMatrices g r
  rho_spec : ∀ γ, FixesLowVectors (ρ γ) ∧ (π γ).1 = castBlock (ρ γ).1
  diagonal_equalizer_stable : ∀ γ, ∀ T ∈ 𝒯, act2 (ρ γ).1 T ∈ 𝒯
  pure : StructuralData (fun _ => π) ((fun T _ => tau2 T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (MatrixFamily (g + r) ℚ), (∀ x ∈ U, IsParabolicInfinitesimal x ∧ ∀ γ, intToRat (ρ γ).1 * x * intToRat (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (inducedMap T - inducedMap T') * toC x - toC x * (inducedMap T - inducedMap T') ∈ baseChangeSubmodule ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, RelChain IntegralAdjoints k a (a.map (act5 (ρ γ)))
  exists_scheme_bound_of_orthogonality : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → imaginaryCornerShift lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ (imaginaryCornerShift lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def ExistsBoundedCommonLieAlgebra : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : SubFamily (g + r)),
  ArcReductionData c₀ ρ π 𝒯 A a lam Y → FixesLowVectors δ → Control (Real.exp Y) (imagPartMatrix (act5 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ SizeAtMost2 (beta2 ⊥ T) N ∧ SpannedByBounded (beta2 ⊥ (act2 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ T) P

def SelfNormalizingFrameStatement : Prop := ∀ g r, ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ T) T ∧ MixedShimura2.lieLocus (beta2 ⊥ T) T ⊆ MixedShimura2.lieLocus (specialHull ⊥ T) T ∧
  (∀ A, IsParabolicInfinitesimal A → A ∈ (beta2 ⊥ T).normalizer → A ∈ beta2 ⊥ T) ∧
  ∀ γ : SubFamily (g + r), FixesLowVectors γ → Siegel2.HasBoundedDuplicationModel (intToRat γ.1) (beta2 ⊥ T) (beta2 ⊥ (act2 γ.1 T))
def hInitialBound3 (B : ℝ) (T : CoordinateFamily (g + r)) : Prop := Control B (hcLe2 (tau2 T)) ∧ Control B (lowerUnit T) ∧ Control B (hSignSq T)
def ShiftedMatrixEquivarianceAndBounds : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ heightSubmodule (g + r), imaginaryCornerShift lam w ∈ siegelBlockMatrices g r ∧
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → imaginaryCornerShift lam (act5 γ w) = act2 γ.1 (imaginaryCornerShift lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → Control B (imagPartMatrix w) → Control (B ^ c) (imaginaryCornerShift lam w) ∧ hInitialBound3 (B ^ c) (imaginaryCornerShift lam w)
def ActionAndInversePowerBounds : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ siegelBlockMatrices g r, ∀ (γ : SubFamily (g + r)) (B : ℝ), 2 ≤ B → hInitialBound3 B T → FixesLowVectors γ →
  IsReducedMixedPoint c (act2 γ.1 T) → Control (B ^ e) γ.1 ∧ Control (B ^ e) γ⁻¹.1
def rationalMatrixQuotient {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def BoundedSplitPresentation (N q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ IsSplitGadget 𝔥 B L ∧
  Siegel2.HasBoundedDuplicationModel (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)) (mk true 𝔥 B L) 𝔮 ∧ SpannedByBounded 𝔥.toSubmodule N ∧ SpannedByBounded B N ∧ SpannedByBounded L N
def ComplexityPropagationStatement : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), BoundedSplitPresentation N q v₀ s₀ 𝔥 B L 𝔮 →
    SpannedByBounded 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : SubFamily (g + r)) (𝔮 ambientLie : Lie (g + r)), Control N γ.1 → Control N γ⁻¹.1 →
    Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔮 ambientLie → SpannedByBounded ambientLie.toSubmodule N → SpannedByBounded 𝔮.toSubmodule ((N + 2) ^ e)
def prob {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def SubspaceCountingAndSeparationBounds : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, SpannedByBounded U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, SpannedByBounded U N → x ∉ U → ∃ l : Matrix m n ℤ, Control ((N + 2) ^ e) l ∧ prob l x ≠ 0 ∧
    ∀ y ∈ U, prob l y = 0
def blockMatrixAction {R : Type} [CommRing R] (P : Fin r → Fin r → MatrixFamily g R) (x : MixedShimura2.IsPowerProductForm g r R) : MixedShimura2.IsPowerProductForm g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def BoundedProjectorStatement : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) τ (X : ℝ), 2 ≤ X → Siegel2.IsAdmissibleExtension 𝔥 τ →
  Control X (hcLe2 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → MatrixFamily g ℚ, (∀ x, blockMatrixAction P x ∈ B) ∧ (∀ x ∈ B, blockMatrixAction P x = x) ∧
    ∀ j k, Control (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def CommutationCriterion : Prop := ∀ g (𝒯 : Set (CoordinateFamily g)) (γ : SubFamily g) (x : MatrixFamily g ℚ), 𝒯.Nonempty → 𝒯 ⊆ siegelProof g → CongruentMod 4 γ.1 1 →
  (∀ τ ∈ 𝒯, act2 γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, hcLe2 τ * toR x = toR x * hcLe2 τ) → intToRat γ.1 * x = x * intToRat γ.1

def SubstitutionDerivativeSystem (B : ℝ) (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ Control B T ∧ hInitialBound3 B T
def IsHolomorphicAlongFamilies (F : CoordinateFamily (g + r) → ℂ) : Prop := ∀ T : Point3 (g + r) → CoordinateFamily (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def HolomorphicVanishingBound (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : CoordinateFamily (g + r)) : Prop := SubstitutionDerivativeSystem B T₁ ∧ ∀ (F : CoordinateFamily (g + r) → ℂ) (M : ℝ), IsHolomorphicAlongFamilies F →
  (∀ T, SubstitutionDerivativeSystem B T → ‖F T‖ ≤ M) → (∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def AdmissibleLocusCharacterization : Prop := ∀ g r (b : MixedShimura2.IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) 𝔥 B L 𝔮, c.IsSymm → IsSplitGadget 𝔥 B L → Siegel2.HasBoundedDuplicationModel (jacobiBlockMatrix 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔮 T ↔ Siegel2.IsAdmissibleExtension 𝔥 (tau2 T) ∧ lowerUnit T - realMatrix b ∈ baseChangeSubmodule ℝ B ∧
    hSignSq T - local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T)) ∈ baseChangeSubmodule ℂ L
def PointMorphisms : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) (π : Γ →* SubFamily g) (𝒯 : Set (Bool → CoordinateFamily g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, StructuralData (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  Siegel2.uniformHeightOrSubspace.TaggedSlotIndex π A B → SpannedByBounded 𝔥.toSubmodule N → (∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → Siegel2.IsAdmissibleExtension 𝔥 (tau2 T)) → MixedShimura2.IsAdmissibleExtension 𝔮 T₀ → (fun _ => tau2 T₀) ∈ 𝒯 →
  SubstitutionDerivativeSystem B T₀ → (∀ γ, tau2 (act2 (ρ γ).1 T₀) = act2 (π γ).1 (tau2 T₀)) → (∀ γ, IsShortProduct A c γ → HolomorphicVanishingBound 𝔮 B ε (act2 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, Siegel2.IsAdmissibleExtension 𝔥 (τ false)
def hTwoLeC : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : SubFamily (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  BoundedSplitPresentation N q v₀ s₀ 𝔥 U L 𝔮 → MixedShimura2.IsAdmissibleExtension 𝔮 T₀ → FixesLowVectors γ → HolomorphicVanishingBound 𝔮 B ε (act2 γ.1 T₀) → Siegel2.IsAdmissibleExtension 𝔥 (tau2 (act2 γ.1 T₀)) →
  (∀ x : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → intToRat (castBlock γ.1) * x = x * intToRat (castBlock γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    MixedShimura2.IsAdmissibleExtension 𝔮 (act2 γ.1 T₀)
def BoundedGeneratorsStatement : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : SubFamily (g + r)),
  ArcReductionData c₀ ρ π 𝒯 A a lam Y → FixesLowVectors δ → Control (Real.exp Y) (imagPartMatrix (act5 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ imaginaryCornerShift lam (a.β t) ∈ 𝒯 ∧
      beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : SubFamily (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        SizeAtMost2 (beta2 ⊥ (imaginaryCornerShift lam (a.β t))) N ∧ SpannedByBounded 𝔮.toSubmodule N' ∧ FixesLowVectors γ ∧ Control N' γ.1 ∧ Control N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation N' q v₀ s₀ 𝔥 U L (beta2 ⊥ (act2 γ.1 (act2 δ.1 (imaginaryCornerShift lam (a.β t)))))
def GeneratorInvarianceStatement : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) π 𝒯 A a (lam Y : ℝ), ArcReductionData c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ T) (act2 (ρ γ).1 T)) → ∀ P ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ T) P
end MixedShimura2.Special2.MainReduction3
