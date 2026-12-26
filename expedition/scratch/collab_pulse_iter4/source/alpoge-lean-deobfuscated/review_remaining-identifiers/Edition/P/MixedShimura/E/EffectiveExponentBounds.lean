/- Reading edition
Defines growth-controlled hypotheses on numerical parameters and states effective versions
of reduction, Siegel lemma, normal form, lifting, height bounds and admissibility results
with explicit exponent bounds in terms of a tower function.
-/

import P.AdditionalResults.C.CardinalityBoundsForPairs
import P.MixedShimura.A.ArcReductionHypothesesAndStatements
import P.MixedShimura.E.EquivariantPeriodMapsAndCycles
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
open GrowthBounds (E ScaleAtLeast65536)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure IsSufficientlyLarge (G R : ℕ) : Prop where
  hundred_le_lam : ScaleAtLeast65536 R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem IsSufficientlyLarge.up {G R : ℕ} (h : IsSufficientlyLarge G R) (k : ℕ) : IsSufficientlyLarge G (E k R) := ⟨h.hundred_le_lam.E k, GrowthBounds.le_E_of_le k h.lin, GrowthBounds.le_E_of_le k h.sq⟩
theorem IsSufficientlyLarge.mono {G G' R : ℕ} (h : IsSufficientlyLarge G R) (e : G' ≤ G) : IsSufficientlyLarge G' R :=
  ⟨h.hundred_le_lam, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem IsSufficientlyLarge.le_of_restriction {g r R : ℕ} (h : IsSufficientlyLarge (g + r) R) : g ≤ R := by have := h.lin; omega
theorem IsSufficientlyLarge.r {g r R : ℕ} (h : IsSufficientlyLarge (g + r) R) : r ≤ R := by have := h.lin; omega
theorem IsSufficientlyLarge.s {G R : ℕ} (h : IsSufficientlyLarge G R) : G ≤ R := by have := h.lin; omega
theorem IsSufficientlyLarge.c {G R a b : ℕ} (h : IsSufficientlyLarge G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem le_tower_add_of_le_tower_comp {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := GrowthBounds.E_comp a b R ▸ h

def EffectiveReductionStatement : Prop := ∀ g R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)
def EffectiveSiegelLemmaStatement : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def EffectiveNormalFormStatement : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → TorsionMatrixCompatibility 𝔩 T → SizeAtMost2 𝔩 N →
  ∃ (q : ℕ) (v₀ : IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (liePrime : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) liePrime 𝔩 ∧ lowerRightBlock2 g r ∈ liePrime.normalizer ∧
    (IsAdmissibleExtension 𝔩 T → lowerRightBlock2 g r ∈ liePrime) ∧ SpannedByBounded (baseBlockLieSubalgebra liePrime).toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded (weight_polynomial_matrix_bound liePrime) ((N + 2) ^ e) ∧
    SpannedByBounded (two_pow_mono liePrime) ((N + 2) ^ e)
namespace Special2
section
open Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
def EffectiveHeightDescentStatement : Prop := ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (ParameterFiberPair G (Option d) e)) (Γ : Subgroup (SubFamily G)) (f : Point3 G → Point3 G') (π : Γ →* SubFamily G'), 2 ≤ X → IsHeightBounded3 X h →
  MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsConnected S → IsFiniteUpToGroup X S Γ → EquivariantPeriodMap S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β remaining_condition T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → StepFiber G e) (a : SubmoduleReindexing G') (k : ℕ),
    PeriodicLiftData (complexify2 h) S Γ X s y n β remaining_condition T ∧ (∀ u ∈ upperHalf, ‖upperRay s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → IsSmallRationalPoint (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, RelChain IntegralAdjoints k a (a.map (act5 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : Point3 G' → Point3 G''), AnalyticOnNhd ℂ F (heightSubmodule G') → Set.MapsTo F (heightSubmodule G') (heightSubmodule G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace MainReduction3
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
def EffectiveLiftStatement : Prop := ∀ g r, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ heightSubmodule (g + r), imaginaryCornerShift lam w ∈ siegelBlockMatrices g r ∧
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → imaginaryCornerShift lam (act5 γ w) = act2 γ.1 (imaginaryCornerShift lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → Control B (imagPartMatrix w) → Control (B ^ c) (imaginaryCornerShift lam w) ∧ hInitialBound3 (B ^ c) (imaginaryCornerShift lam w)
def EffectiveReductionHeightStatement : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ siegelBlockMatrices g r, ∀ (γ : SubFamily (g + r)) (B : ℝ), 2 ≤ B → hInitialBound3 B T → FixesLowVectors γ →
  IsReducedMixedPoint c (act2 γ.1 T) → Control (B ^ e) γ.1 ∧ Control (B ^ e) γ⁻¹.1
def EffectiveLatticeSpanStatement : Prop := ∀ g r, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), BoundedSplitPresentation N q v₀ s₀ 𝔥 B L 𝔮 →
    SpannedByBounded 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : SubFamily (g + r)) (𝔮 ambientLie : Lie (g + r)), Control N γ.1 → Control N γ⁻¹.1 →
    Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔮 ambientLie → SpannedByBounded ambientLie.toSubmodule N → SpannedByBounded 𝔮.toSubmodule ((N + 2) ^ e)
def AnalyticCurveCounting : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, SpannedByBounded U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, SpannedByBounded U N → x ∉ U → ∃ l : Matrix m n ℤ, Control ((N + 2) ^ e) l ∧ prob l x ≠ 0 ∧
    ∀ y ∈ U, prob l y = 0
def BoundedEquivariantProjection : Prop := ∀ g r, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) τ (X : ℝ), 2 ≤ X → Siegel2.IsAdmissibleExtension 𝔥 τ →
  Control X (hcLe2 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → MatrixFamily g ℚ, (∀ x, blockMatrixAction P x ∈ B) ∧ (∀ x ∈ B, blockMatrixAction P x = x) ∧
    ∀ j k, Control (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def EffectiveLevelPropagationStatement : Prop := ∀ g r, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) (π : Γ →* SubFamily g) (𝒯 : Set (Bool → CoordinateFamily g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, StructuralData (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  Siegel2.uniformHeightOrSubspace.TaggedSlotIndex π A B → SpannedByBounded 𝔥.toSubmodule N → (∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → Siegel2.IsAdmissibleExtension 𝔥 (tau2 T)) → MixedShimura2.IsAdmissibleExtension 𝔮 T₀ → (fun _ => tau2 T₀) ∈ 𝒯 →
  SubstitutionDerivativeSystem B T₀ → (∀ γ, tau2 (act2 (ρ γ).1 T₀) = act2 (π γ).1 (tau2 T₀)) → (∀ γ, IsShortProduct A c γ → HolomorphicVanishingBound 𝔮 B ε (act2 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, Siegel2.IsAdmissibleExtension 𝔥 (τ false)
def EffectiveAdmissibilityStatement : Prop := ∀ g r, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : SubFamily (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  BoundedSplitPresentation N q v₀ s₀ 𝔥 U L 𝔮 → MixedShimura2.IsAdmissibleExtension 𝔮 T₀ → FixesLowVectors γ → HolomorphicVanishingBound 𝔮 B ε (act2 γ.1 T₀) → Siegel2.IsAdmissibleExtension 𝔥 (tau2 (act2 γ.1 T₀)) →
  (∀ x : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → intToRat (castBlock γ.1) * x = x * intToRat (castBlock γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    MixedShimura2.IsAdmissibleExtension 𝔮 (act2 γ.1 T₀)
def ManyTranslatesStatement : Prop := ∀ g r c₀, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : SubFamily (g + r)),
  ArcReductionData c₀ ρ π 𝒯 A a lam Y → FixesLowVectors δ → Control (Real.exp Y) (imagPartMatrix (act5 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ imaginaryCornerShift lam (a.β t) ∈ 𝒯 ∧
      beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : SubFamily (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        SizeAtMost2 (beta2 ⊥ (imaginaryCornerShift lam (a.β t))) N ∧ SpannedByBounded 𝔮.toSubmodule N' ∧ FixesLowVectors γ ∧ Control N' γ.1 ∧ Control N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation N' q v₀ s₀ 𝔥 U L (beta2 ⊥ (act2 γ.1 (act2 δ.1 (imaginaryCornerShift lam (a.β t)))))
def EffectiveSpecialAlgebraStatement : Prop := ∀ g r c₀, ∀ R₀ : ℕ, IsSufficientlyLarge (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* SubFamily (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : SubFamily (g + r)),
  ArcReductionData c₀ ρ π 𝒯 A a lam Y → FixesLowVectors δ → Control (Real.exp Y) (imagPartMatrix (act5 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ SizeAtMost2 (beta2 ⊥ T) N ∧ SpannedByBounded (beta2 ⊥ (act2 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ T) P
end MainReduction3
end Special2
end MixedShimura2
