/- Reading edition
Combines commuting frames, independence over constants, a Wronskian criterion, auxiliary
vanishing and an order bound to deduce first integrals from bounded row transforms.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9
open Module StatementData Filter ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2

section
variable {K : Type} [Field K] [CharZero K]
def generated_app {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def lowerOrderSpan {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = generated_app (v ∘ a)}
def power2 {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def IndependentOverConstants {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def CommutingFrameExists : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.InvolutiveVerticalDerivations v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.IndependentVerticalDerivations v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def RowTransformSpanInvariance : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.IndependentVerticalDerivations v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.HasBoundedRowTransform Φ v μ → X.HasBoundedRowTransform Φ v' μ

def WeightedLeadingTermExpansion : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (generated_app fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (generated_app (v ∘ a) : K →ₗ[ℚ] K) ∈ lowerOrderSpan v m

def WronskianCriterion2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), IndependentOverConstants v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => generated_app (v ∘ a b) (x l)).det ≠ 0

def IndependentMonomialsOfNoIntegrals : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.IndependentVerticalDerivations v → ¬ X.HasIndependentFirstIntegrals v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, IndependentOverConstants v (power2 (k := k) t)

def DerivativeMonomialPolynomialModel : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.IndependentVerticalDerivations v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = generated_app (v ∘ a) (power2 t b)

def SiegelAuxiliaryVanishing : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.IndependentVerticalDerivations v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, placeNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (generated_app (v ∘ a) (power2 t b)) = 0

def VolumeStabilizationOfBoundedRowTransforms : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → (∀ Φ', X.RepresentsWithOpposite Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.RepresentsWithOpposite Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.RepresentsWithOpposite Φ' → Φ₁ ⊆ Φ' → X.volume3 Φ' (X.logDerivVector v) ≤ X.volume3 Φ₁ (X.logDerivVector v) + η

def LocalDerivativeVolumeControl : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.RepresentsWithOpposite Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, placeNorm w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, placeNorm w (𝒮.𝔸.val i (X.ι (generated_app (fun j => ∑ b, c f (a j) b • v b) x))) *
          determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X v) i w) ^ 2 ^ m ≤ determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ' (logDerivFamily X v) i w) ^ 2 ^ m

def CoprimeFormValueLogBound : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → (∀ Φ', X.RepresentsWithOpposite Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, placeNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (generated_app (v ∘ a) (power2 t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (generated_app (v ∘ a) (power2 t b)) ≠ 0) → m * lam ≤ k * H

def CommutingFrameStep : Prop := DerivationBasisExpansion → CommutingFrameExists
def IndependentMonomialsStep : Prop := DerivationBasisExpansion → IndependentMonomialsOfNoIntegrals
def SiegelVanishingStep : Prop := PlaceResidueProperties → DegreeEstimates → DerivativeMonomialPolynomialModel → SiegelAuxiliaryVanishing
def VolumeStabilizationStep : Prop := PlaceResidueProperties → ProductFormulaProperties → VolumeLimitIdentification → LimitInequalityTransfer → VolumeStabilizationOfBoundedRowTransforms
def LocalDerivativeVolumeStep : Prop := PlaceResidueProperties → ProductFormulaProperties → VolumeLimitIdentification → LocalDerivativeVolumeControl
def VanishingOrderBoundStep : Prop := PlaceResidueProperties → ProductFormulaProperties → VolumeLimitIdentification → LimitInequalityTransfer → WeightedLeadingTermExpansion → VolumeStabilizationOfBoundedRowTransforms → LocalDerivativeVolumeControl →
  CoprimeFormValueLogBound
def FirstIntegralsFromRowTransformsStep : Prop := CommutingFrameExists → RowTransformSpanInvariance → WronskianCriterion2 → IndependentMonomialsOfNoIntegrals →
  SiegelAuxiliaryVanishing → CoprimeFormValueLogBound → FirstIntegralCriterion

theorem first_integrals_of_row_transforms (values : PlaceResidueProperties) (hDegreeEstimates : DegreeEstimates) (expansion : DerivationBasisExpansion)
    (slot_optional_label_card_le : ProductFormulaProperties) (limitData : VolumeLimitIdentification) (sum : LimitInequalityTransfer) (span : RowTransformSpanInvariance) (leading : WeightedLeadingTermExpansion)
    (wronskian : WronskianCriterion2) (degree : DerivativeMonomialPolynomialModel) (commuting : CommutingFrameStep)
    (independent : IndependentMonomialsStep) (small : SiegelVanishingStep) (stationary : VolumeStabilizationStep)
    (unitEdge : LocalDerivativeVolumeStep) (order : VanishingOrderBoundStep) (preliminary_hypotheses : FirstIntegralsFromRowTransformsStep) : FirstIntegralCriterion :=
  preliminary_hypotheses (commuting expansion) span wronskian (independent expansion) (small values hDegreeEstimates degree)
    (order values slot_optional_label_card_le limitData sum leading (stationary values slot_optional_label_card_le limitData sum) (unitEdge values slot_optional_label_card_le limitData))

end ArithmeticCore.V.AbcCriteria.Main9
