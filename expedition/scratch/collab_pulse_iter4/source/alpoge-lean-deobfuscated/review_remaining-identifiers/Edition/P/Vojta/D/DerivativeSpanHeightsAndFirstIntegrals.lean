/- Reading edition
Defines iterated derivative spans and their heights, local reconstruction conditions, and
estimates linking stabilization of a proper span to a relation with first integral
coefficients.
-/

module
public import P.Vojta.V.VolumeExcessRankDescent

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

def maximalMinorLogHeight {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def HasBasisHeightBound {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    maximalMinorLogHeight B ≤ h

def iteratedDeriv2 {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def derivativeSpan {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = iteratedDeriv2 v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def specializedDerivativeSpan : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ iteratedDeriv2 v ℓ ∘ Ψ}

def HasLocalSpanReconstruction : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ derivativeSpan v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.specializedDerivativeSpan v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ placeNorm w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def VandermondeTwistNonsingular : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def importedCharts : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ maximalMinorLogHeight B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, placeNorm w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def DerivativeBoundsAndSpecializedBasis : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.Admissible4 a X L 4 → card ν ≤ a → j ≤ a → 𝒢.GridBoundary X L v →
  (∀ l, 𝒢.weightedSimplex X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (iteratedDeriv2 v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => iteratedDeriv2 v (ℓ i) ∘ Ψ) = derivativeSpan v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ iteratedDeriv2 v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ iteratedDeriv2 v (ℓ i) ∘ Ψ) = 𝒢.specializedDerivativeSpan v Ψ j

def BoundedReconstructionExistence : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.Admissible4 a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.GridBoundary X L v →
  (∀ l, 𝒢.weightedSimplex X L (Ψ l)) → HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.NonexceptionalSUnitValuationBound (4 * card ν ^ 4) X (L + endpointCutWeight a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.HasLocalSpanReconstruction f v Ψ j

def LocalDerivativeRepresentativeBound : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iteratedDeriv2 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.HasLocalSpanReconstruction f v Ψ i) → 0 ≤ ε →
  (∀ i, WittCoeffFiltrationBound2 w ε (𝒢.z.val ∘ f) ((E * 𝒢.derivationEvalMatrix v f) i)) → (∀ l, placeNorm w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ iteratedDeriv2 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.specializedDerivativeSpan v Ψ ℓ.length ∧
      ∀ l, placeNorm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def FilteredBasisHeightBound : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, placeNorm w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, placeNorm w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      maximalMinorLogHeight (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def SpecializedDerivativeSpanHeightBound : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iteratedDeriv2 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.HasLocalSpanReconstruction f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → HasShortTangentBasis (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) ε →
    let m := Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def FirstIntegralRelationOfStableSpan : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.Admissible4 a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.GridBoundary X L v →
  (∀ l, 𝒢.weightedSimplex X L (Ψ l)) → HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ j) h → 𝒢.specializedDerivativeSpan v Ψ j = 𝒢.specializedDerivativeSpan v Ψ (j + 1) → 𝒢.specializedDerivativeSpan v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def ExtensionOrFirstIntegralRelation : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.StronglyAdmissible a' X L (L + endpointCutWeight a' 6) J → 𝒢.HeightBoundedValues a X L J f → 𝒢.GridBoundary X L v →
  LinearIndependent ℚ (𝒢.derivationEvalMatrix v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.NonexceptionalSUnitValuationBound a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.HasExtensionWitness a' X (L + endpointCutWeight a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def HeightToPairBoundStep : Prop := stages2.ProductFormulaProperties → ValuationAdaptedLogJacobian → VandermondeTwistNonsingular → importedCharts
def DerivativeBasisAssembly : Prop := GermBasicProperties → PerturbationStabilityStatement → DerivativeBoundsAndSpecializedBasis
def BoundedReconstructionAssembly : Prop := GermBasicProperties → PerturbationStabilityStatement → importedCharts → DerivativeBoundsAndSpecializedBasis → BoundedReconstructionExistence
def DerivativeRepresentativeAssembly : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → LocalDerivativeRepresentativeBound
def FilteredBasisHeightAssembly : Prop := stages2.ProductFormulaProperties → FilteredBasisHeightBound
def DerivativeSpanHeightAssembly : Prop := LocalDerivativeRepresentativeBound → FilteredBasisHeightBound → SpecializedDerivativeSpanHeightBound
def StableSpanRelationAssembly : Prop := GermBasicProperties → PerturbationStabilityStatement → DerivativeBoundsAndSpecializedBasis → FirstIntegralRelationOfStableSpan
def FirstIntegralRelationAssembly : Prop := SmallCombinationOrRowTransform → GermBasicProperties → DerivativeBoundsAndSpecializedBasis → BoundedReconstructionExistence → SpecializedDerivativeSpanHeightBound → FirstIntegralRelationOfStableSpan → ExtensionOrFirstIntegralRelation
def ExtensionOrFirstIntegralsAssembly : Prop := ValuationAdaptedLogJacobian → GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization → ExtensionOrFirstIntegralRelation → ExtensionOrFirstIntegrals

end ArithmeticCore.V.AtlasAssembly
