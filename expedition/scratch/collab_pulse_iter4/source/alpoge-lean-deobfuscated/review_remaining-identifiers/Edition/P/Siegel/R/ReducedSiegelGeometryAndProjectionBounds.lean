/- Reading edition
Formulates weighted quadratic form estimates, bounds for integral projections, and
finiteness and local lifting properties of arithmetic translates of Lie domains.
-/

import P.Siegel.S.SiegelDomainLieStructureInputs

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def LaurentPoly {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def intMatrixToReal2 {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def imaginaryTrace (τ : CoordinateFamily g) : ℝ := ∑ i, (τ i i).im
def translatesMeeting (X Y : Set (CoordinateFamily g)) : Set (Set (CoordinateFamily g)) :=
  {Z | (∃ γ : SubFamily g, Z = act2 γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def WeightedSlTwoNormEstimate : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), LaurentPoly c Q χ → Q.PosDef ∧ LaurentPoly c' Q⁻¹ fun i => (χ i)⁻¹
def WeightedMaximum : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), LaurentPoly c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def ReducedBoundProperties : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → LaurentPoly c Q χ → (∀ c', 0 < c' → c' ≤ c → LaurentPoly c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), LaurentPoly c Q' χ' →
    LaurentPoly (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    LaurentPoly c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def placesFour : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : CoordinateFamily g, IsReduced3 c τ →
  LaurentPoly c' (extendModuli τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(hcLe2 τ + empty2 (τ.map im)) i j| ≤ 1
def TraceBoundedConjugatesInSet : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), LaurentPoly c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((intMatrixToReal2 A)ᵀ * Q * intMatrixToReal2 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (intMatrixToReal2 A)ᵀ * Q ∈ Submodule.span ℝ (intMatrixToReal2 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def ProjectionBoundFromMatrixEstimates : Prop := coefficientNorm2 → hCoordBounds → SpecialLieStructure → WeightedSlTwoNormEstimate → ReducedBoundProperties → placesFour → TraceBoundedConjugatesInSet → QuadraticProjectionBound
def FinitenessStatement : Prop := ∀ g (c : ℝ), 0 < c → {γ : SubFamily g | ∃ τ, IsReduced3 c τ ∧ IsReduced3 c (act2 γ.1 τ)}.Finite
def ReductionTheoryFacts : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : SubFamily g, ∀ τ,
    act2 γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : CoordinateFamily g), 0 < c' → c' ≤ c → IsReduced3 c τ → IsReduced3 c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : CoordinateFamily g | IsReduced3 c τ ∧ imaginaryTrace τ ≤ R}) ∧
  (∀ K ⊆ siegelProof g, IsCompact K → ∃ (c : ℝ) (G : Finset (SubFamily g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, IsReduced3 c (act2 γ.1 τ)) ∧
  ∀ τ ∈ siegelProof g, ∃ O K : Set (CoordinateFamily g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ siegelProof g ∧ O ∩ siegelProof g ⊆ K
def FiniteCompatibleSubspacesAtLevel : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N ∧ ∃ τ, IsReduced3 c τ ∧ TorsionMatrixCompatibility 𝔩 τ}.Finite
def CentralizerTransposeConstancy : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : MatrixFamily g ℝ), TorsionMatrixCompatibility 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (extendModuli τ₀)⁻¹ * zᵀ * extendModuli τ₀ * toR A = toR A * ((extendModuli τ₀)⁻¹ * zᵀ * extendModuli τ₀)) ∧
  ∀ τ ∈ lieLocus 𝔩 τ₀, (extendModuli τ)⁻¹ * zᵀ * extendModuli τ = (extendModuli τ₀)⁻¹ * zᵀ * extendModuli τ₀
def FiniteTranslatesMeetingReducedSet : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → TorsionMatrixCompatibility 𝔩 τ₀ → (translatesMeeting (lieLocus 𝔩 τ₀) {τ | IsReduced3 c τ}).Finite
def LocalFinitenessAndTranslateLifting : Prop := ∀ g (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ →
  (∀ K ⊆ siegelProof g, IsCompact K → (translatesMeeting (lieLocus 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (SubFamily g),
  (∀ τ ∈ siegelProof g, τ ∈ closure (orbitSet Γ (lieLocus 𝔩 τ₀)) → τ ∈ orbitSet Γ (lieLocus 𝔩 τ₀)) ∧
  (∀ liePrime τ', TorsionMatrixCompatibility liePrime τ' → lieLocus liePrime τ' ⊆ orbitSet Γ (lieLocus 𝔩 τ₀) → ∃ γ ∈ Γ, lieLocus liePrime τ' ⊆ act2 γ.1 '' lieLocus 𝔩 τ₀)
def GeneralPositionDensity : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (CoordinateFamily g)), TorsionMatrixCompatibility 𝔩 τ₀ → IsOpen O → (O ∩ lieLocus 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ lieLocus 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ lieLocus 𝔩 τ₀, ∀ γ : SubFamily g,
    act2 γ.1 τ ∈ lieLocus 𝔩 τ₀ → act2 γ.1 '' lieLocus 𝔩 τ₀ = lieLocus 𝔩 τ₀

end Siegel2
