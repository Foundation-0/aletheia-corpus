import ZilberPink.Siegel.LieAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ComparableToWeights {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def intMatrixToReal {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def trIm (τ : Pt g) : ℝ := ∑ i, (τ i i).im
def meets (X Y : Set (Pt g)) : Set (Set (Pt g)) :=
  {Z | (∃ γ : Sp g, Z = act γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def S1 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), ComparableToWeights c Q χ → Q.PosDef ∧ ComparableToWeights c' Q⁻¹ fun i => (χ i)⁻¹
def S2 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), ComparableToWeights c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def S3 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → ComparableToWeights c Q χ → (∀ c', 0 < c' → c' ≤ c → ComparableToWeights c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), ComparableToWeights c Q' χ' →
    ComparableToWeights (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    ComparableToWeights c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def S4 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : Pt g, Reduced c τ →
  ComparableToWeights c' (qf τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(cx τ + nil (τ.map im)) i j| ≤ 1
def S5 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), ComparableToWeights c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((intMatrixToReal A)ᵀ * Q * intMatrixToReal A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (intMatrixToReal A)ᵀ * Q ∈ Submodule.span ℝ (intMatrixToReal '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def LemS_of : Prop := L1 → L3 → L5 → S1 → S3 → S4 → S5 → ReducedIntegralTensorBound
def S6 : Prop := ∀ g (c : ℝ), 0 < c → {γ : Sp g | ∃ τ, Reduced c τ ∧ Reduced c (act γ.1 τ)}.Finite
def S7 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : Sp g, ∀ τ,
    act γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : Pt g), 0 < c' → c' ≤ c → Reduced c τ → Reduced c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : Pt g | Reduced c τ ∧ trIm τ ≤ R}) ∧
  (∀ K ⊆ siegel g, IsCompact K → ∃ (c : ℝ) (G : Finset (Sp g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, Reduced c (act γ.1 τ)) ∧
  ∀ τ ∈ siegel g, ∃ O K : Set (Pt g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ siegel g ∧ O ∩ siegel g ⊆ K
def FiniteBoundedDenominatorAlgebras : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | Den (𝔩 : Set (Mat g ℚ)) N ∧ ∃ τ, Reduced c τ ∧ Nor 𝔩 τ}.Finite
def S8 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : Mat g ℝ), Nor 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (qf τ₀)⁻¹ * zᵀ * qf τ₀ * toR A = toR A * ((qf τ₀)⁻¹ * zᵀ * qf τ₀)) ∧
  ∀ τ ∈ ws 𝔩 τ₀, (qf τ)⁻¹ * zᵀ * qf τ = (qf τ₀)⁻¹ * zᵀ * qf τ₀
def FiniteTranslatesMeetReduced : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → Nor 𝔩 τ₀ → (meets (ws 𝔩 τ₀) {τ | Reduced c τ}).Finite
def TranslatesLocallyFinite : Prop := ∀ g (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ →
  (∀ K ⊆ siegel g, IsCompact K → (meets (ws 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (Sp g),
  (∀ τ ∈ siegel g, τ ∈ closure (orb Γ (ws 𝔩 τ₀)) → τ ∈ orb Γ (ws 𝔩 τ₀)) ∧
  (∀ 𝔩' τ', Nor 𝔩' τ' → ws 𝔩' τ' ⊆ orb Γ (ws 𝔩 τ₀) → ∃ γ ∈ Γ, ws 𝔩' τ' ⊆ act γ.1 '' ws 𝔩 τ₀)
def SingleTranslateOpenDense : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (Pt g)), Nor 𝔩 τ₀ → IsOpen O → (O ∩ ws 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ ws 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ ws 𝔩 τ₀, ∀ γ : Sp g,
    act γ.1 τ ∈ ws 𝔩 τ₀ → act γ.1 '' ws 𝔩 τ₀ = ws 𝔩 τ₀

end SiegelZilberPink
