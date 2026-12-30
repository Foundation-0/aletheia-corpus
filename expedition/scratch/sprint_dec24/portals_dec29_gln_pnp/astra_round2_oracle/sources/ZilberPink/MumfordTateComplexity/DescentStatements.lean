import ZilberPink.MumfordTateComplexity.EstimateStatements
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev Fld := IntermediateField ℚ ℂ
abbrev st (𝔩 : Lie g) : Set (Mat g ℚ) := (𝔩 : Set (Mat g ℚ))
def thR (τ : Pt g) (y : SymplecticIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def ThetaPointInField (M : ℕ) (k : Fld) (τ : Pt g) : Prop := τ ∈ siegel g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, ratio M c₀ τ c ∈ k
def House (M : ℕ) (k : Fld) (τ : Pt g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * thetaNull₂ M τ i ∈ k ∧ IsIntegral ℤ (s * thetaNull₂ M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * thetaNull₂ M τ i)‖ ≤ Real.exp η
def Fix (k : Fld) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def IsDerivedAdmissible (𝔥 : Lie g) (τ : Pt g) : Prop := Adm 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ mt τ
def HasDerivedComplexity (τ : Pt g) (N : ℕ) : Prop := ∃ 𝔥, IsDerivedAdmissible 𝔥 τ ∧ Den (st 𝔥) N
def Hull (𝔩 : Lie g) (τ : Pt g) : Prop := Tight 𝔩 τ ∧ 𝔩 ≤ mt τ ∧ ws 𝔩 τ = ws (mt τ) τ
def Pin (𝔫 : Lie g) (t : Mat g ℤ) (τ : Pt g) : Prop := toQ t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * toQ t = toQ t * A → cx τ * toR A = toR A * cx τ

def EST : Prop := ∀ g, Lev fun M => ∃ c : ℕ, ∀ (τ : Pt g) k η, ThetaPointInField M k τ → House M k τ η →
  ∃ N, HasDerivedComplexity τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def DescentAlongIdeal : Prop := ∀ g, Lev fun M => ∃ c : ℕ, ∀ (τ : Pt g) k 𝔫 X, ThetaPointInField M k τ → Tight 𝔫 τ → 𝔫 ≤ mt τ → 𝔫 ≠ ⊥ →
  Den (st 𝔫) X → ∃ (τ₁ : Pt g) (k₁ : Fld), ThetaPointInField M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (mt τ₁) < Module.finrank ℚ (mt τ) ∧ ∀ N₁, HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ c
def ThetaHouseBound : Prop := ∀ g, Lev fun M => ∃ c : ℕ, ∀ (τ : Pt g) k N, ThetaPointInField M k τ → HasDerivedComplexity τ N →
  House M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MumfordTateComplexity.Perfect (st 𝔫) ∧ 𝔫 ≤ mt τ ∧ Nor 𝔫 τ ∧ Den (st 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def D1 : Prop := ∀ g, ∀ τ ∈ siegel g, MumfordTateComplexity.Hol (-J (Fin g) ℤ) (-cx τ) (thR τ)
def D1b : Prop := ∀ g, MumfordTateComplexity.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ siegel g, MumfordTateComplexity.IsNormalThetaFunction (-J (Fin g) ℤ) (-cx τ) (thR τ) ∧
  ∀ y : SymplecticIndex g → ℚ, thR τ (fun i => (y i : ℝ)) = th τ y
def D2 : Prop := ∀ g, ∀ τ ∈ siegel g, MumfordTateComplexity.Quartic g (-J (Fin g) ℤ) (thR τ)
def G1 : Prop := ∀ g, Lev fun M => ∀ (τ : Pt g) k σ, ThetaPointInField M k τ → Fix k σ →
  ∃ u, Mark σ τ τ u ∧ (Cong 4 (u 4) 1 ∨ Cong 4 (u 4) (-1))
def G2 : Prop := ∀ g σ (τ : Pt g) u, Mark σ τ τ u → (Cong 4 (u 4) 1 ∨ Cong 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → MumfordTateComplexity.CommEnd (-cx τ) N (u N)
def G3 : Prop := ∀ g σ (τ : Pt g) u (N : ℕ), Mark σ τ τ u → 0 < N →
  MumfordTateComplexity.Compat (-J (Fin g) ℤ) (thR τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, Hull 𝔩 τ → MumfordTateComplexity.NormMod (st 𝔩) N (u N)
def G4 : Prop := ∀ g (γ : Sp g) (τ : Pt g), (∀ N, HasDerivedComplexity τ N → HasDerivedComplexity (act γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  ThetaPointInField M k τ → ThetaPointInField M k (act γ.1 τ) ∧ ∀ η, House M k τ η → House M k (act γ.1 τ) η
def G5 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : Pt g) k η, Reduced c τ → ThetaPointInField M k τ →
  House M k τ η → ∀ i j, |cx τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def G6 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, Nor 𝔩 τ →
  (∀ N, Reduced c τ → Den (st 𝔩) N → MumfordTateComplexity.Small (st 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MumfordTateComplexity.Small (st 𝔩) X → ∃ N : ℕ, Den (st 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def G7 : Prop := ∀ g, ∀ τ ∈ siegel g, (∃ N, HasDerivedComplexity τ N) ∧ (∀ 𝔥, IsDerivedAdmissible 𝔥 τ → md 𝔥 τ = sd τ) ∧ (∃ 𝔩, Hull 𝔩 τ) ∧
  (∀ 𝔩, Hull 𝔩 τ → ∀ A ∈ mt τ, ∃ B ∈ 𝔩, cx τ * toR (A - B) = toR (A - B) * cx τ) ∧
  ∀ 𝔫 : Lie g, MumfordTateComplexity.Perfect (st 𝔫) → 𝔫 ≤ mt τ → Nor 𝔫 τ → Tight 𝔫 τ
def G8 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), Reduced c τ → Hull 𝔩 τ →
  Den (st 𝔩) N → N ≤ X → MumfordTateComplexity.Small (MumfordTateComplexity.RationalEndomorphisms (-cx τ)) X → ∃ N', HasDerivedComplexity τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def EstimateOfInputs : Prop := ThetaBaseExists → SiegelReductionExists → L2 → L5 → TightHullExists → D1b → D2 → MumfordTateComplexity.D0 → MumfordTateComplexity.D3 → MumfordTateComplexity.E5 →
  G1 → G2 → G3 → G4 → G5 → G7 → G8 → EST

def T1 : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : Mat g ℤ), Nor 𝔫 τ → 0 < X → toQ t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • toQ (J (Fin g) ℤ) - toQ t) * Y).trace = 0) → ∃ τ₁ ∈ ws 𝔫 τ, Pin 𝔫 t τ₁
def K1 : Prop := ∀ g (u u' : ℕ → Mat g ℤ) (𝔩 𝔩' : Lie g), (∀ N, 0 < N → Cong N (u' N * u N) 1) →
  Carry u (st 𝔩) (st 𝔩') → Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 →
  Carry u' (st 𝔩') (st 𝔩) ∧ ∀ X D, Den (st 𝔩) X → Den (st 𝔩') D → Den (st 𝔩') X
def T2 : Prop := ∀ g σ (τ τ₁ : Pt g) u 𝔫 t X, Mark σ τ τ u → Tight 𝔫 τ → Den (st 𝔫) X → τ₁ ∈ ws 𝔫 τ →
  Pin 𝔫 t τ₁ → ∃ 𝔫' t' τ₁' u₁, Tight 𝔫' τ ∧ Den (st 𝔫') X ∧ τ₁' ∈ ws 𝔫' τ ∧ Mark σ τ₁ τ₁' u₁ ∧
    Pin 𝔫' t' τ₁' ∧ (t' * t').trace = (t * t).trace
def T3a : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : Sp g) D v, Reduced c τ → Nor 𝔫 τ →
  Nor 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ ws 𝔫 τ → Reduced c (act γ.1 τ') → IsProj 𝔷 D v →
  ∀ a b i j, |((γ.1 * app v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def T3b : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, Nor 𝔫 τ₁ → τ₂ ∈ ws 𝔫 τ₁ → Pin 𝔫 t τ₁ → Pin 𝔫 t τ₂ → τ₂ = τ₁
def T3 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : Pt g) (X Y : ℕ), Reduced c τ → ∃ S : Finset (Pt g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : Sp g), Tight 𝔫 τ → Den (st 𝔫) X → τ' ∈ ws 𝔫 τ → Pin 𝔫 t τ' →
    |(t * t).trace| ≤ Y → Reduced c (act γ.1 τ') → act γ.1 τ' ∈ S
def T4 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : Pt g) (k : Fld) (S : Finset (Pt g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, Fix k σ → ∃ (τ' : Pt g) (u : _) (γ : Sp g), Mark σ τ τ' u ∧ act γ.1 τ' ∈ S) →
  ∃ k₁, ThetaPointInField M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def T5 : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, Tight 𝔫 τ → 𝔫 ≤ mt τ → 𝔫 ≠ ⊥ → τ₁ ∈ ws 𝔫 τ → Pin 𝔫 t τ₁ → mt τ₁ < mt τ
def T6 : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, Nor 𝔫 τ → 𝔫 ≤ mt τ → τ₁ ∈ ws 𝔫 τ → Den (st 𝔫) X →
  HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def DescentAlongIdealOfInputs : Prop := ThetaBaseExists → SiegelReductionExists → L2 → LieTransportOfStructure → ReducedIntegralTensorBound → G1 → G4 → T1 → T2 → T3 → T4 → T5 → T6 → DescentAlongIdeal
def G9 : Prop := (∀ g M d (τ : Pt g), 0 < M → τ ∈ siegel g → (DegLe ⊥ M d τ → 0 < d ∧ ∃ k, ThetaPointInField M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def ComplexityBoundOfInputs : Prop := G7 → G9 → EST → DescentAlongIdeal → ThetaHouseBound → SiegelComplexityBound

end SiegelZilberPink.MumfordTateComplexityBound
