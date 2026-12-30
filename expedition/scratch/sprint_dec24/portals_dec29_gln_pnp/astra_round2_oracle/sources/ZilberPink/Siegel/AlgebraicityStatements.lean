import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.CommutativeAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def WeaklySpecialAlgebraicAt (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, Nor 𝔩 τ →
  Subvariety (thForms M) (orb (stab g M) (ws 𝔩 τ)) ∧ dim (thForms M) (orb (stab g M) (ws 𝔩 τ)) = md 𝔩 τ
def Irr (B : Set (Pt g)) : Prop := ∀ M', ∀ f ∈ thForms M', ∀ f' ∈ thForms M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def ThetaIrreducibleAtMultiples (M : ℕ) (B : Set (Pt g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ thForms M', ∀ f' ∈ thForms M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def Mono (M : ℕ) (B : Set (Pt g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → Sp g),
    (∀ i, γ i ∈ stab g M ∧ ∀ τ ∈ B, act (γ i).1 τ ∈ B) ∧ ∀ Y : Mat g ℚ, IsSymplecticLie Y →
      A * Y - Y * A = ∑ i, c i • (toQ (γ i).1 * Y * toQ (γ i)⁻¹.1 - Y)
def FixedPartAt (g M : ℕ) : Prop := ∀ W : Set (Pt g), Subvariety (thForms M) W →
  ∃ (B : Set (Pt g)) (h : Pt g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ thForms M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orb (stab g M) B) ∧ Irr B ∧ (∀ τ ∈ B, Tight 𝔩 τ ∧ B ⊆ ws 𝔩 τ) ∧ Mono M B 𝔩
theorem ALG_eq_forall_weaklySpecialAlgebraicAt : WeaklySpecialAlgebraic = ∀ g, Lev (WeaklySpecialAlgebraicAt g) := rfl
theorem FP_eq : FixedPartForBranch = ∀ g, Lev (FixedPartAt g) := rfl
def MultiplesGoodLevels (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, Lvl g M' 𝒯
def MarkedCongruent (σ : ℂ ≃+* ℂ) (u : ℕ → Mat g ℤ) (N : ℕ) (τ τ' : Pt g) : Prop :=
  ∃ u₁, Mark σ τ τ' u₁ ∧ Cong N (u₁ N) (u N)
def Into (σ : ℂ ≃+* ℂ) (u : ℕ → Mat g ℤ) (B X : Set (Pt g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, MarkedCongruent σ u N τ τ'
def Gen (X : Set (Pt g)) (x : Pt g) : Prop := x ∈ X ∧ ∀ γ : Sp g, act γ.1 x ∈ X → act γ.1 '' X = X

def GaloisMarkingTransfer : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ siegel g, ∃ τ₁', MarkedCongruent σ u N τ₁ τ₁'
def ThetaCharacteristicShift : Prop := ∀ g, (∀ (τ : Pt g) (y : SymplecticIndex g → ℚ) (m : SymplecticIndex g → ℤ), th τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * th τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (thForms M : Set (Pt g → ℂ)) ⊆ thForms M' ∧ stab g M' ≤ stab g M
def MOD : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → F.Model (siegel g) (thetaNull₂ M) 𝒯
def WeaklySpecialAlgebraicity : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → WeaklySpecialAlgebraicAt g M ∧ ∀ (𝔩 : Lie g) τ, Nor 𝔩 τ → ∀ f ∈ thForms M, ∀ f' ∈ thForms M,
  (∀ x ∈ ws 𝔩 τ, f x * f' x = 0) → (∀ x ∈ ws 𝔩 τ, f x = 0) ∨ ∀ x ∈ ws 𝔩 τ, f' x = 0
theorem alg_of_goodLevel_of_weaklySpecialAlgebraicity (h : GoodLevelExists) (h' : WeaklySpecialAlgebraicity) : WeaklySpecialAlgebraic := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def C0 : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u →
  (∃ u', Mark σ.symm τ' τ u' ∧ ∀ N, 0 < N → Cong N (u' N * u N) 1 ∧ Cong N (u N * u' N) 1 ∧
    ∀ x x', MarkedCongruent σ u N x x' ↔ MarkedCongruent σ.symm u' N x' x) ∧
  ∀ (γ : Sp g) τ'' u'', Mark σ (act γ.1 τ) τ'' u'' → ∃ β : Sp g, τ'' = act β.1 τ' ∧
    ∀ N, 0 < N → Cong N (u'' N * γ.1) (β.1 * u N)
def C1 : Prop := ∀ g σ (τ τ' : Pt g) u (M N : ℕ), Mark σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.ZeroSetCorrespondence (siegel g) (thForms M) (MarkedCongruent σ u N)
def C2a : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def C2 : Prop := ∀ g (𝔩 : Lie g) τ (β : Sp g), Tight 𝔩 τ → act β.1 '' ws 𝔩 τ = ws 𝔩 τ → IsConjugateLieAlgebra (toQ β.1) 𝔩 𝔩 ∧
  (Cong 4 β.1 1 ∨ Cong 4 β.1 (-1) → ∀ z : Mat g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → toQ β.1 * z = z * toQ β.1)
def C3a : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def C3 : Prop := ∀ g (u : ℕ → Mat g ℤ), (∀ N N', 0 < N' → N ∣ N' → Cong N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, Cong N (u N * v) 1) → ∀ U U' : Submodule ℚ (Mat g ℚ), Carry u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ U'' : Submodule ℚ (Mat g ℚ), Carry u U U'' → Carry u U (U' ⊓ U'' : Submodule ℚ (Mat g ℚ))) ∧
    Carry u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (Mat g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (Mat g ℚ))
def C4 : Prop := ∀ g M ρ (x' x : Pt g) u (𝔩 : Lie g) τ₀ (B : Set (Pt g)), MultiplesGoodLevels g M → Mark ρ x' x u → Nor 𝔩 τ₀ →
  x' ∈ B → ThetaIrreducibleAtMultiples M B → (∀ τ' ∈ B, ∃ τ ∈ orb (stab g M) (ws 𝔩 τ₀), MarkedCongruent ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ stab g M, x ∈ act γ.1 '' ws 𝔩 τ₀ ∧ Into ρ u B (act γ.1 '' ws 𝔩 τ₀)
def C5 : Prop := ∀ g M 𝒯 ρ (x' x : Pt g) u (𝔩 𝔩' : Lie g) (B : Set (Pt g)), Lvl g M 𝒯 → Mark ρ x' x u →
  Tight 𝔩 x → Gen (ws 𝔩 x) x → x' ∈ B → Into ρ u B (ws 𝔩 x) → Tight 𝔩' x' → Mono M B 𝔩' → Carry u 𝔩' 𝔩
def C6 : Prop := ∀ g M ρ (y' y : Pt g) u₀ (𝔩 : Lie g) τ₀, MultiplesGoodLevels g M → FixedPartAt g M → Mark ρ y' y u₀ → Tight 𝔩 τ₀ →
  ∃ (𝔩' : Lie g) (x' x : Pt g) (u : ℕ → Mat g ℤ), Tight 𝔩' x' ∧ Gen (ws 𝔩 τ₀) x ∧ Mark ρ x' x u ∧ Carry u 𝔩' 𝔩 ∧
    F.img (flip (MarkedCongruent ρ u₀ (2 * M ^ 2))) (orb (stab g M) (ws 𝔩 τ₀)) ⊆ orb (stab g M) (ws 𝔩' x')
def C7 : Prop := ∀ g M σ (τ τ' : Pt g) u (𝔩 : Lie g), MultiplesGoodLevels g M → FixedPartAt g M → Mark σ τ τ' u → Tight 𝔩 τ →
  ∃ 𝔩' : Lie g, Tight 𝔩' τ' ∧ Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 ∧ md 𝔩' τ' = md 𝔩 τ ∧
    Into σ u (ws 𝔩 τ) (ws 𝔩' τ')
def C8 : Prop := ∀ g M σ (τ τ' : Pt g) u (𝔩 𝔩' : Lie g), MultiplesGoodLevels g M → FixedPartAt g M → Mark σ τ τ' u → Tight 𝔩 τ →
  Tight 𝔩' τ' → Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 → Into σ u (ws 𝔩 τ) (ws 𝔩' τ') → Carry u 𝔩 𝔩' ∧
    ∀ τ₁ ∈ ws 𝔩 τ, ∃ τ₁' ∈ ws 𝔩' τ', ∃ u₁, Mark σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : Sp g,
      Cong 4 γ.1 1 ∧ act γ.1 '' ws 𝔩' τ' = ws 𝔩' τ' ∧ Cong N (u₁ N) (γ.1 * u N)
def C9 : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u → IsCMPoint₂ τ → IsCMPoint₂ τ'
def ConjugateOfParts : Prop := GoodLevelExists → FixedPartForBranch → L4 → L9 → TightHullExists → SpecialDomainsAdmissible → CMPointsDense → CMPointsCountable → C0 → C3 → C7 → C8 → C9 → WeaklySpecialConjugate

end SiegelZilberPink
