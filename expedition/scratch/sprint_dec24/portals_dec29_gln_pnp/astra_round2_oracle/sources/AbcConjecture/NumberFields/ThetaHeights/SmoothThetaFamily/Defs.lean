module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

variable {g : ℕ}

def siegelActionDenom (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def siegelAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (siegelActionDenom γ τ)⁻¹

def CongruentOne {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def NullProportional (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaConstant M τ' = κ • thetaConstant M τ

def InNullStabilizer (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, Siegel σ → NullProportional M σ (siegelAction γ σ)

variable (g) in
def nullEval (M : ℕ) :
    MvPolynomial (Characteristic g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ) :=
  aeval fun c p => p.1 * thetaConstant M p.2.1 c

variable (g) in
def nullIdeal (M : ℕ) : Ideal (MvPolynomial (Characteristic g M) ℂ) :=
  RingHom.ker (nullEval g M)

variable (g) in
abbrev NullRing (M : ℕ) := MvPolynomial (Characteristic g M) ℂ ⧸ nullIdeal g M

def quarterCharacteristic (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    Characteristic g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def IsHalfTransversal
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def nullTransversalProduct (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (Characteristic g M) ℂ :=
  ∏ v, X (quarterCharacteristic M (s v))

end AbcNumberFields.ThetaHeights
