module
public import Mathlib

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def Siegel (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev Characteristic (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def thetaFunction (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : Characteristic g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def thetaConstant (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) : ℂ :=
  thetaFunction M τ 0 c

abbrev SiegelIndex (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def siegelDirection (p : SiegelIndex g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def thetaConstantDeriv (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M)
    (p : SiegelIndex g) : ℂ :=
  deriv (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (SiegelIndex g) → Characteristic g M

def frameJacobian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (SiegelIndex g) =>
    t.elim (thetaConstant M τ (f s)) fun p => thetaConstantDeriv M τ (f s) p).det

def frameDegree (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def ProportionalTo {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def relHeight (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end AbcNumberFields.ThetaHeights
