/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Basic
public import OAI.NumberTheory.Transcendence.Basic

/-! Rational slash matrices and the weight-two Fricke transform. -/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

abbrev G := GL (Fin 2) ℚ
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

/-- Rational matrix if invertible; one otherwise. -/
def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]

/-- Fricke transform at level `N` with determinant factor. -/
def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)

theorem one_period (N : ℕ) :
    1 ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

end OAI.NumberTheory.Transcendence.MixedTate.Modular
