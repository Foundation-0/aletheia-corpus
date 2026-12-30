import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def Prim (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def cont (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def dg (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def cmMat (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def J4a : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (modularJ τ)

def J4b : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ ModRel N x y

def J4 : Prop := J4a ∧ J4b

def J5a : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, Prim g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * dg g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def ModularRelOfMatrix : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ UpperHalfPlaneSet₅ → MobiusRel g z w →
    ModRel (g.det / (cont g : ℤ) ^ 2).toNat (modularJComplex₂ z) (modularJComplex₂ w)

def MatrixOfModularRel : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ UpperHalfPlaneSet₅ → w ∈ UpperHalfPlaneSet₅ → ModRel N (modularJComplex₂ z) (modularJComplex₂ w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, Prim g ∧ g.det = (N : ℤ) ∧ MobiusRel g z w

def J5b : Prop := ModularRelOfMatrix ∧ MatrixOfModularRel

def ModularRelSymm : Prop := ∀ (N : ℕ) (x y : ℂ), ModRel N x y → ModRel N y x

def ModularRelTrans : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), ModRel N x y → ModRel M y w → ∃ K : ℕ, ModRel K x w

def ModularRelPreservesCM : Prop := ∀ (N : ℕ) (x y : ℂ), ModRel N x y → (IsCMValue x ↔ IsCMValue y)

def J5c : Prop := ModularRelSymm ∧ ModularRelTrans ∧ ModularRelPreservesCM

def QuadraticPointFixingMatrix : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ UpperHalfPlaneSet₅ → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      MobiusRel (cmMat a b c κ) τ τ ∧ Prim (cmMat a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((cmMat a b c κ).det : ℝ) ∧
          (cmMat a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def IsCMIffModularRelSelf : Prop := ∀ x : ℂ, IsCMValue x ↔ ∃ N : ℕ, 2 ≤ N ∧ ModRel N x x

def IsCMIffLatticeEndomorphism : Prop :=
  ∀ x : ℂ, IsCMValue x ↔ ∃ L : PeriodPair, ZilberPinkModularCurves.P.latticeJInvariant L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def J5d : Prop := QuadraticPointFixingMatrix ∧ IsCMIffModularRelSelf ∧ IsCMIffLatticeEndomorphism

def J5 : Prop := J5a ∧ J5b ∧ J5c ∧ J5d

def BlockJ : Prop := ZilberPinkModularCurves.P.J1 ∧ ZilberPinkModularCurves.P.J2 ∧ ZilberPinkModularCurves.P.J3 ∧ J4 ∧ J5

theorem prim_one : Prim (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem cont_one : cont (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [cont]

theorem det_levelDiagonal (N : ℤ) : (dg N).det = N := by
  simp [dg, Matrix.det_fin_two_of]

theorem det_cmMat (a b c κ : ℤ) : (cmMat a b c κ).det = κ * (κ + b) + a * c := by
  simp [cmMat, Matrix.det_fin_two_of]
  ring

theorem det_cmMat_I : (cmMat 1 0 1 1).det = 2 := by
  rw [det_cmMat]; norm_num

theorem mRel_cmMat_I : MobiusRel (cmMat 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [det_cmMat_I]; norm_num, ?_⟩
  simp [cmMat]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end ZilberPinkModularCurves.J
