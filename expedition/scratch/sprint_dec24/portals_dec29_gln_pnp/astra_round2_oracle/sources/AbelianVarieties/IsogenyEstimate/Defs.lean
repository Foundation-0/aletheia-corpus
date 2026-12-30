import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Curve

variable {Om : Type*} [Field Om] [CharZero Om] [DecidableEq Om]

def f (l : Om) : Om[X] := X * (X - 1) * (X - Polynomial.C l)

def a2 (l : Om) : Om := -(1 + l)

def Leg (l : Om) : WeierstrassCurve Om := { a₁ := 0, a₂ := a2 l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero Om] [DecidableEq Om] in
theorem leg_nonsingular_zero {l : Om} (hl : l ≠ 0) : (Leg l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, Leg], Or.inl ?_⟩
  simpa [Leg] using hl

def e0 (l : Om) (hl : l ≠ 0) : (Leg l).toAffine.Point := .some 0 0 (leg_nonsingular_zero hl)

def xc {W : WeierstrassCurve.Affine Om} : W.Point → Om
  | .zero => 0
  | .some x _ _ => x

variable (l : Om) (C : AddSubgroup (Leg l).toAffine.Point)

abbrev Cstar : Set (Leg l).toAffine.Point := (C : Set (Leg l).toAffine.Point) \ {0}

def ord : ℕ := Nat.card C

def sx : Om := ∑ᶠ T ∈ Cstar l C, xc T

def sf : Om := ∑ᶠ T ∈ Cstar l C, (f l).eval (xc T)

def KernelXPolynomial : Om[X] := ∏ᶠ T ∈ Cstar l C, (X - Polynomial.C (xc T))

def ratFuncDeriv (z : RatFunc Om) : RatFunc Om :=
  algebraMap Om[X] (RatFunc Om) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap Om[X] (RatFunc Om) z.denom) ^ 2

def Lam : RatFunc Om :=
  algebraMap Om[X] (RatFunc Om) (derivative (KernelXPolynomial l C)) /
    ((ord l C : RatFunc Om) * algebraMap Om[X] (RatFunc Om) (KernelXPolynomial l C))

def M (z : RatFunc Om) : RatFunc Om :=
  algebraMap Om[X] (RatFunc Om) (derivative (f l)) * z +
    2 * algebraMap Om[X] (RatFunc Om) (f l) * ratFuncDeriv z

def t1 : Om := ∑ᶠ T ∈ Cstar l C, (derivative (f l)).eval (xc T)

def t2 : Om :=
  ∑ᶠ T ∈ Cstar l C, (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T))

def g : Om[X] :=
  X ^ 3 + Polynomial.C (a2 l) * X ^ 2 + Polynomial.C (l - 5 * t1 l C) * X +
    Polynomial.C (-4 * a2 l * t1 l C - 7 * t2 l C)

def gh : Om[X] :=
  (g l C).comp (Polynomial.C (ord l C : Om) * X - Polynomial.C (a2 l / 3)) *
    Polynomial.C (1 / (ord l C : Om) ^ 3)

def Q : Om := (a2 l ^ 2 - 3 * (l - 5 * t1 l C)) / (9 * (ord l C : Om) ^ 2)

def R : Om :=
  (2 * a2 l ^ 3 / 27 - a2 l * (l - 5 * t1 l C) / 3 + (-4 * a2 l * t1 l C - 7 * t2 l C)) /
    (2 * (ord l C : Om) ^ 3)

def p : Om := (a2 l / 3 - sx l C) / (ord l C : Om)

def P : Om := p l C + l

def a : Om := 1 / (2 * l * (l - 1))

def vel : Fin 5 → Om := ![l, a l, P l C, Q l C, R l C]

theorem gh_eq (hn : (ord l C : Om) ≠ 0) :
    gh l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite Om := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [gh, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero Om] [DecidableEq Om] in
theorem ratFuncDeriv_algebraMap (q : Om[X]) :
    ratFuncDeriv (algebraMap Om[X] (RatFunc Om) q) = algebraMap Om[X] (RatFunc Om) (derivative q) := by
  simp [ratFuncDeriv, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end Curve

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev FiveVariablePolynomialRing : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := FiveVariablePolynomialRing ℤ

def VariableL : FiveVariablePolynomialRing k := X 0
def VariableA : FiveVariablePolynomialRing k := X 1
def VariableP : FiveVariablePolynomialRing k := X 2
def VariableQ : FiveVariablePolynomialRing k := X 3
def VariableR : FiveVariablePolynomialRing k := X 4

def e : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) :=
  (VariableP k ^ 2 - VariableQ k) • pderiv 2 + (4 * (VariableP k * VariableQ k - VariableR k)) • pderiv 3 +
    (6 * (VariableP k * VariableR k - VariableQ k ^ 2)) • pderiv 4

def h : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) :=
  (2 * VariableP k) • pderiv 2 + (4 * VariableQ k) • pderiv 3 + (6 * VariableR k) • pderiv 4

def ff : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) := pderiv 2

def cY : FiveVariablePolynomialRing k := VariableA k * VariableL k * (VariableL k - 1)

def D : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) :=
  pderiv 0 - (2 * VariableA k ^ 2 * (2 * VariableL k - 1)) • pderiv 1 + VariableA k • e k + cY k • ff k

def r0 : FiveVariablePolynomialRing k := 2 * VariableL k * (VariableL k - 1) * VariableA k - 1

def D2 : FiveVariablePolynomialRing k := VariableQ k ^ 3 - VariableR k ^ 2

def Good {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (r0 ℤ) = 0 ∧ aeval y (D2 ℤ) ≠ 0

theorem D_l : D k (VariableL k) = 1 := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem D_a : D k (VariableA k) = -(2 * VariableA k ^ 2 * (2 * VariableL k - 1)) := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem D_P : D k (VariableP k) = VariableA k * (VariableP k ^ 2 - VariableQ k) + cY k := by
  simp [D, e, ff, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem D_Q : D k (VariableQ k) = VariableA k * (4 * (VariableP k * VariableQ k - VariableR k)) := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem D_R : D k (VariableR k) = VariableA k * (6 * (VariableP k * VariableR k - VariableQ k ^ 2)) := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

end Ring

end

end IsogenyEstimate
