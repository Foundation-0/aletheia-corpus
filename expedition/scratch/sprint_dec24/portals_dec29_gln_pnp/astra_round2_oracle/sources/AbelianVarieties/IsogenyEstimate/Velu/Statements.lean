import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Objects

variable {Om : Type*} [Field Om] [DecidableEq Om]

def yc {W : WeierstrassCurve.Affine Om} : W.Point → Om
  | .zero => 0
  | .some _ y _ => y

variable (l : Om) (C : AddSubgroup (Leg l).toAffine.Point)

def VeluX₂ : RatFunc Om :=
  RatFunc.X + ∑ᶠ T ∈ Cstar l C,
    (algebraMap Om (RatFunc Om) ((derivative (f l)).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
      2 * algebraMap Om (RatFunc Om) ((f l).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2)

def VeluXNormalised : RatFunc Om :=
  (VeluX₂ l C + algebraMap Om (RatFunc Om) (a2 l / 3)) / (ord l C : RatFunc Om)

def Lop (ξ : RatFunc Om) : RatFunc Om :=
  2 * algebraMap Om[X] (RatFunc Om) (f l) * ratFuncDeriv ξ -
    algebraMap Om[X] (RatFunc Om) (derivative (f l)) * ξ

def gam : Om := l * ∏ᶠ T ∈ Cstar l C, l / xc T ^ 2

def oneVelu : Fin 6 → Om := ![1, l, a l, P l C, Q l C, R l C]

abbrev bc (L : Type*) [Field L] [Algebra Om L] [DecidableEq L] :
    (Leg l).toAffine.Point →+ ((Leg l).toAffine⁄L).Point :=
  Point.baseChange (W' := (Leg l).toAffine) Om L

end Objects

def V1a : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
    VeluXNormalised l C = RatFunc.X + algebraMap Om (RatFunc Om) (p l C) - M l (Lam l C)

def V1b : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) →
        RatFunc.eval (algebraMap Om L) (xc S) (VeluX₂ l C) =
          xc S + ∑ᶠ T ∈ Cstar l C, (xc (S + bc l L T) - algebraMap Om L (xc T))

def V1c : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) →
        yc S * RatFunc.eval (algebraMap Om L) (xc S) (ratFuncDeriv (VeluX₂ l C)) =
          ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), yc (S + bc l L T)

def V1d : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap Om L) (xc (S + bc l L U)) (VeluX₂ l C) =
            RatFunc.eval (algebraMap Om L) (xc S) (VeluX₂ l C) ∧
          yc (S + bc l L U) *
              RatFunc.eval (algebraMap Om L) (xc (S + bc l L U)) (ratFuncDeriv (VeluX₂ l C)) =
            yc S * RatFunc.eval (algebraMap Om L) (xc S) (ratFuncDeriv (VeluX₂ l C))

def V2a : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      algebraMap Om[X] (RatFunc Om) (f l) * ratFuncDeriv (VeluX₂ l C) ^ 2 = aeval (VeluX₂ l C) (g l C)

def V2b : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      algebraMap Om[X] (RatFunc Om) (f l) * ratFuncDeriv (VeluXNormalised l C) ^ 2 =
        (ord l C : RatFunc Om) * aeval (VeluXNormalised l C) (gh l C)

def LopEqCubicMul : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] (l : Om) (ξ : RatFunc Om),
    Lop l ξ = algebraMap Om[X] (RatFunc Om) (f l) * M l (ξ / algebraMap Om[X] (RatFunc Om) (f l))

def V3a : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc Om) (α β : Om),
      M l z = algebraMap Om (RatFunc Om) α + algebraMap Om (RatFunc Om) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def V3b : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (δ : Derivation ℤ Om Om), δ l = 1 →
      ∀ i : Fin 5, δ (vel l C i) = MvPolynomial.aeval (vel l C) (D ℤ (MvPolynomial.X i))

def V4 : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (Leg l).toAffine.Point) [Finite C] [Finite C'],
      ord l C = ord l C' → vel l C = vel l C' → C = C'

def V5 : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (vel l C) (D2 ℤ) ≠ 0

def V5good : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C], Good (vel l C)

def V6a : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      Height.logHeight (oneVelu l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * hgt l + 25 * Real.log (6 * (ord l C : ℝ))

def V6b : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C], e0 l hl ∉ C →
      hgt (gam l C) ≤ 2 * hgt l + 20 * Real.log (2 * (ord l C : ℝ))

end

end IsogenyEstimate.V
