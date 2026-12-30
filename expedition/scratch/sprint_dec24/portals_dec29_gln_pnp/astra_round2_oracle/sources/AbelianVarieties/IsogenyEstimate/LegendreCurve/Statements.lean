import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def C1a : Prop :=
  ∀ (Om Om' : Type) [Field Om] [Field Om'] [CharZero Om] [DecidableEq Om] [DecidableEq Om']
    (φ : Om →+* Om') (l : Om),
    ∃ m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def FrameParameterNeZeroOne : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def FrameMapsToLegendre : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : Pt W, fr.pt (P + Q) = fr.pt P + fr.pt Q) ∧ Function.Bijective fr.pt

def FrameCoordinatesGaloisAction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : Pt W,
      xc (fr.pt (gal W σ P)) = σ (xc (fr.pt P)) ∧
        F.yc (fr.pt (gal W σ P)) = σ fr.s / fr.s * σ (F.yc (fr.pt P))

def C1j : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (Leg fr.lam).c₄ ^ 3 / (Leg fr.lam).Δ

def LegendreSumDifferenceFormula : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ S T : (Leg l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      xc (S + T) * xc (S - T) * (xc S - xc T) ^ 2 = (xc S * xc T - l) ^ 2 ∧
        (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
          2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T

def LegendreAbscissaIdentity : Prop :=
  ∀ (Om : Type) [Field Om] (l xS xT : Om),
    2 * (xS + xT) * (xS * xT + l) + 4 * a2 l * xS * xT =
      2 * xT * (xS - xT) ^ 2 + 2 * (derivative (f l)).eval xT * (xS - xT) + 4 * (f l).eval xT

def LegendreDuplicationFormula : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ T : (Leg l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (xc T) ≠ 0 ∧ xc (2 • T) = (xc T ^ 2 - l) ^ 2 / (4 * (f l).eval (xc T))

def LegendreTwoTorsionTranslate : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (Leg l).toAffine.Point, T ≠ 0 → T ≠ e0 l hl → xc (T + e0 l hl) = l / xc T

def LegendreHomogeneousAdditionFormula : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ S T : (Leg l).toAffine.Point, S ≠ 0 → T ≠ 0 → xc S * xc T ≠ l →
      (S + T ≠ 0 → xc (S + T) ≠ 0) ∧ (S - T ≠ 0 → xc (S - T) ≠ 0) ∧
        Polynomial.C ((xc S * xc T - l) ^ 2) * (X - Polynomial.C (xc (S + T))⁻¹) *
            (X - Polynomial.C (xc (S - T))⁻¹) =
          Polynomial.C ((xc S * xc T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T) * X +
            Polynomial.C ((xc S - xc T) ^ 2)

def TorsionAbscissaValuationBound : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Om Γ₀) (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (xc T) * v (n : Om) ^ 2 ≤ max 1 (v l)

def LegendreTorsionComplexBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def TorsionCoordinatesIntegral : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (O : ValuationSubring Om) (l : Om)
    (n : ℕ), 0 < n → O.valuation (2 * (n : Om)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (Leg l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (xc T) ≤ 1 ∧ O.valuation (V.yc T) ≤ 1

def C4y : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (O : ValuationSubring Om) (l : Om)
    (n : ℕ), 0 < n → O.valuation (2 * (n : Om)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (Leg l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.yc T) = 1

def C4diff : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (O : ValuationSubring Om) (l : Om)
    (n : ℕ), 0 < n → O.valuation (2 * (n : Om)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (Leg l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (xc S - xc T) = 1

def C5 : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (w : AddValuation Om (WithTop ℤ))
    (l : Om) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (K0 : Subfield Om) (e wl : ℕ),
      w (2 * (ord l C : Om)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (KernelXPolynomial l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (Leg l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (xc T) = 0)) ∧ e0 l hl ∉ C0 ∧
            ord l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def C6a : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C], e0 l hl ∉ C →
      V.gam l C = (ord l C : Om) * l +
        ∑ᶠ T ∈ Cstar l C, (2 * a2 l * xc (T + e0 l hl) + 3 * xc (T + e0 l hl) ^ 2)

def C6b : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C], e0 l hl ∉ C →
      ∀ K0 : Subfield Om, l ∈ K0 → (∀ i : ℕ, (KernelXPolynomial l C).coeff i ∈ K0) → V.gam l C ∈ K0

def C6c : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (w : AddValuation Om (WithTop ℤ))
    (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      (∀ T ∈ Cstar l C, w (xc T) = 0) → w (V.gam l C) = ord l C • w l

end

end IsogenyEstimate.C
