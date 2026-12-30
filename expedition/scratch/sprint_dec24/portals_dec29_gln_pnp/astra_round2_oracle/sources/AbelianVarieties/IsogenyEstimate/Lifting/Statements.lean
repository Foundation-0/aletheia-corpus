import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def LegendreCurveOverRing (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def fR (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section Objects

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

def evT : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨y1, hy⟩]

def pT : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (evT O x1 y1 hx hy))

instance pT.isPrime : (pT O x1 y1 hx hy).IsPrime := RingHom.ker_isPrime _

def AA : Type := Localization.AtPrime (pT O x1 y1 hx hy)

instance AA.commRing : CommRing (AA O x1 y1 hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.algebraPoly : Algebra (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.algebraO : Algebra O (AA O x1 y1 hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.isLocalization : IsLocalization (pT O x1 y1 hx hy).primeCompl (AA O x1 y1 hx hy) :=
  inferInstanceAs (IsLocalization (pT O x1 y1 hx hy).primeCompl
    (Localization.AtPrime (pT O x1 y1 hx hy)))

def al0 : AA O x1 y1 hx hy →+* O :=
  IsLocalization.lift (M := (pT O x1 y1 hx hy).primeCompl) (g := evT O x1 y1 hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def xA : AA O x1 y1 hx hy := algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 0)

def yA : AA O x1 y1 hx hy := algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 1)

def lA : AA O x1 y1 hx hy :=
  xA O x1 y1 hx hy - yA O x1 y1 hx hy ^ 2 * Ring.inverse (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))

def legendreDerivEval (u : AA O x1 y1 hx hy) : AA O x1 y1 hx hy := (derivative (fR (lA O x1 y1 hx hy))).eval u

noncomputable def multipleCoordinates₂ : ℕ → AA O x1 y1 hx hy × AA O x1 y1 hx hy
  | 0 => (0, 0)
  | 1 => (xA O x1 y1 hx hy, yA O x1 y1 hx hy)
  | 2 =>
    let ℓ := legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)
    ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (xA O x1 y1 hx hy) (xA O x1 y1 hx hy) ℓ,
      (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY (xA O x1 y1 hx hy) (xA O x1 y1 hx hy)
        (yA O x1 y1 hx hy) ℓ)
  | n + 3 =>
    let q := multipleCoordinates₂ (n + 2)
    let ℓ := (q.2 - yA O x1 y1 hx hy) * Ring.inverse (q.1 - xA O x1 y1 hx hy)
    ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX q.1 (xA O x1 y1 hx hy) ℓ,
      (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY q.1 (xA O x1 y1 hx hy) q.2 ℓ)

def hhA (N : ℕ) : AA O x1 y1 hx hy := (multipleCoordinates₂ O x1 y1 hx hy (N - 1)).1 - xA O x1 y1 hx hy

def veluLift (N : ℕ) : Fin 5 → AA O x1 y1 hx hy :=
  let l := lA O x1 y1 hx hy
  let x := fun i => (multipleCoordinates₂ O x1 y1 hx hy i).1
  let a2 := -(1 + l)
  let sx := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, legendreDerivEval O x1 y1 hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (fR l).eval (x i) + x i * legendreDerivEval O x1 y1 hx hy (x i))
  let n : AA O x1 y1 hx hy := N
  let p := (a2 * Ring.inverse 3 - sx) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end Objects

def UnitsO {L : Type} [Field L] (O : ValuationSubring L) (l0 : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation l0 = 1 ∧
    O.valuation (1 - l0) = 1

def VanishesOnValuationSubring {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev ToLaurentSeries {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def L1i : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (l0 x1 y1 : L)
    (h : (Leg l0).toAffine.Nonsingular x1 y1) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1 h) = N → UnitsO O l0 N →
      ∃ (hx : x1 ∈ O) (hy : y1 ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * yA O x1 y1 hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((multipleCoordinates₂ O x1 y1 hx hy i).1 - xA O x1 y1 hx hy)) ∧
        IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) ∧
        ((al0 O x1 y1 hx hy (lA O x1 y1 hx hy) : O) : L) = l0 ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : AA O x1 y1 hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (xA O x1 y1 hx hy))
              (α (yA O x1 y1 hx hy)))
            (hi : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy i).1)
              (α (multipleCoordinates₂ O x1 y1 hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def InvariantDerivationFormulas : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (l0 x1 y1 : L)
    (h : (Leg l0).toAffine.Nonsingular x1 y1) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1 h) = N → UnitsO O l0 N →
      ∀ (hx : x1 ∈ O) (hy : y1 ∈ O),
        ∃ d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) d ∧
          d (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy ∧
          d (yA O x1 y1 hx hy) = legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) ∧
          d (lA O x1 y1 hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (multipleCoordinates₂ O x1 y1 hx hy i).1 = 2 * (i : AA O x1 y1 hx hy) * (multipleCoordinates₂ O x1 y1 hx hy i).2 ∧
            d (multipleCoordinates₂ O x1 y1 hx hy i).2 = (i : AA O x1 y1 hx hy) * legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1) ∧
          al0 O x1 y1 hx hy (hhA O x1 y1 hx hy N) = 0 ∧
          ((al0 O x1 y1 hx hy (d (hhA O x1 y1 hx hy N)) : O) : L) = -2 * (N : L) * y1 ∧
          IsUnit (al0 O x1 y1 hx hy (d (hhA O x1 y1 hx hy N)))

open Classical in
def ParameterDerivationExists : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (l0 x1 y1 : L)
    (h : (Leg l0).toAffine.Nonsingular x1 y1) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1 h) = N → UnitsO O l0 N →
      ∀ (hx : x1 ∈ O) (hy : y1 ∈ O),
        (∃ DA : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) DA ∧
          DA (lA O x1 y1 hx hy) = 1 ∧ DA (hhA O x1 y1 hx hy N) = 0) ∧
        ∀ DA : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) DA →
          DA (lA O x1 y1 hx hy) = 1 → DA (hhA O x1 y1 hx hy N) = 0 →
            let Φ := IsogenyEstimate.G.derivSeries DA ((algebraMap O L).comp (al0 O x1 y1 hx hy))
            Φ (hhA O x1 y1 hx hy N) = 0 ∧
            Φ (lA O x1 y1 hx hy) = PowerSeries.C l0 + PowerSeries.X ∧
            ∃ hT : (Leg (ToLaurentSeries (Φ (lA O x1 y1 hx hy)))).toAffine.Nonsingular
                (ToLaurentSeries (Φ (xA O x1 y1 hx hy))) (ToLaurentSeries (Φ (yA O x1 y1 hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, ToLaurentSeries (Φ (veluLift O x1 y1 hx hy N i)) =
                vel (ToLaurentSeries (Φ (lA O x1 y1 hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (veluLift O x1 y1 hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def L2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (l0 x1 y1 l' x1' y1' : F) (h : (Leg l0).toAffine.Nonsingular x1 y1)
    (h' : (Leg l').toAffine.Nonsingular x1' y1'),
    5 ≤ N → addOrderOf (Point.some x1 y1 h) = N → addOrderOf (Point.some x1' y1' h') = N →
    Core.finitePlaceAbs w (2 * (N : F)) = 1 → Core.finitePlaceAbs w 3 = 1 → Core.finitePlaceAbs w (k.factorial : F) = 1 →
    Core.finitePlaceAbs w l0 = 1 → Core.finitePlaceAbs w (1 - l0) = 1 → Core.finitePlaceAbs w l' = 1 → Core.finitePlaceAbs w (1 - l') = 1 →
    Core.finitePlaceAbs w (x1' - x1) < 1 → Core.finitePlaceAbs w (y1' - y1) < 1 → l' ≠ l0 →
      Core.Taylor w (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)))
        (vel l' (AddSubgroup.zmultiples (Point.some x1' y1' h'))) k

def L3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (l0 x1 y1 : F)
    (h : (Leg l0).toAffine.Nonsingular x1 y1),
    l0 ≠ 0 → l0 ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 y1 h) = N →
      Core.Leaf (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h))) M → N ≤ 16 * M ^ 9

end

end IsogenyEstimate.L
