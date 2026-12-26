/- Reading edition
Defines decidable certificate tests and an explicit finite search for period encodings
using bounds on presentation size, coefficients and torsion levels.
-/

import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.Periods.F.FinitePeriodCertificateTests

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Matrix Presentation3

abbrev RawEncoding (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : CompanionAlgebra f) (y : BoundedCoordinatePair (Fin g)
    (certificateDenominator g k) → CompanionAlgebra f)

def thetaValue2 {r t : ℕ} (l : BoundedCoordinatePair (Fin g) t) (b : BoundedCoordinatePair (Fin g) r) : CompanionAlgebra f :=
  twistedThetaSum2 ζ y (integerRepresentatives l) ((certificateDenominator g k / r) • integerRepresentatives b)

def CertificateRelations (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ : CompanionAlgebra f)
    (c : Finset (BoundedCoordinatePair (Fin g) k))
    (v : Fin m → BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) → CompanionAlgebra f) (o : Fin m → CompanionAlgebra f)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → CompanionAlgebra f) : Prop :=
  let M := certificateDenominator g k
  let t := fun (b : BoundedCoordinatePair (Fin g) (16 * k)) (l : BoundedCoordinatePair (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (integerRepresentatives b).1 ⬝ᵥ (integerRepresentatives a).2 - (integerRepresentatives b).2 ⬝ᵥ
      (integerRepresentatives a).1 then thetaValue2 k ζ y l b else 0
  let z := fun {r : ℕ} (b : BoundedCoordinatePair (Fin g) r) => thetaValue2 k ζ y (0 : BoundedCoordinatePair (Fin g) 1) b
  ((∃ a ∈ c, integerRepresentatives a = 0) ∧ ThetaInterpolationCriterion ζ y) ∧ (minorRank2 (Sum.elim v t) = minorRank2 v ∧
    minorRank2 v = minorRank2 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ minorRank2 F +
      minorRank2 (fun l (μ : Fin (relationDegree2 g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ relationDegree2 g (16 * k)) ∧
    (∀ l, integerRepresentatives l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : BoundedCoordinatePair (Fin g) 8, ScaledCoefficientDivisibility Z encodeCoordinatePair
      (fun b' : BoundedCoordinatePair (Fin g) 8 =>
        if ModEqPair 2 (integerRepresentatives b') (integerRepresentatives b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : BoundedCoordinatePair (Fin g) (16 * k), ModEqPair (16 * k / 9) (integerRepresentatives a) 0 →
      ModEqPair (16 * k / 9) (integerRepresentatives b) 0 →
      ScaledCoefficientDivisibility Z encodeCoordinatePair
        (fun b' : BoundedCoordinatePair (Fin g) (16 * k) =>
          if ModEqPair (16 * k / 3) (integerRepresentatives b') (integerRepresentatives b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (ModEqPair (4 * M * k) (integerRepresentatives l) ((4 * M) • integerRepresentatives a) →
      RatioInvariantOrScaledDivisibility Z κ (2 * δ) (v i l) (v i' l)) ∧
      (ModEqPair (16 * M / 3 * k) (integerRepresentatives l) ((16 * M / 3) • integerRepresentatives a) →
        RatioInvariantOrScaledDivisibility Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ : CompanionAlgebra f)
    (c : Finset (BoundedCoordinatePair (Fin g) k))
    (v : Fin m → BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) → CompanionAlgebra f) (o : Fin m → CompanionAlgebra f)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → CompanionAlgebra f) :
      Decidable (CertificateRelations k ζ y Z κ δ c v o F) := by
  unfold CertificateRelations
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def ExistsBoundedPresentation2 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CompanionAlgebra f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), IsAdmissible16 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CompanionAlgebra f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (ExistsBoundedPresentation2 T H B P) := by
  unfold ExistsBoundedPresentation2
  infer_instance

def IsCertifiedEncoding2 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      ExistsBoundedPresentation2 T H B fun {_ f} κ =>
  ∃ ζ ∈ powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), ∃ y ∈ Fintype.piFinset fun _ =>
    powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B),
      CertificateRelations k ζ y (boundedRoots f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (IsCertifiedEncoding2 T δ g k H B o F) := by
  unfold IsCertifiedEncoding2
  infer_instance

def encodeOriginAndForms {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    RawEncoding n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def boundedEncodings2 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (RawEncoding n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (relationDegree2 p.1 (16 * k)) → Fin p.2.1 =>
        PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n)) |
        IsCertifiedEncoding2 T δ p.1 k H B x.1 x.2}.image fun x => encodeOriginAndForms x.1 x.2

def discriminantBound3 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (PeriodAndCoordinateBounds.matrixLinearCombination2 T δ).det.num.natAbs + (b + n) + 3

end Reduction24.PeriodEncodingEnumeration

end

namespace Reduction24.PeriodEncodingEnumeration

def coordinateBound2 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def presentationInputBound2 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + coordinateBound2 D R A.factorial

def fieldSearchBound2 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  presentationInputBound2 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end Reduction24.PeriodEncodingEnumeration

namespace Reduction24.PeriodEncodingEnumeration

open Presentation3

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def encodingsOfHeightBound (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (RawEncoding n) :=
  let S := heightSupportEncodingBound (b + n) (discriminantBound3 T δ b) E
  let k := (dimensionAdjustedFactorialBound (b + n) S).factorial
  let H := presentationCoefficientBound (b + n) (discriminantBound3 T δ b) S + 2 * certificateDenominator b k ^ 2
  boundedEncodings2 T δ b k H (fieldSearchBound2 T H)

def periodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (RawEncoding n) :=
  encodingsOfHeightBound T (uniformLevelHeightBound e C (b + n)) δ b

end Reduction24.PeriodEncodingEnumeration
