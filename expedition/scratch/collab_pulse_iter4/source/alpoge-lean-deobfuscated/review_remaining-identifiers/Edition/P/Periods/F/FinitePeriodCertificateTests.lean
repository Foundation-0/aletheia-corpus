/- Reading edition
Defines bounded searches in rational companion matrix algebras, weighted coefficient
divisibility tests, and a decidable theta interpolation criterion using ranks computed
from minors.
-/

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import P.ExplicitBounds.E.ExplicitArithmeticBoundFunctions

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

def certificateDenominator (g k : ℕ) : ℕ := 16 * k * relationDegree2 g (16 * k)

def encodeCoordinatePair {g r : ℕ} (b : BoundedCoordinatePair (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

end Reduction24

end

namespace ArithBounds.EffectiveBounds.PeriodAndCoordinateBounds

open Finset Module

def boundedRationals3 (B : ℕ) : Finset ℚ :=
  (range (2 * B + 1) ×ˢ range B).image fun z => (z.1 - B) / (z.2 + 1)

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def matrixLinearCombination2 (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ i, v i • (T i).map Int.cast

def boundedRationalCoordinates (B : ℕ) : Finset (Fin n → ℚ) := Fintype.piFinset fun _ =>
  boundedRationals3 (n.factorial * (n * ((∑ i, ∑ j, ∑ k, (T i j k).natAbs) + B ^ 2) ^ 2) ^ n * B)

end ArithBounds.EffectiveBounds.PeriodAndCoordinateBounds

section
open ArithBounds.EffectiveBounds
namespace Reduction24.PeriodEncodingEnumeration

open Finset Matrix

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def companionMatrix3 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def CompanionAlgebra : Type := Algebra.adjoin ℚ {companionMatrix3 f}

instance : CommRing (CompanionAlgebra f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {companionMatrix3 f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (CompanionAlgebra f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {companionMatrix3 f}))

instance : DecidableEq (CompanionAlgebra f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def companionRoot : CompanionAlgebra f := ⟨companionMatrix3 f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def powerBasisCombinations (Q : Finset ℚ) : Finset (CompanionAlgebra f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • companionRoot f ^ i.1

def boundedRoots (B : ℕ) : Finset (CompanionAlgebra f) :=
  {r ∈ powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def quadratic_packing_normal_form (r x : CompanionAlgebra f) : CompanionAlgebra f := ∑ i, x.1 i 0 • r ^ i.1

def IsAdmissible16 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → CompanionAlgebra f) :
    Prop :=
  (∀ x ∈ powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))),
    x = 0 ∨ x.1.det ≠ 0) ∧ #(boundedRoots f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H,
        P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : CompanionAlgebra f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → CompanionAlgebra f) :
    Decidable (IsAdmissible16 T H B κ) := by
  unfold IsAdmissible16
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (CompanionAlgebra f)) (w : ι → ℕ) (z : ι →
    CompanionAlgebra f)

def weightedProductCoefficient (k : ℕ) : ℚ :=
  (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, quadratic_packing_normal_form r (z (j r))).1 0 0

def ImportedBelow (u : CompanionAlgebra f) : Prop :=
  let a := weightedProductCoefficient Z w z
  let a' := weightedProductCoefficient Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : CompanionAlgebra f) : Decidable (ImportedBelow Z w z u) := by
  unfold ImportedBelow
  infer_instance

def denominatorDeterminantBound (x : CompanionAlgebra f) : ℕ :=
  (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def ScaledCoefficientDivisibility (δ u : CompanionAlgebra f) : Prop :=
  ImportedBelow Z w z (δ ^ ((s + 1) * (denominatorDeterminantBound u * ∑ i, denominatorDeterminantBound (z i))) * u)

instance (δ u : CompanionAlgebra f) : Decidable (ScaledCoefficientDivisibility Z w z δ u) :=
  inferInstanceAs (Decidable (ImportedBelow _ _ _ _))

end

variable (f) in
def traceDiscriminant : ℕ :=
  (of fun i j : Fin (s + 1) => (companionMatrix3 f ^ (i.1 + j.1)).trace).det.num.natAbs

def filteredPowerBasisElement (Z : Finset (CompanionAlgebra f)) (v : Fin (s + 1) → Fin (traceDiscriminant f + 1)) : CompanionAlgebra f :=
  let x := ∑ i, ((v i : ℕ) / traceDiscriminant f : ℚ) • companionRoot f ^ i.1
  if ImportedBelow Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def RatioInvariantOrScaledDivisibility {n : ℕ} (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ x y : CompanionAlgebra f) : Prop :=
  ∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) → quadratic_packing_normal_form r x * y = x * quadratic_packing_normal_form r y ∨
    ScaledCoefficientDivisibility Z (fun v => finFunctionFinEquiv v) (fun v =>
      quadratic_packing_normal_form r (filteredPowerBasisElement Z v) - filteredPowerBasisElement Z v) δ 1

instance {n : ℕ} (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ x y : CompanionAlgebra f) :
    Decidable (RatioInvariantOrScaledDivisibility Z κ δ x y) := by
  unfold RatioInvariantOrScaledDivisibility
  infer_instance

end Reduction24.PeriodEncodingEnumeration

end

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Matrix BoundedFourierSystems

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def minorRank2 {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ :=
  (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def ModEqPair (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop :=
  ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (ModEqPair q x y) := by
  unfold ModEqPair
  infer_instance

variable {M : ℕ} (ζ : R) (y : BoundedCoordinatePair (Fin g) M → R)

def twistedThetaSum2 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with ModEqPair M (l + u) (integerRepresentatives r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((integerRepresentatives r).1 ⬝ᵥ q' -
    (integerRepresentatives r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def gramConstrainedSum2 {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → BoundedCoordinatePair (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (integerRepresentatives (μ j)).1 i) ∧ ∀ i i', ∑ j,
      (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (integerRepresentatives (μ j)).2) % M ^ 2).toNat)

def ThetaInterpolationCriterion : Prop :=
  let D := relationDegreeBound2 (dimensionLevelPowerBound g M)
  let auxField := gramConstrainedSum2 (g := g) (M := M) (D := D) (t := dimensionLevelPowerBound g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : BoundedCoordinatePair (Fin g) 4, ∃ b, ModEqPair (M / 2) (integerRepresentatives b) ((M / 4) • integerRepresentatives a) ∧
      y b ≠ 0) ∧
      minorRank2 (fun o : Option _ => o.elim (fun μ => ∏ j,
        ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) auxField) =
        minorRank2 auxField

instance : Decidable (ThetaInterpolationCriterion ζ y) := by
  unfold ThetaInterpolationCriterion
  infer_instance

end Reduction24.PeriodEncodingEnumeration

end
