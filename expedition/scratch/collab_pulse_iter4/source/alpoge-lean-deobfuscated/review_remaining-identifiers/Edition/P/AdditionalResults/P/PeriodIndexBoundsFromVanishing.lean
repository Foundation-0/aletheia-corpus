/- Reading edition
Combines auxiliary polynomial existence with the multiplicity estimate to bound the
lattice index by ℓ⁹⁰, then specializes ℓ to the prescribed height scale.
-/

import Mathlib
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework
import P.AdditionalResults.A.AuxiliaryPolynomialExistence
import P.AdditionalResults.P.PeriodMultiplicityDegreeEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

noncomputable section

def PeriodIndexBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * leftKer ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def HeightScalePeriodIndexBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N →
    46000 ≤ isogenyHeightScale (Module.finrank ℚ K1) (affineHeight2 l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * leftKer (isogenyHeightScale (Module.finrank ℚ K1) (affineHeight2 l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ isogenyHeightScale (Module.finrank ℚ K1) (affineHeight2 l1) Λ.N ^ 90

namespace PeriodIndexReduction

theorem map_int_complex_ne_zero_and_degree (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro hContradiction
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [hContradiction, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end PeriodIndexReduction

theorem period_index_bounds : PeriodIndexBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh hAuxCondition hCond8 hβ
  obtain ⟨F, hF0, hFDeg, hFBound⟩ := exists_auxiliary_polynomial l Λ ℓ K1 ι l1 r hι hg hh hAuxCondition hCond8
  obtain ⟨hFMapNeZero, hFMapDeg⟩ := PeriodIndexReduction.map_int_complex_ne_zero_and_degree F (leftKer ℓ) hF0 hFDeg
  have h1 : Λ.N ≤ (144 * leftKer ℓ) ^ 6 :=
    multiplicity_degree_bound l Λ (leftKer ℓ) (Compat ℓ) (multiplicity_threshold_lt_order ℓ (by omega)) _ hFMapNeZero hFMapDeg hFBound hβ
  exact ⟨h1, h1.trans (projectorPairDet_pow_le ℓ (by omega))⟩

theorem height_scale_period_index_bounds : HeightScalePeriodIndexBounds := by
  intro l Λ K1 _ _ ι l1 r hι hg hh hCond8 hβ
  refine period_index_bounds l Λ _ K1 ι l1 r hι hg hh ?_ hCond8 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤
      (isogenyHeightScale (Module.finrank ℚ K1) (affineHeight2 l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (projective_height_properties l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (isogenyHeightScale (Module.finrank ℚ K1) (affineHeight2 l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end CyclicIsogenyBounds.PeriodMethod
