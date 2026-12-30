import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Main
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

noncomputable section

def LatticeIsogenyEstimate : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * DegreeParameter ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def LatticeIsogenyEstimateExplicit : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N →
    46000 ≤ isogenyEstimateParam (Module.finrank ℚ K1) (hgt l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * DegreeParameter (isogenyEstimateParam (Module.finrank ℚ K1) (hgt l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ isogenyEstimateParam (Module.finrank ℚ K1) (hgt l1) Λ.N ^ 90

namespace IsogenyEstimateLattice

theorem map_int_ne_zero_and_degreeOf_lt (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro h0'
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [h0', map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end IsogenyEstimateLattice

theorem latticeIsogenyEstimate_holds : LatticeIsogenyEstimate := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh hℓ1 hℓ2 hβ
  obtain ⟨F, hF0, hFd, hFk⟩ := auxiliaryFunction_holds l Λ ℓ K1 ι l1 r hι hg hh hℓ1 hℓ2
  obtain ⟨hG0, hGd⟩ := IsogenyEstimateLattice.map_int_ne_zero_and_degreeOf_lt F (DegreeParameter ℓ) hF0 hFd
  have h1 : Λ.N ≤ (144 * DegreeParameter ℓ) ^ 6 :=
    zeroEstimate_holds l Λ (DegreeParameter ℓ) (VanishingOrderParameter ℓ) (nine_mul_degree_sq_add_one_lt_vanishingOrder ℓ (by omega)) _ hG0 hGd hFk hβ
  exact ⟨h1, h1.trans (zero_le ℓ (by omega))⟩

theorem latticeIsogenyEstimateExplicit_holds : LatticeIsogenyEstimateExplicit := by
  intro l Λ K1 _ _ ι l1 r hι hg hh hℓ2 hβ
  refine latticeIsogenyEstimate_holds l Λ _ K1 ι l1 r hι hg hh ?_ hℓ2 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤
      (isogenyEstimateParam (Module.finrank ℚ K1) (hgt l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (h0 l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (isogenyEstimateParam (Module.finrank ℚ K1) (hgt l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end IsogenyEstimate.TranscendenceArgument
