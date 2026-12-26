/- Reading edition
Uses subset and finite union estimates to derive ramification, discriminant multiplicity,
nearly linear and index-sensitive counting bounds from the core estimate and divisibility
hypotheses.
-/

import P.AdditionalResults.U.UniformNumberFieldCountingBounds
import P.ExplicitBounds.D.DiscriminantDividesPower
import P.ExplicitBounds.D.DiscriminantRadicalPowerBound
import P.ExplicitBounds.D.DiscriminantFibersOfFields
import P.ExplicitBounds.D.DiscriminantStatementDefinitions
import P.ExplicitBounds.D.DiscriminantBoundFromPrimeSupport

section

namespace ArithBounds.CountingFieldsBounds2.UniformCountConsequences
open CountingFields2
open _root_.NumberField Module

theorem at_most_mono {S T : Set EmbeddedNumberField} {x y : ℝ} (hT : FiniteWithCardAtMost T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : FiniteWithCardAtMost S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem at_most_of_bounded_union {S : Set EmbeddedNumberField} {T : ℕ → Set EmbeddedNumberField} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → FiniteWithCardAtMost (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : FiniteWithCardAtMost S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have hFibreCard : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have hmLeX : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmLeX hε) hC)
  refine at_most_mono ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum hFibreCard
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem unramified_outside_of_core {C : ℕ → ℕ} (core : DiscriminantSupportCountBound C) : FieldsUnramifiedOutsideBound
    (shiftedCubicConstant C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine at_most_mono (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (FieldCounting.DiscriminantTools.DerivationIntegrality.nat_abs_discr_le_pow_of_prime_dvd
        FieldCounting.DiscriminantTools.discr_dvd_pow_holds K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem multiplicity_of_unramified_outside2 {C : ℕ → ℕ} (h : FieldsUnramifiedOutsideBound C) :
    DiscriminantMultiplicityBound C :=
  fun g d hd D hD => at_most_mono (h g d hd D hD)
      (FieldCounting.DiscriminantTools.DiscriminantFibers.disc_fiber_subset_unramified_outside d D) le_rfl

theorem nearly_linear_of_unramified_outside {C : ℕ → ℕ} (h : FieldsUnramifiedOutsideBound C) : NearlyLinearFieldCountBound C := by
  intro g d hd X hX
  have hXPos2 : 0 < X := by linarith
  refine at_most_mono (at_most_of_bounded_union (T := FieldCounting.DiscriminantTools.DiscriminantFibers.fieldsOfDegreeDisc d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (multiplicity_of_unramified_outside2 h g d hd) hXPos2.le le_rfl
        (FieldCounting.DiscriminantTools.DiscriminantFibers.bounded_discr_subfields_subset_iunion d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add hXPos2, Real.rpow_one]
  ring

theorem malle_upper_of_unramified_outside2 {C : ℕ → ℕ} (index : FieldCounting.DiscriminantTools.RamifiedPrimeHasIndexPowerDivisor) (h :
    FieldsUnramifiedOutsideBound C) :
    MalleFieldCountBound C := by
  intro g d a hd ha X hX
  have hXPos2 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine at_most_mono (at_most_of_bounded_union (T :=
      FieldCounting.DiscriminantTools.DiscriminantFibers.fieldsOfDegreeUnramifiedOutside d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, hKProp, hidx⟩
    obtain ⟨hm0, hmBound, hprimes⟩ := FieldCounting.DiscriminantTools.RadicalDiscrBound.radical_discr_bounds index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine FieldCounting.DiscriminantTools.RadicalDiscrBound.le_rpow_one_div_of_pow_le ha (le_trans ?_ hKProp)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hmBound
  · rw [Real.rpow_add hXPos2]
    ring

end ArithBounds.CountingFieldsBounds2.UniformCountConsequences
