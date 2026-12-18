module

public import Erdos352.Analysis.Fourier.FrequencyPartition

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

public section

open Function Set
open scoped BigOperators ContDiff

namespace Erdos352

theorem exists_finset_sum_unitTranslateBump_mul_eq_one (upper : ℝ) {scale : ℝ}
    (hscale : 1 ≤ scale) :
    ∃ indices : Finset ℤ, (indices.card : ℝ) ≤ (max upper 1 + 1) * scale ∧
      (∀ index ∈ indices, (index : ℝ) / scale ∈ Icc 0 (max upper 1)) ∧
      ∀ ratio ∈ Icc 0 (upper - 1),
        ∑ index ∈ indices, unitTranslateBump (scale * ratio - (index : ℝ)) = 1 := by
  let edge := scale * (max upper 1 - 1)
  let endpoint := ⌊edge⌋ + 1
  have hs : 0 < scale := zero_lt_one.trans_le hscale
  have hedge : 0 ≤ edge := mul_nonneg hs.le (sub_nonneg.mpr (le_max_right _ _))
  have hend : 0 ≤ endpoint := by
    dsimp only [endpoint]
    have := Int.floor_nonneg.mpr hedge
    omega
  have hcast : (endpoint : ℝ) = (⌊edge⌋ : ℝ) + 1 := by
    simp only [endpoint, Int.cast_add, Int.cast_one]
  refine ⟨Finset.Icc 0 endpoint, ?_, ?_, ?_⟩
  · rw [Int.card_Icc, sub_zero, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_one, hcast]
    nlinarith only [Int.floor_le edge, hscale, show edge = scale * (max upper 1 - 1) from rfl]
  · intro index hindex
    have hmem := Finset.mem_Icc.mp hindex
    have hu : (index : ℝ) ≤ (endpoint : ℝ) := by exact_mod_cast hmem.2
    refine ⟨div_nonneg (by exact_mod_cast hmem.1) hs.le, (div_le_iff₀ hs).mpr ?_⟩
    rw [hcast] at hu
    nlinarith only [hu, Int.floor_le edge, hscale,
      show edge = scale * (max upper 1 - 1) from rfl]
  · intro ratio hratio
    have hscaled : scale * ratio ≤ edge :=
      mul_le_mul_of_nonneg_left (by linarith [hratio.2, le_max_left upper 1]) hs.le
    exact sum_Icc_unitTranslateBump_eq_one
      (Int.floor_nonneg.mpr (mul_nonneg hs.le hratio.1))
      (by simpa only [endpoint, add_comm] using add_le_add_right (Int.floor_mono hscaled) 1)

theorem exists_contDiff_unitTranslateBump_enlargement :
    ∃ bump : ℝ → ℝ, ContDiff ℝ ∞ bump ∧ EqOn bump 1 (Icc (-1) 1) ∧
      tsupport bump ⊆ Icc (-2) 2 := by
  obtain ⟨bump, hsmooth, -, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Ioo (-2 : ℝ) 2) (t := Icc (-1) 1)
      isOpen_Ioo isClosed_Icc (fun _ hp ↦ ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  exact ⟨bump, hsmooth, fun _ hp ↦ (hone _).mp hp,
    closure_minimal (hsupport ▸ Ioo_subset_Icc_self) isClosed_Icc⟩

theorem card_filter_sub_ne_zero_le {bump : ℝ → ℝ}
    (hsupport : support bump ⊆ Icc (-2) 2) (value : ℝ) (indices : Finset ℤ) :
    (indices.filter fun index : ℤ ↦ bump (value - (index : ℝ)) ≠ 0).card ≤ 5 := by
  classical
  have hsubset : (indices.filter fun index : ℤ ↦ bump (value - (index : ℝ)) ≠ 0) ⊆
      Finset.Icc (⌊value⌋ - 2) (⌊value⌋ + 2) := by
    intro index hindex
    have hmem := hsupport (show value - (index : ℝ) ∈ support bump from
      (Finset.mem_filter.mp hindex).2)
    have hl := Int.floor_mono (show value - 2 ≤ (index : ℝ) by linarith [hmem.2])
    have hu := Int.floor_mono (show (index : ℝ) ≤ value + 2 by linarith [hmem.1])
    simpa only [Finset.mem_Icc, Int.floor_sub_ofNat, Int.floor_add_ofNat, Int.floor_intCast]
      using And.intro hl hu
  refine (Finset.card_le_card hsubset).trans ?_
  rw [Int.card_Icc]
  have hcount : ⌊value⌋ + 2 + 1 - (⌊value⌋ - 2) = 5 := by omega
  simp [hcount]

end Erdos352
