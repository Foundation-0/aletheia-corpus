module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.FiltrationCut
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainAdditivity
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil

section Shift
variable {L : Type*} [RkLat L] (a : ℝ) (k : ℝ≥0) (y : Fil L)

def shift : ℤ := ⌊(mid a k y).mean⌋

def centeredMid : Fil L := (mid a k y).addConst (-shift a k y : ℤ)

def shiftedRest : Fil L := (rest a k y).addConst (shift a k y)

theorem shiftedRest_box_centeredMid : shiftedRest a k y ⊞₂ centeredMid a k y = y := by
  rw [shiftedRest, centeredMid, addConst_box, box_comm, addConst_box, box_comm, rest_box_mid, addConst_addConst]
  simp

theorem comonotone_shiftedRest_centeredMid : Comonotone (shiftedRest a k y) (centeredMid a k y) :=
  (onChain_rest.addConst _).comono (onChain_mid.addConst _)

variable (hm : AbcFoundations.mass L = 1)
include hm

theorem abs_mean_centeredMid_le_one : |(centeredMid a k y).mean| ≤ 1 := by
  rw [centeredMid, mean_addConst, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mean, Int.lt_floor_add_one (mid a k y).mean]

theorem abs_shift_le : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TameOperations.abs_mean_le_of_within hm (within_mid (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mean, Int.lt_floor_add_one (mid a k y).mean]

theorem within_centeredMid : (centeredMid a k y).Within (2 * k + 1) :=
  (within_addConst within_mid (by simpa only [Int.cast_neg, abs_neg] using abs_shift_le a k y hm)).mono
    (by linarith)

theorem exists_near_shiftedRest {v : Fil L} {r : ℝ} (h : v.Within r) :
    ∃ w : Fil L, w.Within (r + (2 * k + 1)) ∧ dist (shiftedRest a k y) w ≤ dist y v :=
  ⟨(rest a k v).addConst (shift a k y), (within_addConst (within_rest h) (abs_shift_le a k y hm)).mono (by linarith),
    (dist_addConst _ _ _).trans_le (dist_rest_le y v)⟩

theorem dist_centered_window_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (centeredMid a k y).ctr (t • ind (y.step j)).ctr ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have window : dist (mid a k y) (k • ind (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (dist_mid_sq (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : HCone.nrm (ind (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (nrm_nonneg _)).1 ((nrm_ind_sq _).trans_le ((val_le_mass _).trans_eq hm))
  have ray : dist (k • ind (y.step j)) (t • ind (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_ray k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [centeredMid, centered_addConst hm]
  exact (dist_centered_le₂ hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add window ray))
end Shift

section Labels
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem ceil_le_iff (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem intLab_mid (h : HarderNarasimhan.IsIntegerLabel y ρ) : HarderNarasimhan.IsIntegerLabel (mid a k y) k := by
  refine .of_within (fun c => ?_) within_mid
  have low := ceil_le_iff c 0
  have high := ceil_le_iff c k
  push_cast at low high
  simp only [mid_step, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem intLab_rest (h : HarderNarasimhan.IsIntegerLabel y ρ) : HarderNarasimhan.IsIntegerLabel (rest a k y) (ρ + k) := by
  refine .of_within (fun c => ?_) ((within_rest h.within).mono (by simp))
  simp only [rest_step, NNReal.coe_natCast, ceil_le_iff, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem natAbs_shift_le (hm : AbcFoundations.mass (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := abs_shift_le a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem isIntegerLabel_centeredMid (hm : AbcFoundations.mass (M.Sub Unit) = 1) (h : HarderNarasimhan.IsIntegerLabel y ρ) : HarderNarasimhan.IsIntegerLabel (centeredMid a k y) (2 * k + 1) :=
  ((intLab_mid a k h).addConst _).of_le (by have := natAbs_shift_le a k hm y; omega)

theorem isIntegerLabel_shiftedRest (hm : AbcFoundations.mass (M.Sub Unit) = 1) (h : HarderNarasimhan.IsIntegerLabel y ρ) :
    HarderNarasimhan.IsIntegerLabel (shiftedRest a k y) (ρ + (2 * k + 1)) :=
  ((intLab_rest a k h).addConst _).of_le (by have := natAbs_shift_le a k hm y; omega)
end Labels

section Heights
variable {R : Regime} {S : Setup R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem fin_centeredMid (h : S.A.Fin' y) : S.A.Fin' (centeredMid a k y) := h.of_steps (onChain_mid.addConst _)

theorem fin_shiftedRest (h : S.A.Fin' y) : S.A.Fin' (shiftedRest a k y) := h.of_steps (onChain_rest.addConst _)

theorem D_shiftedRest_add_D_centeredMid (h : HarderNarasimhan.IsIntegerLabel y ρ) : S.d.D (shiftedRest a k y) + S.d.D (centeredMid a k y) = S.d.D y := by
  have labR := isIntegerLabel_shiftedRest a k (TameOperations.mass_one S.A) h
  have labM := isIntegerLabel_centeredMid a k (TameOperations.mass_one S.A) h
  obtain ⟨lab, sum⟩ := Setup.sum_step_box_comono labR labM (comonotone_shiftedRest_centeredMid _ _ y) S.d.deg
  rw [← lab.integral_step _ S.d.deg_bot S.d.deg_top, ← labR.integral_step _ S.d.deg_bot S.d.deg_top,
    ← labM.integral_step _ S.d.deg_bot S.d.deg_top, shiftedRest_box_centeredMid] at sum
  simp only [Degree.D, sum, neg_add]

theorem exists_best_step (fin : S.A.Fin' y) (h : HarderNarasimhan.IsIntegerLabel y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (centeredMid a k y) := by
  obtain ⟨j, hj, best⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • ind (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.D_ind, ← NNReal.coe_natCast, ← S.d.D_smul _ 0, addConst_zero]
  rw [← flat, centeredMid, TameOperations.D_addConst]
  refine neg_le_neg (integral_mono (S.d.integrable_deg (fin.of_steps onChain_mid))
    (S.d.integrable_deg ((Arith.Fin'.ind (fin.2 _)).smul _)) fun c => ?_)
  simp only [mid_step, smul_ind_step, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine best _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end Heights

end AbcFoundations.Heights.FiltrationInterval
