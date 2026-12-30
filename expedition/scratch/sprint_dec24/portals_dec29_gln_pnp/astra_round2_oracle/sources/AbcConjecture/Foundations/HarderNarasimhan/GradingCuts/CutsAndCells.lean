module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone PP PP.Sub
namespace HarderNarasimhan.GradingCuts
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top (hz : IsIntegerLabel z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_eq_bot (hz : IsIntegerLabel z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem iSup_step_Ioi (hz : IsIntegerLabel z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem law_half (hz : IsIntegerLabel z R) (m : ℤ) : z.law {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      Fil.law_Ici, Fil.law_Ici, step, sub_self]

variable (h : Fil.Opp z z') (hz : IsIntegerLabel z R)
include h hz

theorem isCompl_step (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  iSup_step_Ioi hz a ▸ h.symm.isCompl' a

theorem intLab_opp : IsIntegerLabel z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FiniteLengthSystem.length_add_of_isCompl (isCompl_step h hz a)
    have h₂ := FiniteLengthSystem.length_add_of_isCompl (isCompl_step h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (ValLat.eq_of_le_of_val_le (z'.anti (Int.le_ceil a)) (by rw [FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length]; linarith)).symm
  · have := isCompl_step h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_eq_bot hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := isCompl_step h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_eq_top hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem isCompl_int (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isCompl_step h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure IsCut (z z' : M.F) (R : ℕ) (e : ℤ → M.toPP.defEnd) : Prop where
  opp : Fil.Opp z z'
  int : IsIntegerLabel z R
  idem : ∀ m, e m * e m = e m
  img : ∀ m : ℤ, mapEnd (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, mapEnd (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_isCut : ∃ e, IsCut z z' R e := by
  choose e idem img ker using fun m => exists_idem_of_isCompl (isCompl_int h hz m)
  exact ⟨e, h, hz, idem, img, ker⟩

omit h hz
def cell (e : ℤ → M.toPP.defEnd) (m : ℤ) : M.toPP.defEnd := e m - e (m + 1)

namespace IsCut
variable {e : ℤ → M.toPP.defEnd} (c : IsCut z z' R e)
include c

theorem idem' (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem ker' (m : ℤ) : mapEnd (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem mul_of_le {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (mapEnd_top_le_iff (c.idem l)).1 (by rw [c.img, c.img]; exact z.anti (Int.cast_le.2 hl))

theorem mul_of_ge {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (mapEnd_top_le_iff (f := 1 - e l) (c.idem' m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem eq_zero {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  mapEnd_top_eq_bot.1 ((c.img m).trans (step_eq_bot c.int hm))

theorem eq_one {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (mapEnd_top_eq_bot.1 ((c.ker m).trans (step_eq_bot (intLab_opp c.opp c.int) (by omega))))).symm

theorem mul_cell_of_le {l m : ℤ} (hl : l ≤ m) : e l * cell e m = cell e m := by
  rw [cell, mul_sub, c.mul_of_le hl, c.mul_of_le (by omega)]

theorem mul_cell_of_lt {l m : ℤ} (hl : m < l) : e l * cell e m = 0 := by
  rw [cell, mul_sub, c.mul_of_ge hl.le, c.mul_of_ge (by omega), sub_self]

theorem cell_mul_of_le {l m : ℤ} (hl : l ≤ m) : cell e m * e l = cell e m := by
  rw [cell, sub_mul, c.mul_of_ge hl, c.mul_of_ge (by omega)]

theorem cell_mul_of_lt {l m : ℤ} (hl : m < l) : cell e m * e l = 0 := by
  rw [cell, sub_mul, c.mul_of_le hl.le, c.mul_of_le (by omega), sub_self]

theorem cell_idem (m : ℤ) : cell e m * cell e m = cell e m := by
  rw [cell.eq_1 e m, sub_mul, ← cell, c.mul_cell_of_le le_rfl, c.mul_cell_of_lt (by omega), sub_zero]

theorem cell_orth {l m : ℤ} (hl : l ≠ m) : cell e l * cell e m = 0 := by
  rw [cell.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mul_cell_of_le hl.le, c.mul_cell_of_le (by omega), sub_self]
  · rw [c.mul_cell_of_lt hl, c.mul_cell_of_lt (by omega), sub_self]

theorem sum_cell : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, cell e m = 1 := by
  have tele : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, cell e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.eq_one (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, cell]
      abel
  rw [tele R (by omega), c.eq_zero (by omega), sub_zero]

theorem img_cell (m : ℤ) : mapEnd (cell e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have cell_eq : e m * (1 - e (m + 1)) = cell e m := by rw [mul_sub, mul_one, c.mul_of_le (by omega), cell]
  rw [← c.img, ← c.ker', mapEnd_top_inf (c.idem m) (c.idem' _), cell_eq]
  rw [cell_eq, sub_mul, one_mul, c.mul_of_ge (by omega), cell]

theorem mapEnd_le_iSup {f : M.toPP.defEnd} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → cell e i * f = 0) :
    mapEnd f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (mapEnd (cell e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_cell, Finset.sum_mul]
  refine mapEnd_sum_le fun i _ => ?_
  by_cases hi : p i
  · exact (mapEnd_mul_top_le _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, mapEnd_zero]
    exact bot_le

theorem step_eq_iSup (m : ℤ) : z.step m = ⨆ i ≥ m, (mapEnd (cell e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.img]
    exact c.mapEnd_le_iSup fun i hi => c.cell_mul_of_lt (not_le.1 hi)
  · rw [c.img_cell]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem step_eq_iSup' (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (mapEnd (cell e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.ker']
    exact c.mapEnd_le_iSup fun i hi => by rw [mul_sub, mul_one, c.cell_mul_of_le (by omega), sub_self]
  · rw [c.img_cell]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem keepsSub_iff_cut (S : M.Sub Unit) : Fil.KeepsSub z z' S ↔ ∀ m, S.mapEnd (e m) ≤ S := by
  simp only [c.opp.keepsSub_iff, mapEnd_le_iff (c.idem _), c.img, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (law_half c.int m).1
    have half := (law_half (intLab_opp c.opp c.int) (1 - m)).2
    rwa [(law_half c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, half] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem keepsSub_iff (S : M.Sub Unit) : Fil.KeepsSub z z' S ↔ ∀ m, S.mapEnd (cell e m) ≤ S := by
  rw [c.keepsSub_iff_cut]
  refine ⟨fun hS m => (mapEnd_sub_le _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_cell, Finset.mul_sum]
  refine mapEnd_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mul_cell_of_le hi]
    exact hS i
  · rw [c.mul_cell_of_lt hi, mapEnd_zero]
    exact bot_le
end IsCut

end HarderNarasimhan.GradingCuts
end AbcFoundations
