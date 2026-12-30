module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerGradings
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace RangeChange
open PP PP.Sub
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Cells
variable {c : Cells M} {π : ℤ → M.toPP.defEnd}

theorem cell_le_smul (img : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.mapEnd (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fil.zero_step]
  · rw [img, Fil.smul_step (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem mapEnd_smul_step (orth : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).mapEnd (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, HCone.zero_smul', Fil.zero_def, Fil.const_step_of_lt (by simpa using hb), Sub.mapEnd_bot]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [Fil.smul_step (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FiniteLengthSystem.mapEnd_iSup]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FiniteLengthSystem.mapEnd_iSup]
    exact iSup_eq_bot.2 fun hi => by rw [← mapEnd_mul, orth m i (lt.trans_le hi).ne, mapEnd_zero]

theorem inf_le_of_cells (orth : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).mapEnd (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← mapEnd_one (x.step a ⊓ _), ← total]
  refine mapEnd_sum_le fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (mapEnd_mono _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (mapEnd_mono _ inf_le_right).trans ((mapEnd_smul_step orth steps n hb).trans_le bot_le)

theorem mapEnd_le_box (img : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).mapEnd (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.addConst (n * m : ℤ)).step a).mapEnd (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := Fil.inf_le_box_step x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [Fil.addConst_step, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((mapEnd_mono _ le_top).trans (cell_le_smul img n m))).trans box
end Cells

end RangeChange
end HarderNarasimhan
end AbcFoundations
