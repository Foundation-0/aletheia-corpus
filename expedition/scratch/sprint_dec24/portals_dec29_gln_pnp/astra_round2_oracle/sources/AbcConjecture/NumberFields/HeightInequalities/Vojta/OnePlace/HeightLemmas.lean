module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.OnePlace.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Merge
open AbcNumberFields.V.Rational NumberField Module AbcVojtaHyperbolicity

namespace HeightFacts

variable {F : Type} [Field F] [NumberField F]

theorem posLog_le_logHeight₁ (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hterm : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F, w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem abs_log_le_logHeight₁ (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := posLog_le_logHeight₁ x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := posLog_le_logHeight₁ x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem finrank_mul_ht (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end HeightFacts

theorem heightFacts : HeightFacts := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (HeightFacts.finrank_mul_ht x).symm ▸ HeightFacts.abs_log_le_logHeight₁ x v⟩

end AbcNumberFields.Extra.Vojta.Merge
