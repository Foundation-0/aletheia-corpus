/- Reading edition
Shows that the tail of a zero-sum vector without vanishing subsums has height at most
the full height, and the full height exceeds the tail height by at most the logarithm
of the remaining length.
-/

import P.Roth.Z.ZeroSumFrameAndHeightSpecifications
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_norm_pos2 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)

private theorem finite_norm_pos2 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm2 v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)

private theorem finprod_finite_places_pos {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem relative_height_pos2 {y : Fin n → K} (hy : y ≠ 0) : 0 < relativeMultiplicativeHeight y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos2 w hy) _)
    (finprod_finite_places_pos fun v => finite_norm_pos2 v hy)

private theorem finitePlace_sum_le2 (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NumberField K] in
private theorem tail_ne_zero_of_no_vanishing_subsum (hn : 1 ≤ n) {x : Fin (n + 1) → K} (hx : NoVanishingSubsum x) :
    (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have hSingletonNeUniv : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) hSingletonNeUniv
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)

theorem zero_sum_tail_height_bounds : zeroSumTailHeightBounds := by
  intro K _ _ n hn x hs hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := tail_ne_zero_of_no_vanishing_subsum hn hx
  have hXNeZero : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm2 w (fun j : Fin n => x j.succ) ≤ infiniteNorm2 w x := by
    intro w
    simp only [infiniteNorm2]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ n * infiniteNorm2 w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [infiniteNorm2]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, finiteNorm2 v x = finiteNorm2 v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [finiteNorm2]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact finitePlace_sum_le2 v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm2 w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_pos2 w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (infinite_norm_pos2 w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, infiniteNorm2 w (fun j : Fin n => x
          j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * infiniteNorm2 w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_pos2 w hXNeZero).le _)
            (fun w _ => pow_le_pow_left₀ (infinite_norm_pos2 w hXNeZero).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hTailFiniteProdPos : 0 < ∏ᶠ v : FinitePlace K, finiteNorm2 v (fun j : Fin n => x j.succ) :=
    finprod_finite_places_pos fun v => finite_norm_pos2 v hy0
  have hR : relativeMultiplicativeHeight x = (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, finiteNorm2 v (fun j : Fin n => x j.succ) := by
    unfold relativeMultiplicativeHeight
    rw [finprod_congr hF]
  have hTailHeightEq : relativeMultiplicativeHeight (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, infiniteNorm2 w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm2 v (fun j : Fin n => x j.succ) := rfl
  have hTailHeightPos := relative_height_pos2 hy0
  have hTailHeightLe : relativeMultiplicativeHeight (fun j : Fin n => x j.succ) ≤ relativeMultiplicativeHeight x := by
    rw [hR, hTailHeightEq]
    exact mul_le_mul_of_nonneg_right hP1 hTailFiniteProdPos.le
  have hHeightLeScaledTail : relativeMultiplicativeHeight x ≤ (n : ℝ) ^ Module.finrank ℚ K *
      relativeMultiplicativeHeight (fun j : Fin n => x j.succ) := by
    rw [hR, hTailHeightEq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 hTailFiniteProdPos.le
  constructor
  · unfold absoluteLogProjectiveHeight
    exact div_le_div_of_nonneg_right (Real.log_le_log hTailHeightPos hTailHeightLe) hd.le
  · unfold absoluteLogProjectiveHeight
    have hLogHeightBound : Real.log (relativeMultiplicativeHeight x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (relativeMultiplicativeHeight (fun j : Fin n => x j.succ)) := by
      calc Real.log (relativeMultiplicativeHeight x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * relativeMultiplicativeHeight (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (hTailHeightPos.trans_le hTailHeightLe) hHeightLeScaledTail
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' hTailHeightPos.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end ArithBounds.SubspaceTheorem2
