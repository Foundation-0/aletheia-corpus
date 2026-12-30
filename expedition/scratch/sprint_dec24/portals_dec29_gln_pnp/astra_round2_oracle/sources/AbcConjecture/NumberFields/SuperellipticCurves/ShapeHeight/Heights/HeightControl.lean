module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

namespace HeightControlOf

theorem logHeight₁_algebraMap (hB : LogHeightBaseChange) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem shapeHeight_nonneg {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ shapeHeight g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem eval_prod_self {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end HeightControlOf

open HeightControlOf in
theorem heightControlOf : HeightControlOf := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f hmon hdeg hsep h0 h1 η hη hη0 hη1
  subst hdeg
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f hmon hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have hdL : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have hηnn : 0 ≤ η := (shapeHeight_nonneg f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hMnn : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hval : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have hroot : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := eval_prod_self e j
    rw [hj, hval] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have hsh : shapeHeight (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη hkpos.le
  have hpt : ∀ t : F, pointHeight (∏ j, (X - C (e j))) (algebraMap F L t) = k * pointHeight f t := by
    intro t; rw [← hfe, (hM F L).2]
  have hpt0 : pointHeight (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), hpt]; exact mul_le_mul_of_nonneg_left hη0 hkpos.le
  have hpt1 : pointHeight (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), hpt]; exact mul_le_mul_of_nonneg_left hη1 hkpos.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using hroot 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using hroot 1 h1 j
  obtain ⟨hroots, hpoints⟩ := hA' L e he he0 he1 (k * η) hsh hpt0 hpt1
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, logHeight₁_algebraMap hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have hmain : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [hdL] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left hmain hkpos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h1' : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hMnn) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg hMnn hlog2]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := hpoints (algebraMap F L t) (hroot t ht)
    rw [logHeight₁_algebraMap hB, hpt, hdL] at h
    have hmain : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + pointHeight f t)) := by linarith
    have hc := le_of_mul_le_mul_left hmain hkpos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + pointHeight f t := by
      linarith [shapeHeight_nonneg (localPoly f t), show pointHeight f t = shapeHeight (localPoly f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg hMnn hB0, mul_nonneg hMnn hlog2]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end AbcNumberFields.CurveCount.Frame.Heights
