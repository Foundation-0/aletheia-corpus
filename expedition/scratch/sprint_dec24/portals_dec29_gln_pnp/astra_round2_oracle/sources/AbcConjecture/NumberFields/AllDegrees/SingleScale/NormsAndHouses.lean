import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open scoped NumberField BigOperators
open NumberField AbcNumberFields.UniformInequality

namespace HouseFacts

variable {F : Type} [Field F] [NumberField F]

theorem log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem max_one_pos (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_max_one_le_iff (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (max_one_pos t)

theorem logHouse_nonneg₄ (x : 𝓞 F) : 0 ≤ lh x := log_max_one_nonneg _

theorem max_one_mul_le {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (max_one_pos a).le)

theorem logHouse_mul_le₄ (x y : 𝓞 F) : lh (x * y) ≤ lh x + lh y := by
  unfold lh
  rw [← Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
  refine Real.log_le_log (max_one_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (max_one_mul_le (house_nonneg _))

theorem logHouse_add_le₂ (x y : 𝓞 F) : lh (x + y) ≤ lh x + lh y + 1 := by
  unfold lh
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (max_one_pos _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (max_one_pos _) (max_one_pos _)).ne',
          Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
    _ ≤ _ := by linarith

theorem logHouse_neg₂ (x : 𝓞 F) : lh (-x) = lh x := by
  unfold lh
  push_cast
  simp only [house, map_neg, norm_neg]

theorem abs_norm_le_house_pow (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem logNorm_nonneg (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (log_max_one_nonneg _) (Nat.cast_nonneg _)

theorem logNorm_le_logHouse₂ (x : 𝓞 F) : logNorm x ≤ lh x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold logNorm AbcNumberFields.lp lh
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (max_one_pos _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (abs_norm_le_house_pow (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem logNorm_le_of_dvd {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : logNorm x ≤ logNorm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold logNorm AbcNumberFields.lp
  refine div_le_div_of_nonneg_right (Real.log_le_log (max_one_pos _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem logHouse_intCast_le (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    lh (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold lh
  rw [log_max_one_le_iff, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem fieldLoss_nonneg : 0 ≤ fieldLoss F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold fieldLoss logRootDisc
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem logHouse_sum_le₂ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, lh (f i) ≤ X) : lh (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_max_one_le_iff _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold lh
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (max_one_pos _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem logHouse_prod_le {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, lh (f i) ≤ X) : lh (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, lh (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := logHouse_intCast_le (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [logHouse_mul_le₄ (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end HouseFacts

open HouseFacts in
theorem houseFactsOf : HouseFactsOf := by
  intro F _ _ x y
  exact ⟨logNorm_nonneg x, logNorm_le_logHouse₂ x, logHouse_mul_le₄ x y, logHouse_add_le₂ x y, logHouse_neg₂ x,
    fun hy hxy => logNorm_le_of_dvd hy hxy, fun N X hX hN => logHouse_intCast_le N hX hN,
    fieldLoss_nonneg, fun f X hX hf => ⟨logHouse_sum_le₂ f hX hf, logHouse_prod_le f hf⟩⟩

end AbcNumberFields.DegreeFree.Layer
