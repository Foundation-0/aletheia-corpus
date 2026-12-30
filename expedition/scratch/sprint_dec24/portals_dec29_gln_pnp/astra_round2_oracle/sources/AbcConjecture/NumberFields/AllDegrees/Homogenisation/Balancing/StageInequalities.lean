import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.HypothesesStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open NumberField

private theorem lp_mul_le (a b : ℤ) : AbcNumberFields.lp (a * b) ≤ AbcNumberFields.lp a + AbcNumberFields.lp b := by
  unfold AbcNumberFields.lp
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem logNorm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm (x * y) ≤ logNorm x + logNorm y := by
  unfold logNorm
  rw [map_mul, ← add_div]
  gcongr
  exact lp_mul_le _ _

private theorem logNorm_prod_le {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : logNorm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm, AbcNumberFields.lp]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logNorm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem balancedDegreeBound_cast (k : ℕ) : (balancedDegreeBound k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [balancedDegreeBound]

theorem balanceStages : BalanceStages := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJ hL hstage hM hMJ hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hγg⟩ := hstage j hj
    obtain ⟨-, hbal, hlog, -⟩ := hm ⟨j, hj⟩
    have hpt : balancedLetterPoint z U V (balancedPlace u s j) = U ⟨j, hj⟩ := by simp [balancedPlace, hj, balancedLetterPoint]
    rw [hpt]
    refine ⟨?_, hbal, div_nonneg hγ zero_le_two, ?_⟩
    · unfold balancedDegreeBound
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm (U ⟨j, hj⟩) / J) := by
        refine hγg.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [balancedDegreeBound_cast, h3]
      linarith
  · have hsum : ∑ j, logNorm (m j) ≤ J := by
      calc ∑ j, logNorm (m j) ≤ ∑ _j : Fin s, Real.log (9 * placeRadius F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * placeRadius F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0 : 0 ≤ Real.log (9 * placeRadius F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm (M * ∏ j, m j) ≤ logNorm M + ∑ j, logNorm (m j) :=
          (logNorm_mul_le _ _).trans (add_le_add le_rfl (logNorm_prod_le _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (balancedDegreeBound k : ℝ) * (2 * J) := by
        rw [balancedDegreeBound_cast]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1) hJ.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hk1)) hJ.le]

end AbcNumberFields.DegreeFree.Homog.Balance
