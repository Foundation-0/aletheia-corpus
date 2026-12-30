import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open MvPolynomial
open AbcNumberFields.E.Homog (qT homogenizationDegree homogenisationEta kap scH homogenisingTowerWeight tau' MaxSupportWeight)

namespace HomogenisedWeightLaws

theorem weightDenominator_cast (n k : ℕ) : (homogenizationDegree n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [homogenizationDegree]

theorem kap_le {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap
  rw [Nat.ceil_le, weightDenominator_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem eta_pos_and_le_one_div_forty (k : ℕ) (hk : 1 ≤ k) : 0 < homogenisationEta k ∧ homogenisationEta k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold homogenisationEta
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inv_weightDenominator_pos_and_le (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (homogenizationDegree n k : ℝ) ∧ 1 / (homogenizationDegree n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [weightDenominator_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8⟩

theorem four_le_homogenisedScale (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ scH k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [scH, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem div_homogenisedScale_mem (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / scH k ∧ a / scH k ≤ 1 / 4 := by
  have h4 := four_le_homogenisedScale k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem homogenisingWeight_mem (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ homogenisingTowerWeight n k ∧ homogenisingTowerWeight n k ≤ 1 / 4 := by
  have := eta_pos_and_le_one_div_forty k hk
  have := inv_weightDenominator_pos_and_le n k hk
  exact div_homogenisedScale_mem k hk (by linarith) (by linarith)

theorem mul_homogenisingWeight_le (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold homogenisingTowerWeight homogenisationEta scH
    rw [weightDenominator_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := div_homogenisedScale_mem k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [scH] using this.2

theorem kappa_mul_homogenisingWeight_mem {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (kap n k τ l : ℝ) * homogenisingTowerWeight n k ∧ (kap n k τ l : ℝ) * homogenisingTowerWeight n k ≤ 1 / 4 := by
  have ht := homogenisingWeight_mem n k hk
  have hκ : (kap n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast kap_le n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (kap n k τ l : ℝ) * homogenisingTowerWeight n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := mul_homogenisingWeight_le n k hk hnk

theorem maxWeight_X {ι : Type} (w : ι → ℕ) (i : ι) : MaxSupportWeight w (X i : MvPolynomial ι ℤ) = w i := by
  simp [MaxSupportWeight, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end HomogenisedWeightLaws

open HomogenisedWeightLaws in
theorem weightLaws : WeightLaws := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := homogenisingWeight_mem n k hk
  have he := eta_pos_and_le_one_div_forty k hk
  have hr := inv_weightDenominator_pos_and_le n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, kap_le n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact kappa_mul_homogenisingWeight_mem n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [homogenisedWeights, tau', placePoly, maxWeight_X] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [four_le_homogenisedScale k hk])
      · simpa [one_div] using kappa_mul_homogenisingWeight_mem n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using div_homogenisedScale_mem k hk (a := 1 / 4 + homogenisationEta k) (by linarith) (by linarith)
      · simpa [one_div] using div_homogenisedScale_mem k hk (a := 1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) (by linarith) (by linarith)
  · simp [homogenisedWeights, tau', qT, placePoly, maxWeight_X]

end AbcNumberFields.DegreeFree.Homog
