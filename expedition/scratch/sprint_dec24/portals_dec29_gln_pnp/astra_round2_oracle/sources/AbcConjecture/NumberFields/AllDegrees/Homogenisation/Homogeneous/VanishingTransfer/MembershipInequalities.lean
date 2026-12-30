import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcNumberFields.E.Homog (homogenizationDegree kap kH homogenisingTowerWeight gam' StageDegree LargeWeight homogenisationEta scH)

private theorem natCast_weightDenominator (n k : ℕ) : (homogenizationDegree n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold homogenizationDegree
  push_cast
  ring

private theorem ceil_weightDenominator_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(homogenizationDegree n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [natCast_weightDenominator]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem relationDegree_le_three_mul_pow {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : StageDegree n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_weightDenominator_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold StageDegree
  linarith

private theorem homogenisingWeight_mul_relationDegree_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hγ0 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : homogenisingTowerWeight n k * (StageDegree n k γ i : ℝ) ≤ gam' k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0 : (0 : ℝ) < (homogenizationDegree n k : ℝ) := by rw [natCast_weightDenominator]; positivity
  have hr0 : (0 : ℝ) ≤ (homogenizationDegree n k : ℝ) * γ i := mul_nonneg hR0.le hγ0
  have hD1 : (StageDegree n k γ i : ℝ) ≤ (homogenizationDegree n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold StageDegree
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2 : (StageDegree n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast relationDegree_le_three_mul_pow hk hn hγ
  have hA : 1 / (homogenizationDegree n k : ℝ) * (StageDegree n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (homogenizationDegree n k : ℝ) * (StageDegree n k γ i : ℝ)
        ≤ 1 / (homogenizationDegree n k : ℝ) * ((homogenizationDegree n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [natCast_weightDenominator]
          field_simp
  have hB : homogenisationEta k * (StageDegree n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ homogenisationEta k := by unfold homogenisationEta; positivity
    calc homogenisationEta k * (StageDegree n k γ i : ℝ) ≤ homogenisationEta k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hD2 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold homogenisationEta
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) * (StageDegree n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (scH k : ℝ) := by unfold scH; push_cast; positivity
  unfold homogenisingTowerWeight gam'
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (scH k : ℝ) - (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) / (scH k : ℝ) * (StageDegree n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) * (StageDegree n k γ i : ℝ)) / (scH k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem claimNumW : ClaimNumW := by
  intro ι n s k τ γ g hn hnk hτ hγg
  have hk : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have e : LargeWeight n k = 12 * ((n + 1) * k ^ 5) := by unfold LargeWeight homogenizationDegree; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (homogenizationDegree n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold kap
    apply Nat.ceil_le.2
    rw [natCast_weightDenominator]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hγ0, hγ⟩ := hγg i hi
    refine ⟨?_, ?_, homogenisingWeight_mul_relationDegree_le hk hnk hγ0 hγ⟩
    · unfold StageDegree
      push_cast
      linarith [Nat.le_ceil ((homogenizationDegree n k : ℝ) * γ i)]
    · have hc := ceil_weightDenominator_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0 (by norm_num)
      rw [e]
      unfold StageDegree
      linarith
  · have b1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have b2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0 (by norm_num)
    have b3 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk0 (by norm_num)
    rw [e]
    unfold kH
    linarith

end AbcNumberFields.DegreeFree.Homog
