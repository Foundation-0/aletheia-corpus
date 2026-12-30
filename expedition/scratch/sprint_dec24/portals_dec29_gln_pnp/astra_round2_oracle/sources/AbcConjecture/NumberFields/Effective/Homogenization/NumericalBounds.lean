import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem tau_mem_of_calcHyp {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJ : 0 < J)
    (h : BlockC.CalcHyp s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ lp (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem gamma_mem_of_calcHyp {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJ : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : BlockC.CalcHyp s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, hγ0, hγ⟩ := h.2.2 j hj
  refine ⟨hγ0, ?_⟩
  have hterm : ∀ f, (g j f : ℝ) * (lp (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ lp (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : lp (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ hJ]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 hJ.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (lp (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => hterm f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have hk1 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem natCast_homogenisationWeight (n k : ℕ) : (homogenizationDegree n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold homogenizationDegree
  push_cast
  ring

theorem ceil_homogenisationWeight_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(homogenizationDegree n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [natCast_homogenisationWeight]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem stageDegree_le_three_mul_pow {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : StageDegree n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_homogenisationWeight_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold StageDegree
  linarith

theorem homogenisingTowerWeight_mul_stageDegree_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hγ0 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : homogenisingTowerWeight n k * (StageDegree n k γ i : ℝ) ≤ gam' k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0 : (0 : ℝ) < (homogenizationDegree n k : ℝ) := by rw [natCast_homogenisationWeight]; positivity
  have hr0 : (0 : ℝ) ≤ (homogenizationDegree n k : ℝ) * γ i := mul_nonneg hR0.le hγ0
  have hD1 : (StageDegree n k γ i : ℝ) ≤ (homogenizationDegree n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold StageDegree
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2 : (StageDegree n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast stageDegree_le_three_mul_pow hk hn hγ
  have hA : 1 / (homogenizationDegree n k : ℝ) * (StageDegree n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (homogenizationDegree n k : ℝ) * (StageDegree n k γ i : ℝ)
        ≤ 1 / (homogenizationDegree n k : ℝ) * ((homogenizationDegree n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [natCast_homogenisationWeight]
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

theorem claimNum : ClaimNum := by
  intro ι κ φ _ _ _ n s k hφ hn hnk Qc J z ρ u g τ γ hJ h
  have hk : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := tau_mem_of_calcHyp hJ h l
    have hr0 : (0 : ℝ) ≤ (homogenizationDegree n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold kap
    apply Nat.ceil_le.2
    rw [natCast_homogenisationWeight]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨hγ0, hγ⟩ := gamma_mem_of_calcHyp hJ hφ h hi
    refine ⟨hγ0, hγ, ?_, ?_, homogenisingTowerWeight_mul_stageDegree_le hk hnk hγ0 hγ⟩
    · unfold StageDegree
      push_cast
      linarith [Nat.le_ceil ((homogenizationDegree n k : ℝ) * γ i)]
    · have hc := ceil_homogenisationWeight_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0 (by norm_num)
      have e : LargeWeight n k = 12 * ((n + 1) * k ^ 5) := by unfold LargeWeight homogenizationDegree; ring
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
    have e : LargeWeight n k = 12 * ((n + 1) * k ^ 5) := by unfold LargeWeight homogenizationDegree; ring
    rw [e]
    unfold kH
    linarith

end AbcNumberFields.E.Homog
