import AbcConjecture.NumberFields.Effective.Homogenization.StatementDatum

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

namespace HomogenisedDatumHypotheses

theorem lp_mul_le (a b : ℤ) : lp (a * b) ≤ lp a + lp b := by
  unfold lp
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem lp_prod_le {α : Type} (t : Finset α) (x : α → ℤ) : lp (∏ i ∈ t, x i) ≤ ∑ i ∈ t, lp (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lp]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (lp_mul_le _ _).trans (by linarith)

theorem maxWeight_le_totalDegree_mul {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    MaxSupportWeight w U ≤ U.totalDegree * B := by
  unfold MaxSupportWeight
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem cast_homogenisationWeight_eq (n k : ℕ) : (homogenizationDegree n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [homogenizationDegree]

theorem kap_le {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap
  rw [Nat.ceil_le, cast_homogenisationWeight_eq]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem homogenisationEta_bounds (k : ℕ) (hk : 1 ≤ k) : 0 < homogenisationEta k ∧ homogenisationEta k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold homogenisationEta
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inv_homogenisationWeight_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (homogenizationDegree n k : ℝ) ∧ 1 / (homogenizationDegree n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [cast_homogenisationWeight_eq]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8⟩

theorem homogenisingTowerWeight_nonneg (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ homogenisingTowerWeight n k := by
  have := homogenisationEta_bounds k hk
  have := inv_homogenisationWeight_bounds n k hk
  unfold homogenisingTowerWeight
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem mul_homogenisingTowerWeight_le (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have hKne : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have hN0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold homogenisingTowerWeight homogenisationEta scH
    rw [cast_homogenisationWeight_eq]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end HomogenisedDatumHypotheses

open HomogenisedDatumHypotheses in
theorem hPre : HomogenisedDatumHypotheses := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs Qc J z ρ u g τ γ M hJ hC hM hMl
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hsc : (scH k : ℝ) = 4 * k := by simp [scH]
  have hkH : (kH k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [kH]
  have hT0 := homogenisingTowerWeight_nonneg n k hk
  have hT := mul_homogenisingTowerWeight_le n k hk hnk
  obtain ⟨he0, he1⟩ := homogenisationEta_bounds k hk
  obtain ⟨hr0, hr1⟩ := inv_homogenisationWeight_bounds n k hk
  have h40 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ tau' (s := s) n k τ u l ∧ tau' (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (kap n k τ l : ℝ) * homogenisingTowerWeight n k ∧ (kap n k τ l : ℝ) * homogenisingTowerWeight n k ≤ 1 / 4
      have hkap : (kap n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast kap_le n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0, ?_⟩
      calc (kap n k τ l : ℝ) * homogenisingTowerWeight n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k :=
            mul_le_mul_of_nonneg_right hkap hT0
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ homogenisingTowerWeight n k ∧ homogenisingTowerWeight n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 hT0
      exact ⟨hT0, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (scH k : ℝ)) ∧ 1 / (4 * (scH k : ℝ)) ≤ 1 / 4
        rw [hsc]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (MaxSupportWeight (kap n k τ) (u j f) : ℝ) * homogenisingTowerWeight n k ∧ (MaxSupportWeight (kap n k τ) (u j f) : ℝ) * homogenisingTowerWeight n k ≤ 1 / 4
        have hEU : (MaxSupportWeight (kap n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := maxWeight_le_totalDegree_mul (kap n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => kap_le n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0, ?_⟩
        calc (MaxSupportWeight (kap n k τ) (u j f) : ℝ) * homogenisingTowerWeight n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * homogenisingTowerWeight n k :=
              mul_le_mul_of_nonneg_right hEU hT0
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * homogenisingTowerWeight n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + homogenisationEta k) / (scH k : ℝ) ∧ (1 / 4 + homogenisationEta k) / (scH k : ℝ) ≤ 1 / 4
        rw [hsc]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) / (scH k : ℝ) ∧
          (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) / (scH k : ℝ) ≤ 1 / 4
        rw [hsc]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hpl : ∀ j < s, (∀ f, g j f ≤ kH k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      lp (eval z (u j f)) ≤ (scH k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ gam' k γ j ∧
      gam' k γ j + 1 / (kH k : ℝ) ≤ ∑ f, g j f * (lp (eval z (u j f)) / (scH k * J)) := by
    intro j hj
    obtain ⟨hf, hpw, hγ0, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hpw, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold kH
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [hsc]
      have := mul_le_mul_of_nonneg_right hK hJ.le
      linarith [(hf f).2.2.2]
    · unfold gam'
      rw [hsc]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (lp (eval z (u j f)) / (scH k * J)) =
          (∑ f, (g j f : ℝ) * (lp (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [hsc]
        ring
      rw [hsum]
      unfold gam'
      rw [hsc, hkH]
      have hsmall : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, hpl, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have hprod : lp (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, lp (eval z (u j f)) :=
      (lp_prod_le _ _).trans (Finset.sum_le_sum fun j _ => lp_prod_le _ _)
    have hsumle : ∑ j : Fin s, ∑ f, lp (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have hcount : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have hφK : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have hK9 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have hK29 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have hsφ : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK hφK (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right hK9 hJ.le
    have hB := mul_le_mul_of_nonneg_right hsφ (by linarith : (0 : ℝ) ≤ J / 4)
    have hC0 : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) hJ.le
    have hMP := lp_mul_le M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [hkH, hsc]
    nlinarith

end AbcNumberFields.E.Homog
