import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.CountInduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.Z

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

theorem zero_estimate_count : Z5 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli hΓJ hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have hm4 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have hIi : ∀ γ ∈ Γ, ∀ b ∈ L, Phi Λ u (p1 + γ) b ∈ WeightedOrderIdeal₂ (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (Phi Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have hcur : ∀ γ ∈ Γ, ∀ i ∈ J,
      Phi Λ u (p1 + γ) (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 :=
    fun γ hγ i hi => Phi_curve Λ u _ i (not_mem_of_two _ _ (h2 γ hγ i hi))
  have hbase := base_onto Λ hinj J u hu hli Γ p1 hΓJ hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have hGood : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      good Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have gprod : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : Pol), b ∈ L →
          good Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * Phi Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := mul_mem_monomialFiltration J _ _ q b hq (mem_monomialFiltration_of_totalDegree_le J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := Wid_mul (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (hIi γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have gsingle : ∀ γ0 ∈ Γ, ∀ y ∈ Ideal.span (ExpAt Λ u (p1 + γ0) '' L),
          good Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single γ0 y) := by
        intro γ0 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, Phi Λ u (p1 + γ0) b = ↑(g i) := fun i => (g i).2
        choose bb hbbL hbb using hg
        have hsplit : Pi.single γ0 y =
            ∑ i, fun γ => (Pi.single γ0 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              Phi Λ u (p1 + γ) (bb i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = γ0
          · subst hγ
            simp [hbb, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact good_sum Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => gprod _ (bb i) (hbbL i)
      intro t
      obtain ⟨q0, hq0, hq0m⟩ := hbase t
      have hdec : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (ExpAt Λ u (p1 + γ) '' L) ∧
          z ∈ mS m ^ ((s + 1) * T') ∧ t γ - Phi Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (hq0m γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z hYZ using hdec
      have g1 : good Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => Phi Λ u (p1 + γ) q0) :=
        ⟨q0, monotone_Om J (by omega) hq0, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : good Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ γ0 ∈ Γ, Pi.single γ0 (Y γ0)) :=
        good_sum Λ u p1 Γ J _ (wt σ T') _ Γ _ fun γ0 hγ0 => gsingle γ0 hγ0 (Y γ0) (hYZ γ0 hγ0).1
      have g3 : good Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact pow_le_Wid (wt σ T') hw1 _ (hYZ γ hγ).2.1⟩
      refine good_congr Λ u p1 Γ J _ (wt σ T') _ t _ (good_add Λ u p1 Γ J _ (wt σ T') _ _ _
        (good_add Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) g3) fun γ hγ => ?_
      have hsum : (∑ γ0 ∈ Γ, Pi.single γ0 (Y γ0)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (hYZ γ hγ).2.2
      linear_combination this
  have hfinal : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have hcount : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (bxa σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine count_le Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => Phi Λ u (p1 + ↑x))
        ?_ ?_ (boxMu (bxa σ T' k)) (boxMu_inj _) (wt σ T') ?_ ?_
      · intro x c q
        exact Phi_smul Λ u _ c q
      · intro x i hi
        exact hcur x.1 x.2 i hi
      · exact box_weight σ T' k hm4 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := hGood (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, box_card σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at hcount
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := hcount
  exact lim_bound _ (144 * D) (K0 + 1) m (by omega) hfinal
