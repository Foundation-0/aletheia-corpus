import Ising.Shared.Analyticity.Polymers.ExpDefs
import Ising.Shared.Analyticity.Polymers.EncTail
import Ising.Shared.Analyticity.BlockDynamics.DynLaw

/-!
# Stage G of the Ott route: the activity bound (G2)

* `ottExp_abs_energy_le`: `|H_v| ≤ 3 (2 L + 1)³`.
* `ottExp_norm_factor_le`: `‖f_v‖ ≤ e^{-a_L}` for `‖z‖ ≤ ε_z = ottConst_epsz l L K`.
* `ottExp_norm_activity_le` (**G2**): `‖w_z(γ)‖ ≤ (2 e^{-c_L})^{|γ|}` for `‖z‖ ≤ ε_z` and every
  `γ ⊆ LL`, the whole coarse lattice (the giant polymer) included (Ott, arXiv:2003.05879,
  Lemma 5.2, (20)), from the volume tails F4.
-/

namespace Ising3D

/-- At most `3 (2 L + 1)³` bonds of `Λ_N` are assigned to a block: a bond `(x, d)` with block
index `j` is determined by `d` and the residues of the coordinates of `x` modulo `2 L + 1`. -/
theorem ottExp_card_bonds_index_le (L N : ℕ) (j : Site) :
    ((bonds (ottBox_region L N)).filter (fun b ↦ ottBox_index L b.1 = j)).card ≤
      3 * (2 * L + 1) ^ 3 := by
  have hs0 : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  calc _ ≤ (box ![2 * L + 1, 2 * L + 1, 2 * L + 1] ×ˢ (Finset.univ : Finset (Fin 3))).card := by
        refine Finset.card_le_card_of_injOn
          (fun b ↦ (fun i ↦ b.1 i % (2 * (L : ℤ) + 1), b.2)) ?_ ?_
        · intro b _
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true,
            box, Fintype.mem_piFinset, Finset.mem_Ico]
          intro i
          refine ⟨Int.emod_nonneg _ hs0.ne', ?_⟩
          have h := Int.emod_lt_of_pos (b.1 i) hs0
          fin_cases i <;> simpa using h
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
          obtain ⟨h1, h2⟩ := Prod.mk.inj hab
          refine Prod.ext (funext fun i ↦ ?_) h2
          have ha' := congrFun ha.2 i
          have hb' := congrFun hb.2 i
          have h1' := congrFun h1 i
          simp only [ottBox_index] at ha' hb' h1'
          rw [← Int.mul_ediv_add_emod (a.1 i) (2 * (L : ℤ) + 1),
            ← Int.mul_ediv_add_emod (b.1 i) (2 * (L : ℤ) + 1), ha', hb', h1']
    _ = 3 * (2 * L + 1) ^ 3 := by
        rw [Finset.card_product, card_box, Finset.card_univ, Fintype.card_fin]
        show (2 * L + 1) * (2 * L + 1) * (2 * L + 1) * 3 = _
        ring

/-- The block energy is bounded by the number of bonds assigned to a block: `|H_v| ≤ 3 (2L+1)³`. -/
theorem ottExp_abs_energy_le (L N : ℕ) (j : Site) (σ : Finset Site) :
    |ottExp_energy L N j σ| ≤ 3 * (2 * (L : ℝ) + 1) ^ 3 := by
  unfold ottExp_energy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_spin, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact_mod_cast ottExp_card_bonds_index_le L N j

/-- For `‖z‖ ≤ ε_z` the local factors are small: `‖f_v(σ)‖ ≤ e^{-a_L}`. -/
theorem ottExp_norm_factor_le {l L K : ℕ} (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ ottConst_epsz l L K)
    (j : Site) (σ : Finset Site) :
    ‖ottExp_factor L N z j σ‖ ≤ Real.exp (-ottConst_aL l L K) := by
  have hB : (0 : ℝ) < 3 * (2 * (L : ℝ) + 1) ^ 3 := by positivity
  have hw : ‖z * (ottExp_energy L N j σ : ℂ)‖ ≤
      Real.log (1 + Real.exp (-ottConst_aL l L K)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ * |ottExp_energy L N j σ| ≤ ottConst_epsz l L K * (3 * (2 * (L : ℝ) + 1) ^ 3) :=
          mul_le_mul hz (ottExp_abs_energy_le L N j σ) (abs_nonneg _) ((norm_nonneg _).trans hz)
      _ = Real.log (1 + Real.exp (-ottConst_aL l L K)) := by
          unfold ottConst_epsz
          field_simp
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (z * (ottExp_energy L N j σ : ℂ)) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  unfold ottExp_factor
  refine h.trans ?_
  calc Real.exp ‖z * (ottExp_energy L N j σ : ℂ)‖ - 1
      ≤ Real.exp (Real.log (1 + Real.exp (-ottConst_aL l L K))) - 1 := by
        gcongr
    _ = Real.exp (-ottConst_aL l L K) := by
        rw [Real.exp_log (by positivity)]
        ring

/-- **G2 (activity bound).** Under the assumptions of F4, for `‖z‖ ≤ ε_z` and every `γ ⊆ LL`:
`‖w_z(γ)‖ ≤ (2 e^{-c_L})^{|γ|}`. -/
theorem ottExp_norm_activity_le {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L)
    (hc : Real.log 2 ≤ ottConst_c l L K) (hM : N ^ 3 + 3 ≤ M) {z : ℂ}
    (hz : ‖z‖ ≤ ottConst_epsz l L K) {γ : Finset Site} (hγ : γ ⊆ ottBox_coarse N) :
    ‖ottExp_activity β l S L K N M z γ‖ ≤ (2 * Real.exp (-ottConst_cL l L K)) ^ γ.card := by
  have hβ : 0 ≤ β := hB.1.le
  have hq := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hterm : ∀ A ∈ γ.powerset,
      ‖ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
        (∏ v ∈ A, ottExp_factor L N z v (ottEnc_final l S L K N M ω)) *
          if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ ≤
        Real.exp (-ottConst_cL l L K * γ.card) := by
    intro A hA
    have hAγ := Finset.mem_powerset.1 hA
    refine (ottProb_norm_expect_le hβ hq hq1 _).trans ?_
    have hpt : ∀ ω : ottEnc_sample l S L K N M,
        ‖(∏ v ∈ A, ottExp_factor L N z v (ottEnc_final l S L K N M ω)) *
          if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ ≤
        Real.exp (-ottConst_aL l L K) ^ A.card *
          if γ.card ≤ (ottEnc_clusterAt l S L K N M ω A).card then 1 else 0 := by
      intro ω
      rw [norm_mul, norm_prod]
      have h1 : ∏ v ∈ A, ‖ottExp_factor L N z v (ottEnc_final l S L K N M ω)‖ ≤
          Real.exp (-ottConst_aL l L K) ^ A.card := by
        refine (Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦
          ottExp_norm_factor_le N hz v _).trans_eq ?_
        rw [Finset.prod_const]
      by_cases hC : ottEnc_clusterAt l S L K N M ω A = γ
      · have hle : γ.card ≤ (ottEnc_clusterAt l S L K N M ω A).card := by rw [hC]
        rw [ite_eq_left hC, ite_eq_left hle, norm_one, mul_one, mul_one]
        exact h1
      · rw [ite_eq_right hC, norm_zero, mul_zero]
        positivity
    refine (ottProb_mean_mono hβ hq hq1 hpt).trans ?_
    rw [ottProb_mean_const_mul_indicator]
    have hF4 := ottEnc_prob_card_cluster_ge_le hB hS hL hc hM (hAγ.trans hγ) γ.card
    calc Real.exp (-ottConst_aL l L K) ^ A.card *
          ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K)
            (fun ω ↦ γ.card ≤ (ottEnc_clusterAt l S L K N M ω A).card)
        ≤ Real.exp (-ottConst_aL l L K) ^ A.card *
            Real.exp (-ottConst_cL l L K * γ.card + ottConst_aL l L K * A.card) :=
          mul_le_mul_of_nonneg_left hF4 (by positivity)
      _ = Real.exp (-ottConst_cL l L K * γ.card) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          ring
  calc ‖ottExp_activity β l S L K N M z γ‖
      ≤ ∑ A ∈ γ.powerset,
          ‖ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
            (∏ v ∈ A, ottExp_factor L N z v (ottEnc_final l S L K N M ω)) *
              if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _A ∈ γ.powerset, Real.exp (-ottConst_cL l L K * γ.card) := Finset.sum_le_sum hterm
    _ = (2 * Real.exp (-ottConst_cL l L K)) ^ γ.card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow,
          ← Real.exp_natCast_mul]
        push_cast
        ring_nf

end Ising3D
