import Ising.Shared.Analyticity.Polymers.ExpPolymer
import Ising.Shared.Analyticity.Polymers.ExpBound
import Ising.Shared.Analyticity.Pressure.Main

/-!
# Stage G of the Ott route for general local factors

`OttExpPolymer.lean`, `OttExpBound.lean` and `OttMain.lean` expand `Z_Λ(β + z) / Z_Λ(β)` with the
local factors `f_v = exp (z H_v) - 1`. Nothing in those proofs uses the form of `f_v` beyond

* **locality**: `f_v(σ)` only depends on the configuration on the enlarged block `{v}⁺`;
* **smallness**: `‖f_v‖ ≤ e^{-a_L}`.

This file repeats stage G for an arbitrary family `φ : Site → Finset Site → ℂ` of local factors
(`φ v σ` is the factor of the coarse block `v` in the configuration `σ`):

* `ottField_activity β l S L K N M φ γ`: the polymer activity
  `Σ_{A ⊆ γ} E[∏_{v ∈ A} φ_v(s_T) · 1{C_A = γ}]`;
* `ottField_expect_eq_Xi` (**G1**): for local factors,
  `E[∏_{v ∈ LL} (1 + φ_v(s_T))] = Ξ(LL)`, the polymer partition function of the ∗-connected
  subsets of the coarse lattice with these activities;
* `ottField_norm_activity_le` (**G2**): for small factors, `‖w(γ)‖ ≤ (2 e^{-c_L})^{|γ|}`;
* `ottField_expect_ne_zero`: hence `E[∏_{v ∈ LL} (1 + φ_v(s_T))] ≠ 0` for admissible constants.

The stages A–F (dynamics, good boxes, encoding, factorisation, tails) and the polymer tools are
used unchanged.
-/

namespace Ising3D

/-- The polymer activity of a family `φ` of local factors:
`w(γ) = Σ_{A ⊆ γ} E[∏_{v ∈ A} φ_v(s_T) · 1{C_A = γ}]`. -/
noncomputable def ottField_activity (β : ℝ) (l S L K N M : ℕ) (φ : Site → Finset Site → ℂ)
    (γ : Finset Site) : ℂ :=
  ∑ A ∈ γ.powerset, ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
    (∏ v ∈ A, φ v (ottEnc_final l S L K N M ω)) *
      if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0

/-- The product `∏_{v ∈ A} φ_v` of local factors only depends on the configuration on `A⁺`. -/
theorem ottField_prod_congr {L N : ℕ} {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ σ' : Finset Site),
      (∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) → φ v σ = φ v σ')
    {A : Finset Site} {σ σ' : Finset Site}
    (h : ∀ x ∈ ottEnc_plusRegion L N A, (x ∈ σ ↔ x ∈ σ')) :
    ∏ v ∈ A, φ v σ = ∏ v ∈ A, φ v σ' :=
  Finset.prod_congr rfl fun v hv ↦ hφ v σ σ' fun x hx ↦
    h x (ottExp_plusRegion_mono L N (Finset.singleton_subset_iff.2 hv) hx)

/-- **G1, pointwise.** For every sample `ω`, `∏_{v ∈ LL} (1 + φ_v(s_T))` is the polymer partition
function of the coarse lattice with the pointwise activities on the ∗-connected sets. -/
theorem ottField_prod_one_add_eq_Xi (l S L K N M : ℕ) (φ : Site → Finset Site → ℂ)
    (ω : ottEnc_sample l S L K N M) :
    ∏ v ∈ ottBox_coarse N, (1 + φ v (ottEnc_final l S L K N M ω)) =
      ottPolymer_Xi ottBox_starGraph (ottPolymer_trunc ottBox_starGraph
        (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ φ v (ottEnc_final l S L K N M ω)))) (ottBox_coarse N) := by
  have h := ottExp_sum_prod_eq_Xi ottBox_starGraph (R := ottBox_coarse N)
    (C := ottEnc_clusterAt l S L K N M ω) (fun A ↦ ottEnc_clusterOf_biUnion N M _ A)
    (fun y hy ↦ ottEnc_mem_clusterOf_self _ hy)
    (fun y hy ↦ ottEnc_clusterOf_connected (ottEnc_notGood_subset l S L K N M _) hy)
    (fun v ↦ φ v (ottEnc_final l S L K N M ω)) (ottBox_coarse N) subset_rfl
  rw [Finset.prod_one_add, ← h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact (Finset.filter_true_of_mem fun A _ ↦ ottEnc_clusterOf_subset N M _ A).symm

/-- **F3 for a family of polymers and local factors.** For `K ≥ 1`, `L ≥ 3 l + 1` and a family
`F` of pairwise disjoint sets of blocks, all different from the whole coarse lattice, the
expectation of the product of the pointwise activities is the product of the activities. -/
theorem ottField_expect_prod_ptAct {β : ℝ} {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ σ' : Finset Site),
      (∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) → φ v σ = φ v σ')
    (F : Finset (Finset Site))
    (hF : ∀ γ ∈ F, γ ⊆ ottBox_coarse N ∧ γ ≠ ottBox_coarse N)
    (hdisj : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → Disjoint γ γ') :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ γ ∈ F, ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ φ v (ottEnc_final l S L K N M ω)) γ) =
      ∏ γ ∈ F, ottField_activity β l S L K N M φ γ := by
  unfold ottExp_ptAct ottField_activity
  simp only [Finset.prod_sum]
  rw [ottExp_expect_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_pi] at hp
  exact ottEnc_expect_prod hK hL F.attach (fun γ ↦ p γ.1 γ.2) (fun γ ↦ γ.1)
    (fun γ _ ↦ (Finset.mem_powerset.1 (hp γ.1 γ.2)).trans (hF γ.1 γ.2).1)
    (fun γ _ ↦ (hF γ.1 γ.2).2)
    (fun γ _ γ' _ hne ↦ hdisj γ.1 γ.2 γ'.1 γ'.2 fun h ↦ hne (Subtype.ext h))
    (fun γ σ ↦ ∏ v ∈ p γ.1 γ.2, φ v σ)
    (fun γ _ σ σ' h ↦ ottField_prod_congr hφ h)

/-- For an admissible polymer family `F` of the coarse lattice, the expectation of the product
of the truncated pointwise activities is the product of the truncated activities. -/
theorem ottField_expect_prod_trunc {β : ℝ} {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ σ' : Finset Site),
      (∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) → φ v σ = φ v σ')
    {F : Finset (Finset Site)}
    (hF : F ∈ ottPolymer_fam ottBox_starGraph (ottBox_coarse N)) :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ φ v (ottEnc_final l S L K N M ω))) γ) =
      ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph (ottField_activity β l S L K N M φ) γ := by
  obtain ⟨h1, h2⟩ := ottPolymer_mem_fam.1 hF
  by_cases hall : ∀ γ ∈ F, (ottBox_starGraph.induce (γ : Set Site)).Connected
  · have e1 : ∀ ω : ottEnc_sample l S L K N M,
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ φ v (ottEnc_final l S L K N M ω))) γ =
        ∏ γ ∈ F, ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ φ v (ottEnc_final l S L K N M ω)) γ := fun ω ↦
      Finset.prod_congr rfl fun γ hγ ↦ ottPolymer_trunc_of_connected (hall γ hγ)
    simp only [e1]
    rw [Finset.prod_congr rfl fun γ hγ ↦ ottPolymer_trunc_of_connected (hall γ hγ)]
    by_cases hLL : ottBox_coarse N ∈ F
    · have hFeq : F = {ottBox_coarse N} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hLL, fun γ hγ ↦ ?_⟩
        by_contra hne
        obtain ⟨hsub, y, hy⟩ := h1 γ hγ
        exact (h2 γ hγ _ hLL hne y hy y (hsub hy)).1 rfl
      rw [hFeq]
      simp only [Finset.prod_singleton]
      unfold ottExp_ptAct ottField_activity
      exact ottExp_expect_sum _ _ _ _ _ _ _ _
    · exact ottField_expect_prod_ptAct hK hL hφ F
        (fun γ hγ ↦ ⟨(h1 γ hγ).1, fun h ↦ hLL (h ▸ hγ)⟩)
        (fun γ hγ γ' hγ' hne ↦ Finset.disjoint_left.2 fun y hy hy' ↦
          (h2 γ hγ γ' hγ' hne y hy y hy').1 rfl)
  · push Not at hall
    obtain ⟨γ, hγ, hnc⟩ := hall
    have e0 : ∀ ω : ottEnc_sample l S L K N M,
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ φ v (ottEnc_final l S L K N M ω))) γ = 0 := fun ω ↦
      Finset.prod_eq_zero hγ (ottPolymer_trunc_of_not_connected hnc)
    simp only [e0]
    rw [Finset.prod_eq_zero hγ (ottPolymer_trunc_of_not_connected hnc)]
    simp [ottProb_expect]

/-- **G1 (polymer form) for local factors.** For `K ≥ 1`, `L ≥ 3 l + 1` and local factors `φ`,
`E[∏_{v ∈ LL} (1 + φ_v(s_T))] = Ξ(LL)`, the polymer partition function of the ∗-connected
subsets of the coarse lattice with the activities `ottField_activity β l S L K N M φ`. -/
theorem ottField_expect_eq_Xi (β : ℝ) {l S L K : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L) (N M : ℕ)
    {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ σ' : Finset Site),
      (∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) → φ v σ = φ v σ') :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ v ∈ ottBox_coarse N, (1 + φ v (ottEnc_final l S L K N M ω))) =
      ottPolymer_Xi ottBox_starGraph
        (ottPolymer_trunc ottBox_starGraph (ottField_activity β l S L K N M φ))
        (ottBox_coarse N) := by
  simp only [ottField_prod_one_add_eq_Xi]
  unfold ottPolymer_Xi
  rw [ottExp_expect_sum]
  exact Finset.sum_congr rfl fun F hF ↦ ottField_expect_prod_trunc hK hL hφ hF

/-- **G2 (activity bound) for small factors.** Under the assumptions of F4, if
`‖φ_v‖ ≤ e^{-a_L}` then `‖w(γ)‖ ≤ (2 e^{-c_L})^{|γ|}` for every `γ ⊆ LL`. -/
theorem ottField_norm_activity_le {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L)
    (hc : Real.log 2 ≤ ottConst_c l L K) (hM : N ^ 3 + 3 ≤ M) {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ : Finset Site), ‖φ v σ‖ ≤ Real.exp (-ottConst_aL l L K))
    {γ : Finset Site} (hγ : γ ⊆ ottBox_coarse N) :
    ‖ottField_activity β l S L K N M φ γ‖ ≤ (2 * Real.exp (-ottConst_cL l L K)) ^ γ.card := by
  have hβ : 0 ≤ β := hB.1.le
  have hq := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hterm : ∀ A ∈ γ.powerset,
      ‖ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
        (∏ v ∈ A, φ v (ottEnc_final l S L K N M ω)) *
          if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ ≤
        Real.exp (-ottConst_cL l L K * γ.card) := by
    intro A hA
    have hAγ := Finset.mem_powerset.1 hA
    refine (ottProb_norm_expect_le hβ hq hq1 _).trans ?_
    have hpt : ∀ ω : ottEnc_sample l S L K N M,
        ‖(∏ v ∈ A, φ v (ottEnc_final l S L K N M ω)) *
          if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ ≤
        Real.exp (-ottConst_aL l L K) ^ A.card *
          if γ.card ≤ (ottEnc_clusterAt l S L K N M ω A).card then 1 else 0 := by
      intro ω
      rw [norm_mul, norm_prod]
      have h1 : ∏ v ∈ A, ‖φ v (ottEnc_final l S L K N M ω)‖ ≤
          Real.exp (-ottConst_aL l L K) ^ A.card := by
        refine (Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ hφ v _).trans_eq ?_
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
  calc ‖ottField_activity β l S L K N M φ γ‖
      ≤ ∑ A ∈ γ.powerset,
          ‖ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
            (∏ v ∈ A, φ v (ottEnc_final l S L K N M ω)) *
              if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _A ∈ γ.powerset, Real.exp (-ottConst_cL l L K * γ.card) := Finset.sum_le_sum hterm
    _ = (2 * Real.exp (-ottConst_cL l L K)) ^ γ.card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow,
          ← Real.exp_natCast_mul]
        push_cast
        ring_nf

/-- **Zero-freeness of the polymer partition function for local small factors.** For admissible
constants, Dobrushin's criterion applies to the polymer model of G1 with the activity bound G2
(`ρ = 2 e^{-c_L}`, at most `26` ∗-neighbours). -/
theorem ottField_Xi_ne_zero {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L)
    (hc : Real.log 2 ≤ ottConst_c l L K)
    (hsmall : 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2)
    (hM : N ^ 3 + 3 ≤ M) {φ : Site → Finset Site → ℂ}
    (hφ : ∀ (v : Site) (σ : Finset Site), ‖φ v σ‖ ≤ Real.exp (-ottConst_aL l L K)) :
    ottPolymer_Xi ottBox_starGraph
      (ottPolymer_trunc ottBox_starGraph (ottField_activity β l S L K N M φ))
      (ottBox_coarse N) ≠ 0 := by
  have hρ0 : (0 : ℝ) ≤ 2 * Real.exp (-ottConst_cL l L K) := by positivity
  have hρ : 2 * Real.exp (-ottConst_cL l L K) * ((26 : ℕ) : ℝ) ^ 2 *
      Real.exp (((26 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have e : ((26 : ℕ) : ℝ) + 1 = 27 := by norm_num
    rw [e]
    exact_mod_cast hsmall
  have hcrit := ottPolymer_crit_trunc_of_small ottBox_starGraph (Λ := ottBox_coarse N)
    (Δ := 26) (by norm_num) (fun v _ ↦ ottBox_starGraph_degree_le _ v) hρ0 hρ
    (ottField_activity β l S L K N M φ)
    (fun γ hγ _ ↦ ottField_norm_activity_le hB hS hL hc hM hφ hγ)
  exact ottPolymer_Xi_ne_zero ottBox_starGraph _ one_pos hcrit subset_rfl

/-- **Non-vanishing of the expectation of a product of local perturbations.** For admissible
constants, `K ≥ 1` and local factors with `‖φ_v‖ ≤ e^{-a_L}`:
`E[∏_{v ∈ LL} (1 + φ_v(s_T))] ≠ 0`. -/
theorem ottField_expect_ne_zero {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (hK : 1 ≤ K)
    (hc : Real.log 2 ≤ ottConst_c l L K)
    (hsmall : 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2)
    (hM : N ^ 3 + 3 ≤ M) {φ : Site → Finset Site → ℂ}
    (hloc : ∀ (v : Site) (σ σ' : Finset Site),
      (∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) → φ v σ = φ v σ')
    (hφ : ∀ (v : Site) (σ : Finset Site), ‖φ v σ‖ ≤ Real.exp (-ottConst_aL l L K)) :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ v ∈ ottBox_coarse N, (1 + φ v (ottEnc_final l S L K N M ω))) ≠ 0 := by
  rw [ottField_expect_eq_Xi β hK hL N M hloc]
  exact ottField_Xi_ne_zero hB hS hL hc hsmall hM hφ

end Ising3D
