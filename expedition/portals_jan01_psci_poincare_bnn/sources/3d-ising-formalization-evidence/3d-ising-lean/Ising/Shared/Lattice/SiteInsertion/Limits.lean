import Ising.Shared.Lattice.SiteInsertion.Definitions

/-!
# Site insertion, stage S4: monotonicity and limits of the marked correlations (claim 1)

For `K ≥ 0` the marked pair correlations `r_{ij,R}` in the predecessor regions `P_R` are
nonnegative, at most `1` and nondecreasing in `R ≥ 1` (Griffiths and monotonicity in the
region), hence converge; the limits do not depend on the increasing exhaustion of the
predecessor set by finite regions; at `K = 0` they vanish.
-/

open Filter Topology

namespace Ising3D

/-- Marked correlations are nonnegative when the marks lie in the region (`K ≥ 0`). -/
theorem siteIns_corr_nonneg {K : ℝ} (hK : 0 ≤ K) {Λ : Finset Site} {p : Finset (Fin 3)}
    (hp : p.image siteIns_mark ⊆ Λ) : 0 ≤ siteIns_corr Λ K p :=
  gibbs_prod_spin_nonneg_of_subset hK hp

/-- Marked correlations are at most `1`. -/
theorem siteIns_corr_le_one (Λ : Finset Site) (K : ℝ) (p : Finset (Fin 3)) :
    siteIns_corr Λ K p ≤ 1 :=
  (abs_le.1 (abs_gibbs_prod_spin_le_one Λ (p.image siteIns_mark) K)).2

/-- Marked correlations increase with the region (`K ≥ 0`, marks in the smaller region). -/
theorem siteIns_corr_mono {K : ℝ} (hK : 0 ≤ K) {Λ Λ' : Finset Site} (h : Λ ⊆ Λ')
    {p : Finset (Fin 3)} (hp : p.image siteIns_mark ⊆ Λ) :
    siteIns_corr Λ K p ≤ siteIns_corr Λ' K p :=
  gibbs_mono_region K hK h _ hp

/-- **Monotonicity and bounds (claim 1).** For `K ≥ 0` and `1 ≤ R ≤ R'`, every marked pair
correlation satisfies `0 ≤ r_{ij,R} ≤ r_{ij,R'} ≤ 1` (GKS and monotonicity in the region). -/
theorem siteIns_pairCorr_mono {K : ℝ} (hK : 0 ≤ K) {R R' : ℕ} (hR : 1 ≤ R) (hRR' : R ≤ R')
    (i j : Fin 3) :
    0 ≤ siteIns_pairCorr R K i j ∧ siteIns_pairCorr R K i j ≤ siteIns_pairCorr R' K i j ∧
      siteIns_pairCorr R' K i j ≤ 1 := by
  rw [siteIns_pairCorr_eq_corr, siteIns_pairCorr_eq_corr]
  exact ⟨siteIns_corr_nonneg hK (siteIns_image_mark_subset_pred hR _),
    siteIns_corr_mono hK (siteIns_pred_mono hRR') (siteIns_image_mark_subset_pred hR _),
    siteIns_corr_le_one _ _ _⟩

/-- For `K ≥ 0` the marked pair correlations converge as `R → ∞`. -/
theorem siteIns_tendsto_pairCorr {K : ℝ} (hK : 0 ≤ K) (i j : Fin 3) :
    Tendsto (fun R : ℕ ↦ siteIns_pairCorr R K i j) atTop (𝓝 (siteIns_pairLim K i j)) := by
  set g : ℕ → ℝ := fun R ↦ siteIns_pairCorr R K i j with hg
  have hmono : Monotone fun m ↦ g (m + 1) := monotone_nat_of_le_succ fun m ↦
    (siteIns_pairCorr_mono hK (Nat.le_add_left 1 m) (Nat.le_succ (m + 1)) i j).2.1
  have hconv : Tendsto (fun m ↦ g (m + 1)) atTop (𝓝 (⨆ m, g (m + 1))) :=
    tendsto_atTop_ciSup hmono ⟨1, by
      rintro _ ⟨m, rfl⟩
      exact (siteIns_pairCorr_mono hK (Nat.le_add_left 1 m) le_rfl i j).2.2⟩
  have h' : Tendsto g atTop (𝓝 (⨆ m, g (m + 1))) := (tendsto_add_atTop_iff_nat 1).1 hconv
  unfold siteIns_pairLim
  rw [h'.limUnder_eq]
  exact h'

/-- For `K ≥ 0` and `R ≥ 1`, `r_{ij,R} ≤ r_{ij}`. -/
theorem siteIns_pairCorr_le_pairLim {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) (i j : Fin 3) :
    siteIns_pairCorr R K i j ≤ siteIns_pairLim K i j :=
  ge_of_tendsto (siteIns_tendsto_pairCorr hK i j) <| (eventually_ge_atTop R).mono fun _ hm ↦
    (siteIns_pairCorr_mono hK hR hm i j).2.1

/-- For `K ≥ 0` the limiting pair correlations lie in `[0, 1]`. -/
theorem siteIns_pairLim_mem_Icc {K : ℝ} (hK : 0 ≤ K) (i j : Fin 3) :
    siteIns_pairLim K i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(siteIns_pairCorr_mono hK le_rfl le_rfl i j).1.trans
      (siteIns_pairCorr_le_pairLim hK le_rfl i j),
    le_of_tendsto (siteIns_tendsto_pairCorr hK i j) <| (eventually_ge_atTop 1).mono fun _ hm ↦
      (siteIns_pairCorr_mono hK hm le_rfl i j).2.2⟩

/-- **Limits (claim 1).** The marked pair correlations and their sum converge, with
`0 ≤ S(K) ≤ 3`. -/
theorem siteIns_tendsto {K : ℝ} (hK : 0 ≤ K) :
    (∀ i j : Fin 3, Tendsto (fun R : ℕ ↦ siteIns_pairCorr R K i j) atTop
        (𝓝 (siteIns_pairLim K i j))) ∧
      Tendsto (fun R : ℕ ↦ siteIns_S R K) atTop (𝓝 (siteIns_Sinf K)) ∧
      siteIns_Sinf K = siteIns_pairLim K 0 1 + siteIns_pairLim K 1 2 + siteIns_pairLim K 2 0 ∧
      0 ≤ siteIns_Sinf K ∧ siteIns_Sinf K ≤ 3 := by
  have hS : Tendsto (fun R : ℕ ↦ siteIns_S R K) atTop
      (𝓝 (siteIns_pairLim K 0 1 + siteIns_pairLim K 1 2 + siteIns_pairLim K 2 0)) :=
    ((siteIns_tendsto_pairCorr hK 0 1).add (siteIns_tendsto_pairCorr hK 1 2)).add
      (siteIns_tendsto_pairCorr hK 2 0)
  have hEq : siteIns_Sinf K =
      siteIns_pairLim K 0 1 + siteIns_pairLim K 1 2 + siteIns_pairLim K 2 0 := hS.limUnder_eq
  have h01 := siteIns_pairLim_mem_Icc hK 0 1
  have h12 := siteIns_pairLim_mem_Icc hK 1 2
  have h20 := siteIns_pairLim_mem_Icc hK 2 0
  refine ⟨siteIns_tendsto_pairCorr hK, hEq ▸ hS, hEq, ?_, ?_⟩
  · rw [hEq]
    linarith [h01.1, h12.1, h20.1]
  · rw [hEq]
    linarith [h01.2, h12.2, h20.2]

/-- For `K ≥ 0` and `1 ≤ R ≤ R'`, `0 ≤ S_R ≤ S_{R'} ≤ 3`. -/
theorem siteIns_S_mono {K : ℝ} (hK : 0 ≤ K) {R R' : ℕ} (hR : 1 ≤ R) (hRR' : R ≤ R') :
    0 ≤ siteIns_S R K ∧ siteIns_S R K ≤ siteIns_S R' K ∧ siteIns_S R' K ≤ 3 := by
  have h01 := siteIns_pairCorr_mono hK hR hRR' 0 1
  have h12 := siteIns_pairCorr_mono hK hR hRR' 1 2
  have h20 := siteIns_pairCorr_mono hK hR hRR' 2 0
  unfold siteIns_S
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h01.1, h01.2.1, h01.2.2, h12.1, h12.2.1, h12.2.2, h20.1,
    h20.2.1, h20.2.2]

/-- For `K ≥ 0` and `R ≥ 1`, `S_R ≤ S`. -/
theorem siteIns_S_le_Sinf {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    siteIns_S R K ≤ siteIns_Sinf K := by
  rw [(siteIns_tendsto hK).2.2.1]
  unfold siteIns_S
  linarith [siteIns_pairCorr_le_pairLim hK hR 0 1, siteIns_pairCorr_le_pairLim hK hR 1 2,
    siteIns_pairCorr_le_pairLim hK hR 2 0]

/-- **Exhaustion independence (claim 1).** Along any increasing sequence of finite subsets of
the predecessor set that eventually contains every predecessor site, the marked pair
correlations converge to the same limits. -/
theorem siteIns_exhaustion {K : ℝ} (hK : 0 ≤ K) (Q : ℕ → Finset Site) (hQ : Monotone Q)
    (hsub : ∀ n, ∀ x ∈ Q n, siteIns_lexLt x 0)
    (hexh : ∀ x : Site, siteIns_lexLt x 0 → ∃ n, x ∈ Q n) (i j : Fin 3) :
    Tendsto (fun n ↦ gibbs (Q n) (fun _ ↦ K) 0
        (fun S ↦ ∏ x ∈ ({siteIns_mark i, siteIns_mark j} : Finset Site), spin S x)) atTop
      (𝓝 (siteIns_pairLim K i j)) := by
  -- every finite set of predecessor sites is eventually contained in `Q n`
  have hfin : ∀ F : Finset Site, (∀ x ∈ F, siteIns_lexLt x 0) → ∀ᶠ n in atTop, F ⊆ Q n := by
    intro F hF
    have hex : ∀ x : Site, ∃ n, x ∈ F → x ∈ Q n := by
      intro x
      by_cases hx : x ∈ F
      · obtain ⟨n, hn⟩ := hexh x (hF x hx)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose N hN using hex
    filter_upwards [eventually_ge_atTop (F.sup N)] with n hn x hx
    exact hQ ((Finset.le_sup hx).trans hn) (hN x hx)
  have hA : ∀ R : ℕ, 1 ≤ R →
      ({siteIns_mark i, siteIns_mark j} : Finset Site) ⊆ siteIns_pred R := by
    intro R hR x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact siteIns_mark_mem_pred hR i
    · rw [Finset.mem_singleton.1 hx]
      exact siteIns_mark_mem_pred hR j
  have hA' : ∀ x ∈ ({siteIns_mark i, siteIns_mark j} : Finset Site), siteIns_lexLt x 0 :=
    fun x hx ↦ (siteIns_mem_pred.1 (hA 1 le_rfl hx)).2
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- lower bound: some `P_R` has correlation above `a`, and `P_R ⊆ Q n` eventually
    obtain ⟨R, hR1, hRa⟩ := ((eventually_ge_atTop 1).and
      ((tendsto_order.1 (siteIns_tendsto_pairCorr hK i j)).1 a ha)).exists
    filter_upwards [hfin (siteIns_pred R) fun x hx ↦ (siteIns_mem_pred.1 hx).2] with n hn
    exact hRa.trans_le (gibbs_mono_region K hK hn _ (hA R hR1))
  · -- upper bound: `Q n` lies in some `P_R`
    filter_upwards [hfin _ hA'] with n hn
    obtain ⟨R, hR1, hR⟩ := siteIns_exists_subset_pred (Q n) (hsub n)
    exact ((gibbs_mono_region K hK hR _ hn).trans
      (siteIns_pairCorr_le_pairLim hK hR1 i j)).trans_lt ha

/-- Summing a spin product over all configurations of a region gives `0` as soon as one of
the sites of the product lies in the region. -/
theorem siteIns_sum_powerset_prod_spin_eq_zero (Λ A : Finset Site) {a : Site} (haΛ : a ∈ Λ)
    (haA : a ∈ A) : ∑ S ∈ Λ.powerset, ∏ x ∈ A, spin S x = 0 := by
  rw [← Finset.insert_erase haΛ, Finset.sum_powerset_insert (Finset.notMem_erase a Λ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hat : a ∉ t := fun h ↦ Finset.notMem_erase a Λ (Finset.mem_powerset.1 ht h)
  have h1 : spin t a = 1 := by simp [spin, hat]
  have h2 : spin (insert a t) a = -1 := by simp [spin]
  have h3 : ∏ x ∈ A.erase a, spin (insert a t) x = ∏ x ∈ A.erase a, spin t x :=
    Finset.prod_congr rfl fun x hx ↦ spin_insert_of_ne t (Finset.ne_of_mem_erase hx)
  rw [← Finset.mul_prod_erase A _ haA, ← Finset.mul_prod_erase A _ haA, h1, h2, h3]
  ring

/-- At `K = 0` a marked correlation of a nonempty set of marks present in the region
vanishes. -/
theorem siteIns_corr_zero {Λ : Finset Site} {p : Finset (Fin 3)} (hne : p.Nonempty)
    (hp : p.image siteIns_mark ⊆ Λ) : siteIns_corr Λ 0 p = 0 := by
  obtain ⟨d, hd⟩ := hne
  have hb : ∀ S, boltzmann Λ (fun _ ↦ (0 : ℝ)) 0 S = 1 := fun S ↦ by simp [boltzmann]
  have hmem : siteIns_mark d ∈ p.image siteIns_mark := Finset.mem_image_of_mem _ hd
  simp only [siteIns_corr, gibbs, hb, mul_one,
    siteIns_sum_powerset_prod_spin_eq_zero Λ _ (hp hmem) hmem, zero_div]

/-- At `K = 0` every marked pair correlation `r_{ij,R}`, `R ≥ 1`, and every limit `r_{ij}`
vanishes. -/
theorem siteIns_pairCorr_zero (R : ℕ) (hR : 1 ≤ R) (i j : Fin 3) :
    siteIns_pairCorr R 0 i j = 0 ∧ siteIns_pairLim 0 i j = 0 := by
  have h0 : ∀ R : ℕ, 1 ≤ R → siteIns_pairCorr R 0 i j = 0 := fun R hR ↦ by
    rw [siteIns_pairCorr_eq_corr]
    exact siteIns_corr_zero ⟨i, by simp⟩ (siteIns_image_mark_subset_pred hR _)
  refine ⟨h0 R hR, ?_⟩
  have hT : Tendsto (fun R : ℕ ↦ siteIns_pairCorr R 0 i j) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun R hR ↦ (h0 R hR).symm
  exact hT.limUnder_eq

/-- At `K = 0` every marked pair correlation vanishes, so `S_R(0) = S(0) = 0`. -/
theorem siteIns_S_zero (R : ℕ) (hR : 1 ≤ R) : siteIns_S R 0 = 0 ∧ siteIns_Sinf 0 = 0 := by
  have h0 : ∀ R : ℕ, 1 ≤ R → siteIns_S R 0 = 0 := by
    intro R hR
    have hc : ∀ i j : Fin 3, siteIns_pairCorr R 0 i j = 0 := fun i j ↦ by
      rw [siteIns_pairCorr_eq_corr]
      exact siteIns_corr_zero ⟨i, by simp⟩ (siteIns_image_mark_subset_pred hR _)
    simp only [siteIns_S, hc, add_zero]
  refine ⟨h0 R hR, ?_⟩
  have hT : Tendsto (fun R : ℕ ↦ siteIns_S R 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun R hR ↦ (h0 R hR).symm
  exact hT.limUnder_eq

end Ising3D
