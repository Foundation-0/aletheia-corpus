import Ising.Shared.Analyticity.Polymers.EncLocal
import Ising.Shared.Analyticity.Polymers.PolymerProduct

/-!
# Stage F of the Ott route: exact factorisation over disjoint clusters (F3)

`ottEnc_expect_prod`: for pairwise disjoint sets `D_i ≠ LL` of coarse blocks and functions `f_i`
of the final configuration on `Δ_i⁺`,
`E[∏_i f_i(s_T) 1{C_{Δ_i} = D_i}] = ∏_i E[f_i(s_T) 1{C_{Δ_i} = D_i}]`.

This is proved from the locality statements F1 (`ottEnc_cluster_local`, `ottEnc_final_local`)
and the factorisation of finite product weights (`ottPolymer_expect_prod_real`): the `i`-th
factor depends only on the coordinates `I(D_i) = ottEnc_coords … (D i)`, and these sets of
coordinates are pairwise disjoint.
-/

namespace Ising3D

/-- The sets of coordinates owned by disjoint sets of blocks are disjoint. -/
theorem ottEnc_coords_disjoint (l S T L N : ℕ) {D D' : Finset Site} (h : Disjoint D D') :
    Disjoint (ottEnc_coords l S T L N D) (ottEnc_coords l S T L N D') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨w, hw, hD⟩ := ottEnc_mem_coords.1 hi
  obtain ⟨w', hw', hD'⟩ := ottEnc_mem_coords.1 hi'
  rw [hw] at hw'
  obtain rfl := Option.some.inj hw'
  exact Finset.disjoint_left.1 h hD hD'

/-- Two samples that agree on the coordinates `I(D)` give noises that agree on the coordinates
owned by `D`. -/
theorem ottEnc_agree_of_coords {l S T L N : ℕ} {D : Finset Site}
    {ω ω' : ottProb_space (ottBox_region L N) l S T}
    (h : ∀ i ∈ ottEnc_coords l S T L N D, ω i = ω' i) :
    ottEnc_agree L N D (ottProb_noise (ottBox_region L N) l S T ω)
      (ottProb_noise (ottBox_region L N) l S T ω') := by
  intro t w hw
  refine ⟨?_, fun s x ↦ ?_⟩
  · by_cases hc : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres (ottBox_region L N) l
    · rw [ottProb_noise_coin _ l S T ω hc, ottProb_noise_coin _ l S T ω' hc]
      refine h _ ?_
      exact ottEnc_mem_coords.2 ⟨w, rfl, hw⟩
    · rw [ottProb_noise_coin_of_not _ l S T ω hc, ottProb_noise_coin_of_not _ l S T ω' hc]
  · by_cases hc : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres (ottBox_region L N) l) ∧
        s < S ∧ x ∈ ottBox_region L N
    · rw [ottProb_noise_code _ l S T ω hc, ottProb_noise_code _ l S T ω' hc]
      refine h _ ?_
      exact ottEnc_mem_coords.2 ⟨w, rfl, hw⟩
    · rw [ottProb_noise_code_of_not _ l S T ω hc, ottProb_noise_code_of_not _ l S T ω' hc]

/-- **F3 (exact factorisation).** Let `K ≥ 1`, `L ≥ 3 l + 1`, and let `(Δ_i, D_i)`, `i ∈ s`, be
sets of coarse blocks with `Δ_i ⊆ LL`, `D_i ≠ LL` and the `D_i` pairwise disjoint. If `f_i` only
depends on the configuration on `Δ_i⁺`, then
`E[∏_i f_i(s_T) 1{C_{Δ_i} = D_i}] = ∏_i E[f_i(s_T) 1{C_{Δ_i} = D_i}]`. -/
theorem ottEnc_expect_prod {β : ℝ} {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {ι : Type*} (s : Finset ι) (Δ D : ι → Finset Site) (hΔ : ∀ i ∈ s, Δ i ⊆ ottBox_coarse N)
    (hD : ∀ i ∈ s, D i ≠ ottBox_coarse N)
    (hdisj : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → Disjoint (D i) (D i')) (f : ι → Finset Site → ℂ)
    (hf : ∀ i ∈ s, ∀ σ σ' : Finset Site,
      (∀ x ∈ ottEnc_plusRegion L N (Δ i), (x ∈ σ ↔ x ∈ σ')) → f i σ = f i σ') :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ i ∈ s, (f i (ottEnc_final l S L K N M ω) *
          if ottEnc_clusterAt l S L K N M ω (Δ i) = D i then 1 else 0)) =
      ∏ i ∈ s, ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        f i (ottEnc_final l S L K N M ω) *
          if ottEnc_clusterAt l S L K N M ω (Δ i) = D i then 1 else 0) := by
  unfold ottProb_expect
  refine ottPolymer_expect_prod_real _ (ottProb_sum_weight β (ottConst_q l) _ l S (M * K)) s
    (fun i ↦ ottEnc_coords l S (M * K) L N (D i))
    (fun i hi i' hi' hne ↦ ottEnc_coords_disjoint _ _ _ _ _ (hdisj i hi i' hi' hne)) _ ?_
  intro i hi ω ω' hω
  have hag := ottEnc_agree_of_coords hω
  have hiff := ottEnc_cluster_local (S := S) (M := M) hK hL (hΔ i hi) (hD i hi) hag
  unfold ottEnc_clusterAt
  by_cases hC : ottEnc_cluster l S L K N M
      (ottProb_noise (ottBox_region L N) l S (M * K) ω) (Δ i) = D i
  · have hC' := hiff.1 hC
    simp only [hC, hC', ↓reduceIte, mul_one]
    exact hf i hi _ _ fun x hx ↦ ottEnc_final_local hK hL (hΔ i hi) (hD i hi)
      (ottProb_noise_init_subset _ l S (M * K) ω) (ottProb_noise_init_subset _ l S (M * K) ω')
      hag hC hx
  · have hC' : ¬ottEnc_cluster l S L K N M
        (ottProb_noise (ottBox_region L N) l S (M * K) ω') (Δ i) = D i := fun h ↦ hC (hiff.2 h)
    simp only [hC, hC', ↓reduceIte, mul_zero]

end Ising3D
