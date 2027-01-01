import Ising.Shared.Analyticity.Polymers.EncCluster
import Ising.Shared.Analyticity.BlockDynamics.BoxGood
import Ising.Shared.Analyticity.Polymers.EncLocalChain

/-!
# Stage F of the Ott route: locality of the clusters and of the final configuration (F1)

Let `D ≠ LL` be a set of coarse blocks and let two noises agree on the coordinates owned by `D`
(`ottEnc_agree L N D ν ν'`: same coins and codes at every centre whose nearest point of `Λ_N` lies
in a block of `D`; the initial configurations are arbitrary). Then, for `K ≥ 1` and
`L ≥ 3 l + 1`:

* `ottEnc_cluster_local`: the event `{C_Δ = D}` is the same for both noises;
* `ottEnc_final_local`: on this event the final configurations `s_T`, `T = M K`, agree on `Δ⁺`.

In particular neither depends on the initial configuration. This is the decoupling property
behind the factorisation F3.
-/

namespace Ising3D

/-- **F1 (the event).** If two noises agree on the coordinates owned by `D ≠ LL`, then
`C_Δ = D` holds for both or for neither. -/
theorem ottEnc_cluster_local {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {Δ D : Finset Site} (hΔ : Δ ⊆ ottBox_coarse N) (hD : D ≠ ottBox_coarse N) {ν ν' : OttNoise}
    (h : ottEnc_agree L N D ν ν') :
    ottEnc_cluster l S L K N M ν Δ = D ↔ ottEnc_cluster l S L K N M ν' Δ = D := by
  -- `hK` and `hΔ` are not needed for the event: only `L ≥ 3 l + 1` and `D ≠ LL` are used
  have _ := hK
  have _ := hΔ
  have key : ∀ {ν₁ ν₂ : OttNoise}, ottEnc_agree L N D ν₁ ν₂ →
      ottEnc_cluster l S L K N M ν₁ Δ = D → ottEnc_cluster l S L K N M ν₂ Δ = D := by
    intro ν₁ ν₂ h₁₂ hC
    have hB := ottEnc_badOf_eq_of_agree hL hD h₁₂ hC
    unfold ottEnc_cluster at hC ⊢
    exact (ottEnc_clusterOf_congr N hB).trans hC
  exact ⟨key h, key (ottEnc_agree_symm h)⟩

/-- **F1 (the configuration).** If two noises with initial configurations in `Λ_N` agree on the
coordinates owned by `D ≠ LL` and `C_Δ = D`, then the final configurations of the two global
chains agree on `Δ⁺`. -/
theorem ottEnc_final_local {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {Δ D : Finset Site} (hΔ : Δ ⊆ ottBox_coarse N) (hD : D ≠ ottBox_coarse N) {ν ν' : OttNoise}
    (hν : ν.init ⊆ ottBox_region L N) (hν' : ν'.init ⊆ ottBox_region L N)
    (h : ottEnc_agree L N D ν ν') (hC : ottEnc_cluster l S L K N M ν Δ = D) {x : Site}
    (hx : x ∈ ottEnc_plusRegion L N Δ) :
    x ∈ ottDyn_global (ottBox_region L N) l S ν (M * K) ↔
      x ∈ ottDyn_global (ottBox_region L N) l S ν' (M * K) := by
  -- `hΔ` is not needed: the blocks of `Δ⁺` are blocks of `LL` next to the blocks of `Δ` anyway
  have _ := hΔ
  have hC' : ottEnc_clusterOf N M (ottEnc_notGood l S L K N M ν) Δ = D := hC
  have hg : ¬ottEnc_giantOf M (ottEnc_notGood l S L K N M ν) Δ := by
    refine ottEnc_not_giantOf_of_ne (N := N) ?_
    rw [hC']
    exact hD
  obtain ⟨hxΛ, j, hjΔ, hxj⟩ := Finset.mem_filter.1 hx
  have hseed : (j, M) ∈ ottEnc_badOf M (ottEnc_notGood l S L K N M ν) Δ :=
    ottEnc_seeds_subset_badOf M _ Δ
      (show (j, M) ∈ Δ ×ˢ ({M} : Finset ℕ) from
        Finset.mem_product.2 ⟨hjΔ, Finset.mem_singleton_self M⟩)
  have hB3 : ∀ b ∈ ottEnc_badOf M (ottEnc_notGood l S L K N M ν) Δ, 3 ≤ b.2 := by
    intro b hb
    by_contra hlt
    exact hg ⟨b, hb, by omega⟩
  have hM3 : 3 ≤ M := hB3 _ hseed
  have hidx : ottBox_index L x ∈ ottBlock_ball j 1 := by
    have h1 := ottEnc_index_mem_ball (L := L) (r := L + 1) (by omega) hxj
    rwa [ottEnc_index_centre] at h1
  have hMK : (M - 1) * K < M * K := by
    have h1 : M = M - 1 + 1 := by omega
    conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
    omega
  exact ottEnc_global_iff_of_near hK hL hν hν' hB3
    (fun b hb c hc hadj hng ↦ ottEnc_badOf_closed hb hadj (Finset.mem_filter.2 ⟨hc, hng⟩))
    (ottEnc_agreeAt_of_cluster_eq hL hD h hC) (M * K) x M hxΛ (by omega) le_rfl hMK le_rfl
    ⟨(j, M), hseed, hidx, Nat.le_succ M, Nat.le_succ M⟩

end Ising3D
