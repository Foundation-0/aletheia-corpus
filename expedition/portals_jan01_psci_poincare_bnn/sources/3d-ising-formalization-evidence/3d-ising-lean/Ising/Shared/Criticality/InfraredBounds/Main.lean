import Ising.Shared.Criticality.InfraredBounds.Chain
import Ising.Shared.Criticality.InfraredBounds.Flow
import Ising.Shared.Criticality.InfraredBounds.Phi
import Ising.Shared.Criticality.InfraredBounds.ZeroMode
import Ising.Shared.Lattice.GibbsStates.GibbsInfContinuity
import Ising.Shared.Criticality.BoundaryConditions.Lattice

/-!
# The averaged infrared bound for the Ising model on `ℤ³`, up to the critical point

For the nearest-neighbour Ising model on `ℤ³` with free boundary conditions, the average
`adcsPairAvg β n = |Λ_n|⁻² Σ_{u,v ∈ Λ_n} G_β(v - u)` of the infinite-volume two-point function
over the pairs of sites of the cube `Λ_n = [-n, n]³` satisfies

* `infra_pairAvg_le` (IR-q): `adcsPairAvg β n ≤ 21 / (2 β (2n+1))` for `0 < β < β_c`;
* `infra_pairAvg_le_critical` (IR-c): the same bound at `β = β_c` (left-continuity of the free
  state);
* `infra_exists_pairAvg_le` (IR): `adcsPairAvg β_c n` is arbitrarily small — the hypothesis
  `hIR` of `adcs_plusMag_le_of_pairAvg` at `β = β_c`.

Proof of (IR-q): on the torus `(ℤ/L)³`, `L = 2^k (2n+1)`, Gaussian domination with edge fields
(`infra_gaussDom`) gives the infrared bound in flow form (`infra_flow_bound`); the test function
`1_B/s³ - 1/L³`, `B` a block of side `s = 2n+1`, is the divergence of the multiscale flow
`infraFlow` of energy at most `21/(2s)` (`infraDiv_infraFlow`, `infraEnergy_infraFlow_le`), so
the block average of the torus two-point function is at most `21/(2βs) + 2 χ_T / L³`
(`infra_block_avg_le`); the susceptibility `χ_T` of the torus is bounded uniformly in `L` below
`β_c` (`infra_chi_le`, `infra_exists_bubblePhi_lt_one`); the free state of a cube embedded in
the torus is dominated by the torus state (`infra_gibbs_cube_le`, Griffiths); finally
`k → ∞` and then the cube `→ ℤ³`.
-/

open Filter Topology

namespace Ising3D

/-- **Free cube ≤ torus** (IR-J1). For `2N + 1 ≤ L` the cube `Λ_N` embeds in the torus
`(ℤ/L)³` as a subgraph, so by Griffiths' inequalities the free two-point function of the cube
is at most the two-point function of the torus. -/
theorem infra_gibbs_cube_le (N L : ℕ) [NeZero L] (hN : 2 * N + 1 ≤ L) (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) {a b : Site} (ha : a ∈ cube N) (hb : b ∈ cube N) :
    gibbs (cube N) (fun _ ↦ β) 0 (fun S ↦ spin S a * spin S b) ≤
      infraGibbs L β (fun S ↦ spin S (infraEmbed L a) * spin S (infraEmbed L b)) := by
  have hinj : Set.InjOn (infraEmbed L) (cube N : Set Site) := infraEmbed_injOn hN
  have hval := latticeEdges_valid (cube N)
  -- the image graph
  have hEimg : ∀ e ∈ (latticeEdges (cube N)).image (Sym2.map (infraEmbed L)),
      ∀ v ∈ e, v ∈ (cube N).image (infraEmbed L) := by
    intro e he v hv
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    exact Finset.mem_image_of_mem _ ((hval e' he').2 w hw)
  have hEsub : (latticeEdges (cube N)).image (Sym2.map (infraEmbed L)) ⊆ infraEdges L := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he'
    rw [Sym2.map_mk, infraEmbed_add, infraEmbed_unitVec]
    exact infraEdges_mk_add_mem L _ _
  -- the observable as a spin product
  have hf : (fun T : Finset (InfraSite L) ↦
      spin T (infraEmbed L a) * spin T (infraEmbed L b)) =
      fun T ↦ ∏ v ∈ symmDiff ({infraEmbed L a} : Finset (InfraSite L)) {infraEmbed L b},
        spin T v := by
    funext T
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  have hsub : symmDiff ({infraEmbed L a} : Finset (InfraSite L)) {infraEmbed L b} ⊆
      (cube N).image (infraEmbed L) := by
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨h, -⟩ | ⟨h, -⟩
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_image_of_mem _ ha
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_image_of_mem _ hb
  -- relabelling
  have h1 : gibbs (cube N) (fun _ ↦ β) 0 (fun S ↦ spin S a * spin S b) =
      graphGibbs ((cube N).image (infraEmbed L))
        ((latticeEdges (cube N)).image (Sym2.map (infraEmbed L))) (fun _ ↦ β)
        (fun T ↦ spin T (infraEmbed L a) * spin T (infraEmbed L b)) := by
    rw [gibbs_eq_graphGibbs, infra_graphGibbs_image_of_injOn (infraEmbed L) (cube N) hinj
      (latticeEdges (cube N)) (fun e he ↦ (hval e he).2) β]
    refine infra_graphGibbs_congr _ _ _ fun S hS ↦ ?_
    rw [infra_spin_image_of_injOn hinj hS ha, infra_spin_image_of_injOn hinj hS hb]
  rw [h1, infraGibbs, hf, ← graphGibbs_superset_vertices ((cube N).image (infraEmbed L))
    Finset.univ _ (fun _ ↦ β) hEimg (Finset.subset_univ _) _ hsub]
  exact graphGibbs_mono_edges Finset.univ _ (infraEdges L) (fun _ ↦ β) (infraEdges_valid L hL)
    (fun _ _ ↦ hβ) hEsub _ (Finset.subset_univ _)

/-- The block of side `2n + 1` of the torus is the image of the cube `Λ_n`, translated by
`(n, n, n)` and reduced modulo `L`. -/
theorem infraBlock_eq_image (L n : ℕ) [NeZero L] (hL : 2 * n + 1 ≤ L) :
    infraBlock L (2 * n + 1) =
      (cube n).image fun y : Site ↦ infraEmbed L (y + fun _ ↦ (n : ℤ)) := by
  ext p
  simp only [infraBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hp
    refine ⟨fun i ↦ ((p i).val : ℤ) - n, ?_, ?_⟩
    · rw [mem_cube_iff_abs_le]
      intro i
      have := hp i
      rw [abs_le]
      constructor <;> omega
    · funext i
      simp only [infraEmbed, Pi.add_apply, sub_add_cancel, Int.cast_natCast]
      exact ZMod.natCast_zmod_val (p i)
  · rintro ⟨y, hy, rfl⟩ i
    rw [mem_cube_iff_abs_le] at hy
    have hyi := abs_le.1 (hy i)
    have h1 : (((infraEmbed L (y + fun _ ↦ (n : ℤ)) i).val : ℕ) : ℤ) = (y i + n) % (L : ℤ) := by
      simp only [infraEmbed, Pi.add_apply]
      exact ZMod.val_intCast _
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega

/-- **The finite-volume inequality.** For `β > 0`, if `φ_β(Λ_{n₀}) < 1`, then for all `N ≥ 2n`
and all `k ≥ 2` with `L = 2^k (2n+1) ≥ max (2N+1, 2n₀+3)`, the average over the pairs of sites
of (a translate of) `Λ_n` of the free two-point function of the cube `Λ_N` is at most
`21 / (2β(2n+1)) + 2 K / L³`, `K = |Λ_{n₀}| / (1 - φ_β(Λ_{n₀}))`. -/
theorem infra_cube_avg_le {β : ℝ} (hβ : 0 < β) (n n₀ : ℕ) (hφ : bubblePhi β (cube n₀) < 1)
    (N k : ℕ) (hk : 2 ≤ k) (hN : 2 * N + 1 ≤ 2 ^ k * (2 * n + 1))
    (hn₀ : 2 * n₀ + 3 ≤ 2 ^ k * (2 * n + 1)) (hnN : 2 * n ≤ N) :
    (∑ y ∈ cube n, ∑ z ∈ cube n, gibbs (cube N) (fun _ ↦ β) 0
        (fun S ↦ spin S (y + fun _ ↦ (n : ℤ)) * spin S (z + fun _ ↦ (n : ℤ)))) /
        ((cube n).card : ℝ) ^ 2 ≤
      21 / (2 * β * (2 * n + 1)) +
        2 * (((cube n₀).card : ℝ) / (1 - bubblePhi β (cube n₀))) /
          ((2 ^ k * (2 * n + 1) : ℕ) : ℝ) ^ 3 := by
  set L : ℕ := 2 ^ k * (2 * n + 1) with hLdef
  have hLne : NeZero L := ⟨by positivity⟩
  have h2 : 2 ∣ L := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have h4 : 4 ≤ L := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    have : 2 ^ 2 * 1 ≤ 2 ^ k * (2 * n + 1) := Nat.mul_le_mul h (by omega)
    omega
  set c : Site := fun _ ↦ (n : ℤ) with hc
  -- the block is the image of the cube
  have hB : infraBlock L (2 * n + 1) = (cube n).image fun y : Site ↦ infraEmbed L (y + c) :=
    infraBlock_eq_image L n (by omega)
  have hmem : ∀ y ∈ cube n, y + c ∈ cube N := by
    intro y hy
    rw [mem_cube_iff_abs_le] at hy ⊢
    intro i
    have hyi := abs_le.1 (hy i)
    rw [abs_le]
    simp only [Pi.add_apply, hc]
    constructor <;> omega
  have hψ : Set.InjOn (fun y : Site ↦ infraEmbed L (y + c)) (cube n : Set Site) := by
    intro y hy z hz h
    exact add_right_cancel (infraEmbed_injOn hN (hmem y hy) (hmem z hz) h)
  have hcard : (infraBlock L (2 * n + 1)).card = (cube n).card := by
    rw [hB, Finset.card_image_of_injOn hψ]
  have hcube : ((cube n).card : ℝ) = ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
    rw [bubble_card_cube]
    push_cast
    ring
  have hcpos : (0 : ℝ) < ((cube n).card : ℝ) := by
    rw [hcube]
    positivity
  have hne : (infraBlock L (2 * n + 1)).Nonempty := by
    rw [← Finset.card_pos, hcard, bubble_card_cube]
    positivity
  -- the flow
  have hdiv : ∀ x, infraDiv (infraFlow L (2 * n + 1) k) x =
      (if x ∈ infraBlock L (2 * n + 1) then 1 / ((infraBlock L (2 * n + 1)).card : ℝ) else 0) -
        1 / (L : ℝ) ^ 3 := by
    intro x
    rw [infraDiv_infraFlow L (2 * n + 1) k (by omega) hLdef x, hcard, hcube]
  have hE := infraEnergy_infraFlow_le L (2 * n + 1) k (by omega)
  -- the chain on the torus
  have hchain := infra_block_avg_le L h2 (by omega) hβ (infraBlock L (2 * n + 1)) hne
    (infraFlow L (2 * n + 1) k) hdiv _ (fun y ↦ infra_chi_le n₀ hβ.le hφ L hn₀ y)
  rw [hcard] at hchain
  -- comparison of the cube with the torus
  have hcmp : ∑ y ∈ cube n, ∑ z ∈ cube n, gibbs (cube N) (fun _ ↦ β) 0
      (fun S ↦ spin S (y + c) * spin S (z + c)) ≤
      ∑ p ∈ infraBlock L (2 * n + 1), ∑ q ∈ infraBlock L (2 * n + 1),
        infraGibbs L β (fun S ↦ spin S p * spin S q) := by
    rw [hB, Finset.sum_image hψ]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [Finset.sum_image hψ]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    exact infra_gibbs_cube_le N L hN (by omega) hβ.le (hmem y hy) (hmem z hz)
  calc (∑ y ∈ cube n, ∑ z ∈ cube n, gibbs (cube N) (fun _ ↦ β) 0
        (fun S ↦ spin S (y + c) * spin S (z + c))) / ((cube n).card : ℝ) ^ 2
      ≤ (∑ p ∈ infraBlock L (2 * n + 1), ∑ q ∈ infraBlock L (2 * n + 1),
          infraGibbs L β (fun S ↦ spin S p * spin S q)) / ((cube n).card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcmp (by positivity)
    _ ≤ infraEnergy (infraFlow L (2 * n + 1) k) / β +
          2 * (((cube n₀).card : ℝ) / (1 - bubblePhi β (cube n₀))) / (L : ℝ) ^ 3 := hchain
    _ ≤ 21 / (2 * β * (2 * n + 1)) +
          2 * (((cube n₀).card : ℝ) / (1 - bubblePhi β (cube n₀))) / (L : ℝ) ^ 3 := by
        have h1 : infraEnergy (infraFlow L (2 * n + 1) k) / β ≤
            21 / (2 * ((2 * n + 1 : ℕ) : ℝ)) / β :=
          div_le_div_of_nonneg_right hE hβ.le
        have h2 : 21 / (2 * ((2 * n + 1 : ℕ) : ℝ)) / β = 21 / (2 * β * (2 * n + 1)) := by
          push_cast
          field_simp
        linarith

/-- **(IR-q)** The averaged infrared bound below the critical coupling: for `0 < β < β_c`,
`|Λ_n|⁻² Σ_{u,v ∈ Λ_n} G_β(v - u) ≤ 21 / (2 β (2n+1))`. -/
theorem infra_pairAvg_le (β : ℝ) (hβ : 0 < β) (hβc : β < criticalCoupling) (n : ℕ) :
    adcsPairAvg β n ≤ 21 / (2 * β * (2 * n + 1)) := by
  obtain ⟨n₀, hφ⟩ := infra_exists_bubblePhi_lt_one hβ.le hβc
  set K : ℝ := ((cube n₀).card : ℝ) / (1 - bubblePhi β (cube n₀)) with hK
  have hK0 : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set c : Site := fun _ ↦ (n : ℤ) with hc
  -- the bound for the free state of every large cube: let `k → ∞`
  have hN : ∀ N : ℕ, 2 * n ≤ N →
      (∑ y ∈ cube n, ∑ z ∈ cube n, gibbs (cube N) (fun _ ↦ β) 0
        (fun S ↦ spin S (y + c) * spin S (z + c))) / ((cube n).card : ℝ) ^ 2 ≤
        21 / (2 * β * (2 * n + 1)) := by
    intro N hnN
    have hlim : Tendsto (fun k : ℕ ↦ 21 / (2 * β * (2 * n + 1)) + 2 * K / (k : ℝ)) atTop
        (𝓝 (21 / (2 * β * (2 * n + 1)) + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 * K)).const_add _
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max 2 (max (2 * N + 1) (2 * n₀ + 3)))] with k hk
    have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hk3 : 2 * N + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk4 : 2 * n₀ + 3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    have hLk : k ≤ 2 ^ k * (2 * n + 1) :=
      hpow.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    refine (infra_cube_avg_le hβ n n₀ hφ N k hk2 (by omega) (by omega) hnN).trans ?_
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL1 : (1 : ℝ) ≤ ((2 ^ k * (2 * n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 ^ k * (2 * n + 1))
    have hL3 : (k : ℝ) ≤ ((2 ^ k * (2 * n + 1) : ℕ) : ℝ) ^ 3 := by
      have h1 : (k : ℝ) ≤ ((2 ^ k * (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast hLk
      exact h1.trans (le_self_pow₀ hL1 (by norm_num))
    have : 2 * K / ((2 ^ k * (2 * n + 1) : ℕ) : ℝ) ^ 3 ≤ 2 * K / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos hL3
    linarith
  -- let the cube grow
  have hlimN : Tendsto (fun N : ℕ ↦ (∑ y ∈ cube n, ∑ z ∈ cube n,
      gibbs (cube N) (fun _ ↦ β) 0 (fun S ↦ spin S (y + c) * spin S (z + c))) /
        ((cube n).card : ℝ) ^ 2) atTop (𝓝 (adcsPairAvg β n)) := by
    unfold adcsPairAvg
    refine Tendsto.div_const (tendsto_finsetSum _ fun y _ ↦ tendsto_finsetSum _ fun z _ ↦ ?_) _
    have h := bubble_liebInf_tendsto_pair β hβ.le (y + c) (z + c)
    rwa [add_sub_add_right_eq_sub] at h
  exact le_of_tendsto hlimN (eventually_atTop.2 ⟨2 * n, hN⟩)

/-- The two-point function is left-continuous in `β` at every `β₀ > 0`. -/
theorem infra_tendsto_twoPoint_left (x : Site) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    Tendsto (fun β : ℝ ↦ twoPoint β x) (𝓝[<] β₀) (𝓝 (twoPoint β₀ x)) := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod 0 x
  have h := tendsto_gibbsInf_prod_spin_left A hβ₀
  simp only [twoPoint, hA]
  exact h

/-- **(IR-c)** The averaged infrared bound at the critical coupling:
`|Λ_n|⁻² Σ_{u,v ∈ Λ_n} G_{β_c}(v - u) ≤ 21 / (2 β_c (2n+1))`. -/
theorem infra_pairAvg_le_critical (n : ℕ) :
    adcsPairAvg criticalCoupling n ≤ 21 / (2 * criticalCoupling * (2 * n + 1)) := by
  have hc := criticalCoupling_pos
  have hf : Tendsto (fun β : ℝ ↦ adcsPairAvg β n) (𝓝[<] criticalCoupling)
      (𝓝 (adcsPairAvg criticalCoupling n)) := by
    unfold adcsPairAvg
    exact Tendsto.div_const (tendsto_finsetSum _ fun u _ ↦ tendsto_finsetSum _ fun v _ ↦
      infra_tendsto_twoPoint_left (v - u) hc) _
  have hg : Tendsto (fun β : ℝ ↦ 21 / (2 * β * (2 * (n : ℝ) + 1))) (𝓝[<] criticalCoupling)
      (𝓝 (21 / (2 * criticalCoupling * (2 * (n : ℝ) + 1)))) := by
    have hne : 2 * criticalCoupling * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun β : ℝ ↦ 21 / (2 * β * (2 * (n : ℝ) + 1)))
        criticalCoupling :=
      ContinuousAt.div continuousAt_const
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) hne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with β hβ
  exact infra_pairAvg_le β hβ.1 hβ.2 n

/-- **(IR)** The averaged infrared input at the critical point: the pair averages of the
critical two-point function over cubes are arbitrarily small. This is exactly the hypothesis
`hIR` of `adcs_plusMag_le_of_pairAvg` (`AdcsMain.lean`) at `β = β_c`. -/
theorem infra_exists_pairAvg_le :
    ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, adcsPairAvg criticalCoupling n ≤ δ := by
  intro δ hδ
  have hc := criticalCoupling_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (21 / (2 * criticalCoupling * δ))
  refine ⟨n, (infra_pairAvg_le_critical n).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

end Ising3D
