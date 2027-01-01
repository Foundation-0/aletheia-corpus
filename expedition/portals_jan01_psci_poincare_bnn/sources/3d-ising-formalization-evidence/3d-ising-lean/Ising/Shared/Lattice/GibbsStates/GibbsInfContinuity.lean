import Ising.Shared.Lattice.GibbsStates.LatticeCovBound

/-!
# Continuity in `β` of infinite-volume correlations below the critical coupling
-/

open Filter Topology

namespace Ising3D

/-- Infinite-volume correlations are Lipschitz in `β` below a coupling of finite
susceptibility. -/
theorem gibbsInf_prod_spin_sub_le_covBound_mul {β β' β₂ : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β')
    (hβ' : β' ≤ β₂) (hχ : Summable (twoPoint β₂)) (C : Finset Site) :
    gibbsInf β' (fun S ↦ ∏ x ∈ C, spin S x) - gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x) ≤
      covBound C β₂ * (β' - β) := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube C
  have hfin : ∀ n : ℕ, n₀ ≤ n →
      gibbs (cube n) (fun _ ↦ β') 0 (fun S ↦ ∏ x ∈ C, spin S x) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) ≤
          covBound C β₂ * (β' - β) := by
    intro n hn
    have hC : C ⊆ cube n := hn₀.trans (cube_subset_cube hn)
    have hd := hasDerivAt_gibbs (cube n) (fun S ↦ ∏ x ∈ C, spin S x)
    refine (convex_Icc β β').image_sub_le_mul_sub_of_deriv_le
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
      β ⟨le_rfl, hββ'⟩ β' ⟨hββ', le_rfl⟩ hββ'
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    exact sum_bonds_cov_le_covBound n (hβ.trans hs.1.le) (hs.2.le.trans hβ') hχ C hC
  refine le_of_tendsto
    ((tendsto_gibbs_cube β' (hβ.trans hββ') C).sub (tendsto_gibbs_cube β hβ C)) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact hfin n hn

/-- Infinite-volume correlations are continuous in `β` on `[0, β_c)`. -/
theorem continuousOn_gibbsInf_prod_spin (C : Finset Site) :
    ContinuousOn (fun β : ℝ ↦ gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x))
      (Set.Ico 0 criticalCoupling) := by
  intro β₀ hβ₀
  obtain ⟨β₂, hβ₀₂, hβ₂c⟩ := exists_between hβ₀.2
  have hβ₂ : 0 ≤ β₂ := hβ₀.1.trans hβ₀₂.le
  have hχ := summable_twoPoint_of_lt_criticalCoupling hβ₂ hβ₂c
  set f : ℝ → ℝ := fun β ↦ gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x) with hf
  set K : ℝ := covBound C β₂ with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑' x : Site, twoPoint β₂ x := tsum_nonneg (twoPoint_nonneg β₂ hβ₂)
    simp only [hK, covBound]
    positivity
  have hsub : ∀ x ∈ Set.Icc 0 β₂, ∀ y ∈ Set.Icc 0 β₂, x ≤ y →
      |f x - f y| ≤ K * |x - y| := by
    intro x hx y hy hxy
    have h1 : f x ≤ f y := gibbsInf_prod_spin_mono_beta C hx.1 hxy
    have h2 : f y - f x ≤ K * (y - x) :=
      gibbsInf_prod_spin_sub_le_covBound_mul hx.1 hxy hy.2 hχ C
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h1)]
    exact h2
  have hlip : LipschitzOnWith K.toNNReal f (Set.Icc 0 β₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal K hK0, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · exact hsub x hx y hy hxy
    · rw [abs_sub_comm (f x), abs_sub_comm x]
      exact hsub y hy x hx hxy
  refine (hlip.continuousOn β₀ ⟨hβ₀.1, hβ₀₂.le⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Set.Iio β₂, isOpen_Iio, hβ₀₂, fun x hx ↦ ?_⟩
  exact ⟨hx.2.1, le_of_lt hx.1⟩

/-- Infinite-volume free-boundary correlations are left-continuous in `β` at every `β₀ > 0`. -/
theorem tendsto_gibbsInf_prod_spin_left (C : Finset Site) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    Tendsto (fun β : ℝ ↦ gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x)) (𝓝[<] β₀)
      (𝓝 (gibbsInf β₀ (fun S ↦ ∏ x ∈ C, spin S x))) := by
  have hpos : ∀ᶠ β in 𝓝[<] β₀, β ∈ Set.Ioo 0 β₀ := Ioo_mem_nhdsLT hβ₀
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := exists_subset_cube C
    obtain ⟨n, hn, hna⟩ := ((eventually_ge_atTop n₀).and
      ((tendsto_gibbs_cube β₀ hβ₀.le C).eventually (lt_mem_nhds ha))).exists
    have hC : C ⊆ cube n := hn₀.trans (cube_subset_cube hn)
    have hcont := (hasDerivAt_gibbs (cube n) (fun S ↦ ∏ x ∈ C, spin S x) β₀).continuousAt
    have hev : ∀ᶠ β in 𝓝[<] β₀,
        a < gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) :=
      nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hna))
    filter_upwards [hev, hpos] with β hβ hβpos
    exact hβ.trans_le (gibbs_cube_le_gibbsInf β hβpos.1.le C n hC)
  · filter_upwards [hpos] with β hβ
    exact (gibbsInf_prod_spin_mono_beta C hβ.1.le hβ.2.le).trans_lt ha

end Ising3D
