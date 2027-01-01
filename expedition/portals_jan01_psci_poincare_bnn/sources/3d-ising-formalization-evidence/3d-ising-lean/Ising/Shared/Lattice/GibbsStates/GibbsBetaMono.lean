import Ising.Shared.Lattice.GibbsStates.GibbsBetaDeriv
import Ising.Shared.Lattice.Graphs.TwoPointMonotone
import Ising.Shared.Lattice.GibbsStates.EnergyCovBounds

/-!
# Correlations increase with `β`; finite susceptibility below the critical coupling
-/

open Filter Topology

namespace Ising3D

/-- Ferromagnetic finite-volume correlations increase with `β`. -/
theorem gibbs_prod_spin_mono_beta (Λ C : Finset Site) (hC : C ⊆ Λ) {β β' : ℝ} (hβ : 0 ≤ β)
    (hββ' : β ≤ β') :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) ≤
      gibbs Λ (fun _ ↦ β') 0 (fun S ↦ ∏ x ∈ C, spin S x) := by
  have hd := hasDerivAt_gibbs Λ (fun S ↦ ∏ x ∈ C, spin S x)
  have hmono : MonotoneOn (fun s : ℝ ↦ gibbs Λ (fun _ ↦ s) 0 (fun S ↦ ∏ x ∈ C, spin S x))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    refine Finset.sum_nonneg fun b hb ↦ sub_nonneg.2 ?_
    rw [mem_bonds_iff] at hb
    have hne : b.1 ≠ b.1 + unitVec b.2 := by
      intro h
      have h' := congrFun (left_eq_add.mp h) b.2
      simp [unitVec] at h'
    simp only [gibbs_eq_graphGibbs]
    exact graphGibbs_prod_spin_mul_le Λ (latticeEdges Λ) (fun _ ↦ s) (latticeEdges_valid Λ)
      (fun _ _ ↦ le_of_lt hs) C hC b.1 (b.1 + unitVec b.2) hb.1 hb.2 hne
  exact hmono hβ (hβ.trans hββ') hββ'

/-- A finite-volume correlation on a centred cube is at most the infinite-volume one. -/
theorem gibbs_cube_le_gibbsInf (β : ℝ) (hβ : 0 ≤ β) (C : Finset Site) (n : ℕ)
    (hC : C ⊆ cube n) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) ≤
      gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x) := by
  refine ge_of_tendsto (tendsto_gibbs_cube β hβ C) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact gibbs_mono_region β hβ (cube_subset_cube hm) C hC

/-- Infinite-volume correlations increase with `β`. -/
theorem gibbsInf_prod_spin_mono_beta (C : Finset Site) {β β' : ℝ} (hβ : 0 ≤ β)
    (hββ' : β ≤ β') :
    gibbsInf β (fun S ↦ ∏ x ∈ C, spin S x) ≤ gibbsInf β' (fun S ↦ ∏ x ∈ C, spin S x) := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube C
  refine le_of_tendsto_of_tendsto (tendsto_gibbs_cube β hβ C)
    (tendsto_gibbs_cube β' (hβ.trans hββ') C) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact gibbs_prod_spin_mono_beta (cube n) C (hn₀.trans (cube_subset_cube hn)) hβ hββ'

/-- The two-point function increases with `β`. -/
theorem twoPoint_mono_beta {β β' : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (x : Site) :
    twoPoint β x ≤ twoPoint β' x := by
  obtain ⟨T, hT⟩ := exists_prod_spin_pair 0 x
  have e : (fun S ↦ spin S 0 * spin S x) = fun S ↦ ∏ y ∈ T, spin S y := funext hT
  simp only [twoPoint, e]
  exact gibbsInf_prod_spin_mono_beta T hβ hββ'

/-- Summing `σ₀ σₓ` over all configurations of a region containing `0` gives `0` when
`x ≠ 0`. -/
theorem sum_powerset_spin_zero_mul_spin_eq_zero (Λ : Finset Site) {x : Site}
    (h0 : (0 : Site) ∈ Λ) (hx : x ≠ 0) :
    ∑ S ∈ Λ.powerset, spin S 0 * spin S x = 0 := by
  rw [← Finset.insert_erase h0, Finset.sum_powerset_insert (Finset.notMem_erase 0 Λ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h0t : (0 : Site) ∉ t := fun h ↦ Finset.notMem_erase 0 Λ (Finset.mem_powerset.1 ht h)
  simp only [spin, h0t, Finset.mem_insert, hx, false_or, ↓reduceIte, true_or]
  split_ifs <;> norm_num

/-- At `β = 0` the two-point function vanishes off the origin. -/
theorem twoPoint_zero_of_ne {x : Site} (hx : x ≠ 0) : twoPoint 0 x = 0 := by
  refine gibbsInf_eq_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  have hb : ∀ S, boltzmann (cube n) (fun _ ↦ 0) 0 S = 1 := fun S ↦ by simp [boltzmann]
  have h0 : (0 : Site) ∈ cube n := mem_cube_iff_abs_le.2 fun d ↦ by simp
  simp only [gibbs, hb, mul_one, sum_powerset_spin_zero_mul_spin_eq_zero _ h0 hx, zero_div]

/-- At `β = 0` the two-point function is summable (it vanishes off the origin). -/
theorem summable_twoPoint_zero : Summable (twoPoint 0) := by
  exact summable_of_ne_finset_zero (s := {0}) fun _ hx ↦
    twoPoint_zero_of_ne (Finset.notMem_singleton.1 hx)

/-- Below the critical coupling the susceptibility is finite. -/
theorem summable_twoPoint_of_lt_criticalCoupling {β : ℝ} (hβ : 0 ≤ β)
    (h : β < criticalCoupling) : Summable (twoPoint β) := by
  have hne : {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)}.Nonempty :=
    ⟨0, le_rfl, summable_twoPoint_zero⟩
  obtain ⟨β₂, hβ₂, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact Summable.of_nonneg_of_le (fun x ↦ twoPoint_nonneg β hβ x)
    (fun x ↦ twoPoint_mono_beta hβ hlt.le x) hβ₂.2

end Ising3D
