import Ising.Shared.Criticality.BoundaryConditions.Corr
import Ising.Shared.Criticality.BoundaryConditions.Average
import Ising.Shared.Criticality.BoundaryConditions.Geometry
import Ising.Shared.Criticality.BoundaryConditions.Plus

/-!
# FV-ADCS in the box `cube M`: connectivity bounds for the trace law

Everything here is proved from the general statements of `AdcsCorr`, `AdcsAverage` and
`AdcsGeometry`, specialised to the ghost graph of the box `Λ = cube M` (lattice bonds
`E_H = latticeEdges (cube M)`, all bonds `E_G = adcsBoxEdges M`, couplings `adcsBoxJ β M`,
boundary `∂Λ = adcsBdry (cube M)`, trace law `μ = adcsBoxProb β M`).

* `adcsBoxProb_conn_le` (**L1**): `μ(u ↔_H v) ≤ twoPoint β (v - u)` for `u, v ∈ Λ`.
* `adcsPlus_pair_le` (**L2 + L3**): for `y, z ∈ Λ`,
  `⟨σ_y σ_z⟩_G ≤ twoPoint β (z - y) + tanh(β/2)^{-‖z-y‖₁} μ(y ↔_H ∂Λ)`.
* `adcsBox_sum_connTo_le` (**L8**): for the cores `adcsCore n a ⊆ Λ`, `a ∈ cube k`,
  `Σ_a Σ_{y ∈ core a} μ(y ↔_H ∂Λ) ≤ |cube k| |cube n| √(2 ε_n) + |cube n| c_n⁻¹ |∂Λ|`.
-/

open Finset

namespace Ising3D

/-- The graph Gibbs state only depends on the couplings of its bonds. -/
theorem adcs_graphGibbs_congr {V : Type*} [DecidableEq V] (Vs : Finset V) (E : Finset (Sym2 V))
    {J J' : Sym2 V → ℝ} (h : ∀ e ∈ E, J e = J' e) (A : Finset V → ℝ) :
    graphGibbs Vs E J A = graphGibbs Vs E J' A := by
  have h' : ∀ S : Finset V, ∑ e ∈ E, J e * pairSpin S e = ∑ e ∈ E, J' e * pairSpin S e :=
    fun S ↦ Finset.sum_congr rfl fun e he ↦ by rw [h e he]
  simp only [graphGibbs, h']

/-- The product of a list of equal factors. -/
theorem adcs_list_prod_map_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ)
    (h : ∀ e ∈ l, f e = c) : (l.map f).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', h a List.mem_cons_self,
      ih fun e he ↦ h e (List.mem_cons_of_mem _ he)]

/-- The ratio `Z_H(uv)/Z_H(∅)` of the box is the free two-point function of `cube M`. -/
theorem adcs_free_ratio_eq {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {u v : Site} (hu : u ∈ cube M)
    (hv : v ∈ cube M) (huv : u ≠ v) :
    currentSum (latticeEdges (cube M)) (adcsBoxJ β M) {u, v} /
        currentSum (latticeEdges (cube M)) (adcsBoxJ β M) ∅ =
      gibbs (cube M) (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S v) := by
  rw [gibbs_eq_graphGibbs,
    ← adcs_graphGibbs_congr (cube M) (latticeEdges (cube M))
      (fun e he ↦ adcsBoxJ_of_mem_latticeEdges β M he),
    bubble_graphGibbs_pair (cube M) (latticeEdges (cube M)) (adcsBoxJ β M)
      (latticeEdges_valid (cube M))
      (fun e he ↦ adcsBoxJ_nonneg hβ M e (adcsBoxEdges_latticeEdges_subset M he)) hu hv,
    adcs_pair_eq_symmDiff huv]

/-- The free two-point function of a cube is at most the infinite-volume one. -/
theorem adcs_gibbs_pair_le_twoPoint {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {u v : Site}
    (hu : u ∈ cube M) (hv : v ∈ cube M) (huv : u ≠ v) :
    gibbs (cube M) (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S v) ≤ twoPoint β (v - u) := by
  rw [siteField_latticeCoupling_gibbs]
  exact siteField_lattice_two_point_le hβ (Finset.Subset.refl _) hu hv huv

/-- The ratio `Z_G(uv)/Z_G(∅)` of the box is the two-point function of the ghost graph. -/
theorem adcs_plus_ratio_eq {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {u v : Site} (hu : u ∈ cube M)
    (hv : v ∈ cube M) (huv : u ≠ v) :
    currentSum (adcsBoxEdges M) (adcsBoxJ β M) {u, v} /
        currentSum (adcsBoxEdges M) (adcsBoxJ β M) ∅ =
      adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S u * spin S v) := by
  rw [adcsPlus, bubble_graphGibbs_pair (insert (adcsGhost M) (cube M))
      (adcsEdges (cube M) (adcsGhost M)) (adcsCoupling β (cube M) (adcsGhost M))
      (adcsEdges_valid (adcsGhost_notMem_cube M)) (adcsBoxJ_nonneg hβ M)
      (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv),
    adcs_pair_eq_symmDiff huv]
  rfl

/-- Two-point functions of the ghost graph of a box lie in `[0, 1]`. -/
theorem adcsPlus_pair_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {u v : Site}
    (hu : u ∈ insert (adcsGhost M) (cube M)) (hv : v ∈ insert (adcsGhost M) (cube M)) :
    adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S u * spin S v) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bubble_graphGibbs_pair_nonneg _ _ _ (adcsEdges_valid (adcsGhost_notMem_cube M))
      (adcsBoxJ_nonneg hβ M) hu hv,
    (abs_le.1 (bubble_abs_graphGibbs_pair_le_one _ _ _ u v)).2⟩

/-- **L1 in the box.** For `β ≥ 0` and `u, v ∈ cube M`, the probability that `u` and `v` are
connected by the lattice bonds of the trace is at most the infinite-volume free two-point
function: `μ(u ↔_H v) = ⟨σ_u σ_v⟩_H ⟨σ_u σ_v⟩_G ≤ ⟨σ_u σ_v⟩_H ≤ twoPoint β (v - u)`. -/
theorem adcsBoxProb_conn_le {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {u v : Site} (hu : u ∈ cube M)
    (hv : v ∈ cube M) :
    adcsBoxProb β M (fun ξ ↦ adcsConn (ξ ∩ latticeEdges (cube M)) u v) ≤ twoPoint β (v - u) := by
  have hHG := adcsBoxEdges_latticeEdges_subset M
  have hJ := adcsBoxJ_nonneg hβ M
  by_cases huv : u = v
  · subst huv
    rw [sub_self, twoPoint_origin_eq_one]
    exact adcsProb_le_one _ _ _ hHG hJ _
  · rw [adcsBoxProb, adcsProb_conn_eq _ _ _ hHG (adcsBoxEdges_not_isDiag M) hJ huv,
      adcs_free_ratio_eq hβ M hu hv huv, adcs_plus_ratio_eq hβ M hu hv huv]
    have h1 := adcs_gibbs_pair_le_twoPoint hβ M hu hv huv
    have h2 := adcsPlus_pair_mem_Icc hβ M (Finset.mem_insert_of_mem hu)
      (Finset.mem_insert_of_mem hv)
    have h3 : 0 ≤ gibbs (cube M) (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S v) :=
      bubble_gibbs_pair_nonneg β hβ hu hv
    nlinarith [h2.1, h2.2]

/-- **L3 in the box.** In a configuration of bonds of the ghost graph, a site of the box
connected to the ghost is connected to the inner boundary by lattice bonds. -/
theorem adcsBox_connTo_of_conn_ghost (M : ℕ) {ξ : Finset (Sym2 Site)} (hξ : ξ ⊆ adcsBoxEdges M)
    {y : Site} (hy : y ∈ cube M) (h : adcsConn ξ y (adcsGhost M)) :
    adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M)) :=
  adcsConnTo_of_conn_ghost (fun _ he hn ↦ adcs_ghost_mem_of_notMem (hξ he) hn)
    (fun _ hx ↦ adcs_mem_bdry_of_mk_mem (adcsGhost_notMem_cube M) (hξ hx))
    (fun h' ↦ adcsGhost_notMem_cube M (h' ▸ hy)) h

/-- **L2 + L3 in the box.** For `β > 0` and `y, z ∈ cube M`,
`⟨σ_y σ_z⟩_G ≤ twoPoint β (z - y) + tanh(β/2)^{-‖z - y‖₁} · μ(y ↔_H ∂Λ)`:
the two-point function of the ghost graph exceeds the free one by at most the probability
that `y` is connected to the boundary, times the cost of the path flip along a lattice path
from `y` to `z` of length `‖z - y‖₁`. -/
theorem adcsPlus_pair_le {β : ℝ} (hβ : 0 < β) (M : ℕ) {y z : Site} (hy : y ∈ cube M)
    (hz : z ∈ cube M) :
    adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S y * spin S z) ≤
      twoPoint β (z - y) + (Real.tanh (β / 2))⁻¹ ^ adcsL1 (z - y) *
        adcsBoxProb β M
          (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) := by
  have hHG := adcsBoxEdges_latticeEdges_subset M
  have hJ := adcsBoxJ_nonneg hβ.le M
  have ht : 0 < Real.tanh (β / 2) := adcs_tanh_pos (by linarith)
  have hμ := adcsProb_nonneg _ _ _ hHG hJ
    (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M)))
  have hT : ∀ m : ℕ, 0 ≤ (Real.tanh (β / 2))⁻¹ ^ m := fun m ↦ pow_nonneg (inv_nonneg.2 ht.le) m
  by_cases hyz : y = z
  · subst hyz
    rw [sub_self, twoPoint_origin_eq_one]
    have h1 := (adcsPlus_pair_mem_Icc hβ.le M (Finset.mem_insert_of_mem hy)
      (Finset.mem_insert_of_mem hy)).2
    have h2 := mul_nonneg (hT (adcsL1 0)) hμ
    unfold adcsBoxProb
    linarith
  · obtain ⟨w, hw⟩ := adcs_cube_walk M hy hz
    have hle : SimpleGraph.fromEdgeSet (latticeEdges (cube M) : Set (Sym2 Site)) ≤
        SimpleGraph.fromEdgeSet (adcsBoxEdges M : Set (Sym2 Site)) :=
      SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 hHG)
    have hprod : ((w.mapLe hle).edges.map fun e ↦ Real.tanh (adcsBoxJ β M e / 2)).prod =
        Real.tanh (β / 2) ^ adcsL1 (z - y) := by
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges,
        adcs_list_prod_map_const w.edges _ (Real.tanh (β / 2)) (fun e he ↦ by
          rw [adcsBoxJ_of_mem_latticeEdges β M (adcs_mem_of_mem_edges w he)]),
        SimpleGraph.Walk.length_edges, hw]
    have h1 := adcs_corr_sub_le (latticeEdges (cube M)) (adcsBoxEdges M) (adcsBoxJ β M) hHG
      (adcsBoxEdges_not_isDiag M) hJ (adcsGhost M)
      (fun e he hn ↦ adcs_ghost_mem_of_notMem he hn) hyz (w.mapLe hle)
    rw [hprod, adcs_free_ratio_eq hβ.le M hy hz hyz, adcs_plus_ratio_eq hβ.le M hy hz hyz] at h1
    have h2 : adcsProb (latticeEdges (cube M)) (adcsBoxEdges M) (adcsBoxJ β M)
        (fun ξ ↦ adcsConn ξ y (adcsGhost M)) ≤
        adcsBoxProb β M
          (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) :=
      adcsProb_mono _ _ _ hHG hJ fun ξ hξ h ↦ adcsBox_connTo_of_conn_ghost M hξ hy h
    have h3 := adcs_gibbs_pair_le_twoPoint hβ.le M hy hz hyz
    have hpos : 0 < Real.tanh (β / 2) ^ adcsL1 (z - y) := pow_pos ht _
    have h4 : adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S y * spin S z) -
        gibbs (cube M) (fun _ ↦ β) 0 (fun S ↦ spin S y * spin S z) ≤
        (Real.tanh (β / 2))⁻¹ ^ adcsL1 (z - y) *
          adcsBoxProb β M
            (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hpos]
      linarith
    linarith

/-- The sum of `twoPoint β (z - y)` over the pairs of sites of a core is the sum over the pairs
of sites of `cube n`. -/
theorem adcs_sum_core_twoPoint (β : ℝ) (n : ℕ) (a : Site) :
    ∑ y ∈ adcsCore n a, ∑ z ∈ adcsCore n a, twoPoint β (z - y) =
      ∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u) := by
  have hinj : Set.InjOn (fun c : Site ↦ c + (2 * (n : ℤ) + 1) • a) (cube n : Set Site) :=
    (add_left_injective _).injOn
  unfold adcsCore
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [add_sub_add_right_eq_sub]

/-- The pair sum in terms of the pair average: `√(2 Σ) = |cube n| √(2 ε_n)`. -/
theorem adcs_sqrt_pairSum (β : ℝ) (n : ℕ) :
    √(2 * ∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u)) =
      #(cube n) * √(2 * adcsPairAvg β n) := by
  have hc : (0 : ℝ) < #(cube n) := by
    rw [bubble_card_cube]
    positivity
  have h : 2 * ∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u) =
      (#(cube n) : ℝ) ^ 2 * (2 * adcsPairAvg β n) := by
    unfold adcsPairAvg
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]

/-- The tolerance constant is a lower bound for the insertion-tolerance constant of the
lattice bonds of every core inside the box. -/
theorem adcsTol_le {β : ℝ} (hβ : 0 < β) (M n : ℕ) {a : Site} (ha : adcsCore n a ⊆ cube M) :
    adcsTol β n ≤ ∏ e ∈ latticeEdges (adcsCore n a), min 1 (adcsBoxJ β M e ^ 2 / 2) / 2 := by
  have hprod : ∏ e ∈ latticeEdges (adcsCore n a), min 1 (adcsBoxJ β M e ^ 2 / 2) / 2 =
      (min 1 (β ^ 2 / 2) / 2) ^ #(latticeEdges (adcsCore n a)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [adcsBoxJ_of_mem_latticeEdges β M (latticeEdges_mono ha he)]
  have h0 : 0 ≤ min 1 (β ^ 2 / 2) / 2 := by positivity
  have h1 : min 1 (β ^ 2 / 2) / 2 ≤ 1 := by
    have := min_le_left (1 : ℝ) (β ^ 2 / 2)
    linarith
  have hcard : #(latticeEdges (adcsCore n a)) ≤ 3 * (2 * n + 1) ^ 3 := by
    have h := adcs_card_latticeEdges_le (adcsCore n a)
    rwa [adcsCore_card, bubble_card_cube] at h
  rw [hprod, adcsTol]
  exact pow_le_pow_of_le_one h0 h1 hcard

/-- **L8 in the box.** For `β > 0`, if the cores `adcsCore n a`, `a ∈ cube k`, lie in the box
`cube M`, then
`Σ_{a ∈ cube k} Σ_{y ∈ core a} μ(y ↔_H ∂Λ) ≤
  |cube k| · |cube n| · √(2 ε_n) + |cube n| · c_n⁻¹ · |∂Λ|`
with `ε_n = adcsPairAvg β n` and `c_n = adcsTol β n` (which does not depend on `M`). -/
theorem adcsBox_sum_connTo_le {β : ℝ} (hβ : 0 < β) (M n k : ℕ)
    (hcore : ∀ a ∈ cube k, adcsCore n a ⊆ cube M) :
    ∑ a ∈ cube k, ∑ y ∈ adcsCore n a, adcsBoxProb β M
        (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) ≤
      #(cube k) * (#(cube n) * √(2 * adcsPairAvg β n)) +
        #(cube n) * (adcsTol β n)⁻¹ * #(adcsBdry (cube M)) := by
  have hHG := adcsBoxEdges_latticeEdges_subset M
  have hJ := adcsBoxJ_nonneg hβ.le M
  have h := adcs_sum_connTo_le (latticeEdges (cube M)) (adcsBoxEdges M) (adcsBoxJ β M) hHG hJ
    (adcsBdry (cube M)) (cube k) (adcsCore n) (fun a ↦ latticeEdges (adcsCore n a))
    (fun a ha ↦ latticeEdges_mono (hcore a ha))
    (fun a _ e he ↦ (latticeEdges_valid _ e he).2)
    (fun a _ a' _ haa' ↦ adcsCore_disjoint n haa')
    (fun a _ y hy z hz ↦ adcsCore_conn n a hy hz)
    (adcsTol β n) (adcsTol_pos hβ n) (fun a ha ↦ adcsTol_le hβ M n (hcore a ha))
    #(cube n) (fun a _ ↦ (adcsCore_card n a).le)
    (∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u)) (fun a ha ↦ by
      rw [← adcs_sum_core_twoPoint β n a]
      exact Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun z hz ↦
        adcsBoxProb_conn_le hβ.le M (hcore a ha hy) (hcore a ha hz))
  rw [adcs_sqrt_pairSum] at h
  exact h

end Ising3D
