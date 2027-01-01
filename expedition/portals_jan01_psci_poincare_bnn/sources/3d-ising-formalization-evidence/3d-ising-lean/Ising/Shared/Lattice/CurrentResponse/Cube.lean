import Ising.Shared.Lattice.CurrentResponse.Crossing
import Ising.Shared.Lattice.CurrentResponse.CubeSym

/-!
# Random-current responses: the cube relation (stage U8, P2-CUBE-PAIRING (P22))

On the cube `{0,1}³` (vertices `4x + 2y + z`) with the alternating terminals `0, 6, 5, 3` and
constant coupling `K ≥ 0`, put `A = Z_∅`, `B = Z_{v₁v₂}`, `D = Z_{v₁v₂v₃v₄}`.

* All six terminal pairs have the same current sum (cube symmetry, `curResp_cube_corr_pair`).
* `AD - B² = 2 W^{1234,∅}(v₁v₃ | v₂v₄)`: the symmetry-free crossing defect
  (`curResp_crossing_defect`) with all pair correlations equal.
* The crossing weight is positive for `K > 0`, by the disjoint paths `0 - 4 - 5` and
  `6 - 7 - 3` (`curResp_crossing_lower`).
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

/-- The alternating terminals of the cube are distinct. -/
theorem curResp_cubeTerm_injective : Function.Injective curResp_cubeTerm := by
  unfold curResp_cubeTerm
  decide

/-- The path `0 - 4 - 5` of the cube, from the terminal `v₁ = 0` to the terminal `v₃ = 5`. -/
def curResp_cubePath₁ : (SimpleGraph.fromEdgeSet (curResp_cubeEdges : Set (Sym2 (Fin 8)))).Walk
    (curResp_cubeTerm 0) (curResp_cubeTerm 2) :=
  SimpleGraph.Walk.cons (v := 4)
    (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by decide, by decide⟩)
    (SimpleGraph.Walk.cons
      (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by decide, by decide⟩)
      SimpleGraph.Walk.nil)

/-- The path `6 - 7 - 3` of the cube, from the terminal `v₂ = 6` to the terminal `v₄ = 3`. -/
def curResp_cubePath₂ : (SimpleGraph.fromEdgeSet (curResp_cubeEdges : Set (Sym2 (Fin 8)))).Walk
    (curResp_cubeTerm 1) (curResp_cubeTerm 3) :=
  SimpleGraph.Walk.cons (v := 7)
    (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by decide, by decide⟩)
    (SimpleGraph.Walk.cons
      (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by decide, by decide⟩)
      SimpleGraph.Walk.nil)

/-- **The cube relation (P22).** With `A = Z_∅`, `B = Z_{v₁v₂}`, `D = Z_{v₁v₂v₃v₄}` on the cube at
coupling `K ≥ 0`: all six terminal pairs have the same current sum, and
`AD - B² = 2 W^{1234,∅}(v₁v₃ | v₂v₄)`, which is positive for `K > 0`. -/
theorem curResp_cube_pairing {K : ℝ} (hK : 0 ≤ K) :
    (∀ i j : Fin 4, i ≠ j →
      currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm i, curResp_cubeTerm j} =
        currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm 0, curResp_cubeTerm 1}) ∧
      currentSum curResp_cubeEdges (fun _ ↦ K) ∅ *
          currentSum curResp_cubeEdges (fun _ ↦ K)
            {curResp_cubeTerm 0, curResp_cubeTerm 1, curResp_cubeTerm 2, curResp_cubeTerm 3} -
        currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm 0, curResp_cubeTerm 1} ^ 2 =
        2 * doubleCurrentWeight curResp_cubeEdges (fun _ ↦ K)
          {curResp_cubeTerm 0, curResp_cubeTerm 1, curResp_cubeTerm 2, curResp_cubeTerm 3} ∅
          (curResp_split (curResp_cubeTerm 0) (curResp_cubeTerm 2) (curResp_cubeTerm 1)
            (curResp_cubeTerm 3)) ∧
      (0 < K → 0 < doubleCurrentWeight curResp_cubeEdges (fun _ ↦ K)
          {curResp_cubeTerm 0, curResp_cubeTerm 1, curResp_cubeTerm 2, curResp_cubeTerm 3} ∅
          (curResp_split (curResp_cubeTerm 0) (curResp_cubeTerm 2) (curResp_cubeTerm 1)
            (curResp_cubeTerm 3))) := by
  have hE := curResp_cubeEdges_valid
  have hJ : ∀ e ∈ curResp_cubeEdges, 0 ≤ (fun _ ↦ K) e := fun _ _ ↦ hK
  have hinj := curResp_cubeTerm_injective
  have hZ := currentSum_empty_pos curResp_cubeEdges (fun _ ↦ K) hJ
  -- pair current sums through the correlations
  have hpairZ : ∀ i j : Fin 4, i ≠ j →
      currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm i, curResp_cubeTerm j} =
        curResp_corr Finset.univ curResp_cubeEdges (fun _ ↦ K)
          {curResp_cubeTerm i, curResp_cubeTerm j} *
          currentSum curResp_cubeEdges (fun _ ↦ K) ∅ := by
    intro i j _
    rw [curResp_corr_eq Finset.univ curResp_cubeEdges _ hE hJ _ (Finset.subset_univ _),
      Finset.coe_pair]
    field_simp
  have hpair : ∀ i j : Fin 4, i ≠ j →
      currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm i, curResp_cubeTerm j} =
        currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm 0, curResp_cubeTerm 1} := by
    intro i j hij
    rw [hpairZ i j hij, hpairZ 0 1 (by decide),
      curResp_cube_corr_pair (fun _ ↦ K) (fun _ ↦ rfl) i j hij]
  refine ⟨hpair, ?_, ?_⟩
  · obtain ⟨hdef, -⟩ := curResp_crossing_defect Finset.univ curResp_cubeEdges (fun _ ↦ K) hE hJ
      curResp_cubeTerm hinj fun _ ↦ Finset.mem_univ _
    have hc : ∀ i j : Fin 4, i ≠ j →
        curResp_corr Finset.univ curResp_cubeEdges (fun _ ↦ K)
          {curResp_cubeTerm i, curResp_cubeTerm j} =
          currentSum curResp_cubeEdges (fun _ ↦ K) {curResp_cubeTerm 0, curResp_cubeTerm 1} /
            currentSum curResp_cubeEdges (fun _ ↦ K) ∅ := by
      intro i j hij
      rw [← hpair i j hij,
        curResp_corr_eq Finset.univ curResp_cubeEdges _ hE hJ _ (Finset.subset_univ _),
        Finset.coe_pair]
    have h4 : curResp_corr Finset.univ curResp_cubeEdges (fun _ ↦ K)
        {curResp_cubeTerm 0, curResp_cubeTerm 1, curResp_cubeTerm 2, curResp_cubeTerm 3} =
        currentSum curResp_cubeEdges (fun _ ↦ K)
            {curResp_cubeTerm 0, curResp_cubeTerm 1, curResp_cubeTerm 2, curResp_cubeTerm 3} /
          currentSum curResp_cubeEdges (fun _ ↦ K) ∅ := by
      rw [curResp_corr_eq Finset.univ curResp_cubeEdges _ hE hJ _ (Finset.subset_univ _)]
      simp
    rw [h4, hc 0 1 (by decide), hc 2 3 (by decide), hc 0 3 (by decide), hc 1 2 (by decide),
      hc 0 2 (by decide), hc 1 3 (by decide)] at hdef
    unfold curResp_chan at hdef
    field_simp at hdef
    linear_combination hdef
  · intro hKpos
    have hE' : ∀ e ∈ curResp_cubeEdges, ¬ e.IsDiag := fun e h ↦ (hE e h).1
    have hp : curResp_cubePath₁.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      decide
    have hp' : curResp_cubePath₂.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      decide
    have hdisj : List.Disjoint curResp_cubePath₁.support curResp_cubePath₂.support := by
      intro x h1 h2
      simp only [curResp_cubePath₁, curResp_cubePath₂, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> revert h2 <;> decide
    obtain ⟨hlow, -⟩ := curResp_crossing_lower curResp_cubeEdges (fun _ ↦ K) hE' hJ
      curResp_cubeTerm hinj curResp_cubePath₁ curResp_cubePath₂ hp hp' hdisj
    have hZpos : ∀ E' : Finset (Sym2 (Fin 8)), 0 < currentSum E' (fun _ ↦ K) ∅ :=
      fun E' ↦ currentSum_empty_pos E' _ fun _ _ ↦ hK
    have hchan : 0 < curResp_chan curResp_cubeEdges (fun _ ↦ K) curResp_cubeTerm
        (curResp_split (curResp_cubeTerm 0) (curResp_cubeTerm 2) (curResp_cubeTerm 1)
          (curResp_cubeTerm 3)) := by
      refine lt_of_lt_of_le ?_ hlow
      simp only [List.map_const', List.prod_replicate]
      exact mul_pos (mul_pos (pow_pos hKpos _) (pow_pos hKpos _))
        (pow_pos (div_pos (hZpos _) (hZpos _)) 2)
    unfold curResp_chan at hchan
    exact (div_pos_iff_of_pos_right (by positivity)).1 hchan

end

end Ising3D
