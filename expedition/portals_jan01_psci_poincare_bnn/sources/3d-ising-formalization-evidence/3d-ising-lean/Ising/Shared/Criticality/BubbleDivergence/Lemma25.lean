import Ising.Shared.Criticality.BubbleDivergence.Lemma25Reduce
import Ising.Shared.Criticality.BubbleDivergence.Lemma25Cluster

/-!
# Bubble divergence, stage S7 (L5): the generic finite form of Lemma 2.5

In a reflection structure `BubbleRS Vs E θ L H` with constant coupling `β ≥ 0`, for `U ⊆ L`,
`o, x ∈ L` and `y ∈ L ∪ H`, with `S_U(n) = {z ∈ U : z ↮ H}`:

`E^∅[1[o ∈ S_U, x ∈ S_U, y ↔ H] ⟨σ_o σ_x⟩_{S_U}] ≤ (⟨σ_o σ_x⟩ - ⟨σ_o σ_{θ x}⟩) ⟨σ_y σ_{θ y}⟩`

(`bubble_lemma25`, Lemma 2.5 of Duminil-Copin–Panis; referee L5). It is proved here from the two
locked halves of the argument, `bubble_lemma25_reduce` (`BubbleLemma25Reduce.lean`) and
`bubble_lemma25_cluster` (`BubbleLemma25Cluster.lean`).
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V] {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
  {L H : Finset V}

/-- **Lemma 2.5** in generic finite form (referee L5): for `U ⊆ L`, `o, x ∈ L`, `y ∈ L ∪ H`,
`E^∅[1[o, x ∈ S_U, y ↔ H] ⟨σ_o σ_x⟩_{S_U}] ≤ (⟨σ_o σ_x⟩ - ⟨σ_o σ_{θ x}⟩) ⟨σ_y σ_{θ y}⟩`. -/
theorem bubble_lemma25 (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (U : Finset V)
    (hU : U ⊆ L) (o x y : V) (ho : o ∈ L) (hx : x ∈ L) (hy : y ∈ L ∪ H) :
    bubbleMean E (fun _ ↦ β) (bubbleLocalCorr E θ L H U β o x y) ≤
      (graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S x) -
          graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S (θ x))) *
        graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S y * spin S (θ y)) := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hZ := currentSum_empty_pos E (fun _ ↦ β) hJ
  have hoV := bubbleRS_left_subset hRS ho
  have hxV := bubbleRS_left_subset hRS hx
  have h1 := bubble_lemma25_reduce hRS β hβ U hU o x y ho hx hy
  have h2 : bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
      (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ ¬ bubbleConnH E θ L H n x ∧
        bubbleConnH E θ L H n y) ≤
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ bubbleConnH E θ L H n y) :=
    bubbleCurrentSum_mono E _ hJ _ fun n _ h ↦ ⟨h.1, h.2.2⟩
  have h3 := bubble_lemma25_cluster hRS β hβ o x y ho hx hy
  rw [SwitchingAux.gibbs_two Vs E _ hRS.valid hJ (bubbleRS_ne_image hRS ho hx) hoV
      (bubbleRS_map_verts hRS hxV),
    bubble_graphGibbs_pair Vs E _ hRS.valid hJ hoV hxV, ← sub_div, div_mul_eq_mul_div]
  exact h1.trans (div_le_div_of_nonneg_right (h2.trans h3) hZ.le)

end Ising3D
