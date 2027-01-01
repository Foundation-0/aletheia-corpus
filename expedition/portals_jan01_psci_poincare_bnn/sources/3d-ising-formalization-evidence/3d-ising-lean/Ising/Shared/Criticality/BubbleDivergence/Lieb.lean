import Ising.Shared.Criticality.BubbleDivergence.Split
import Ising.Shared.Criticality.BubbleDivergence.LiebAux

/-!
# Bubble divergence, stage S3 (L2): Lieb's inequality on a finite graph

Locked statement of this stage (to be proved): `bubble_lieb`, the Lieb improvement of Simon's
inequality. For a vertex set `S ∋ o` and a vertex `z ∉ S` of a finite ferromagnetic graph,
`⟨σ_o σ_z⟩ ≤ β Σ_{u ∈ S} Σ_{v ∉ S, uv ∈ E} ⟨σ_o σ_u⟩_S ⟨σ_v σ_z⟩`,
where `⟨·⟩_S` is the Ising model on `S` with the bonds of `E` inside `S`.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- **Lieb's inequality** (referee L2) on a finite graph with constant coupling `β ≥ 0`: for
`o ∈ S ⊆ Vs` and `z ∈ Vs \ S`,
`⟨σ_o σ_z⟩_{Vs} ≤ β Σ_{u ∈ S} Σ_{v ∈ Vs \ S, uv ∈ E} ⟨σ_o σ_u⟩_S ⟨σ_v σ_z⟩_{Vs}`. -/
theorem bubble_lieb (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (β : ℝ) (hβ : 0 ≤ β) (S : Finset V)
    (hS : S ⊆ Vs) (o z : V) (ho : o ∈ S) (hz : z ∈ Vs) (hzS : z ∉ S) :
    graphGibbs Vs E (fun _ ↦ β) (fun T ↦ spin T o * spin T z) ≤
      β * ∑ u ∈ S, ∑ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E),
        graphGibbs S (bubbleInduced E S) (fun _ ↦ β) (fun T ↦ spin T o * spin T u) *
          graphGibbs Vs E (fun _ ↦ β) (fun T ↦ spin T v * spin T z) := by
  have hJ : ∀ e ∈ E, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hE₁ := bubbleInduced_valid (fun e he ↦ (hE e he).1) S
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hZ := currentSum_empty_pos E (fun _ ↦ β) hJ
  have hZ₁ := currentSum_empty_pos (bubbleInduced E S) (fun _ ↦ β) hJ₁
  -- the inequality for current sums (`BubbleLiebAux.lean`)
  have key := bubbleLieb_currentSum_le Vs E hE β hβ S o z ho hzS
  -- correlations as ratios of current sums
  have hterm : ∀ u ∈ S, ∀ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E),
      graphGibbs S (bubbleInduced E S) (fun _ ↦ β) (fun T ↦ spin T o * spin T u) *
          graphGibbs Vs E (fun _ ↦ β) (fun T ↦ spin T v * spin T z) =
        currentSum (bubbleInduced E S) (fun _ ↦ β) (symmDiff ({o} : Set V) {u}) *
          currentSum E (fun _ ↦ β) (symmDiff ({v} : Set V) {z}) /
            (currentSum (bubbleInduced E S) (fun _ ↦ β) ∅ * currentSum E (fun _ ↦ β) ∅) := by
    intro u hu v hv
    have hvV : v ∈ Vs := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1
    rw [bubble_graphGibbs_pair S (bubbleInduced E S) _ hE₁ hJ₁ ho hu,
      bubble_graphGibbs_pair Vs E _ hE hJ hvV hz, div_mul_div_comm]
  rw [bubble_graphGibbs_pair Vs E _ hE hJ (hS ho) hz,
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv]
  simp only [← Finset.sum_div]
  rw [← mul_div_assoc, div_le_div_iff₀ hZ (mul_pos hZ₁ hZ)]
  calc currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z}) *
        (currentSum (bubbleInduced E S) (fun _ ↦ β) ∅ * currentSum E (fun _ ↦ β) ∅) =
      currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z}) *
        currentSum (bubbleInduced E S) (fun _ ↦ β) ∅ * currentSum E (fun _ ↦ β) ∅ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key hZ.le

end Ising3D
