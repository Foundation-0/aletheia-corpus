import Ising.Shared.Criticality.BubbleDivergence.FoldParity
import Ising.Shared.Criticality.BubbleDivergence.ReflSwitchFold
import Ising.Shared.Consequences.Correlations.Switching

/-!
# Bubble divergence, stages S5–S6 (L4): switching for reflected currents

In a reflection structure `BubbleRS Vs E θ L H` with constant coupling `β ≥ 0`:

* `bubble_reflected_switch` (Lemma 2.3 of Duminil-Copin–Panis; referee L4, locked):
  `Z^A[x ↔ H] = Z^{A Δ {x, θ x}}[x ↔ H]` for `A ⊆ L`, `x ∈ L`.
* Corollaries (referee L4c), proved here from `bubble_reflected_switch` and the fold-parity
  lemmas of `BubbleFoldParity.lean`: `bubble_connH_currentSum` (`Z^∅[x ↔ H] = Z^{x, θ x}`),
  `bubble_mean_connH` (Lemma 2.4: `P^∅[x ↔ H] = ⟨σ_x σ_{θ x}⟩`),
  `bubble_notConnH_currentSum` (`Z^{o Δ x}[o ↮ H] = Z^{o Δ x} - Z^{o, θ x}`) and the site-plane
  Messager–Miracle-Solé inequality `bubble_siteplane_mms` (`⟨σ_o σ_{θ x}⟩ ≤ ⟨σ_o σ_x⟩`).
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V] {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
  {L H : Finset V}

/-- **Switching for reflected currents** (Lemma 2.3; referee L4): for `A ⊆ L` and `x ∈ L`,
`Z^A[x ↔ H] = Z^{A Δ {x, θ x}}[x ↔ H]`. -/
theorem bubble_reflected_switch (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β)
    (A : Finset V) (hA : A ⊆ L) (x : V) (hx : x ∈ L) :
    bubbleCurrentSum E (fun _ ↦ β) (A : Set V) (fun n ↦ bubbleConnH E θ L H n x) =
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff (A : Set V) {x, θ x})
        (fun n ↦ bubbleConnH E θ L H n x) := by
  classical
  have h0 := bubbleReflSwitch_currentSum_eq_tsum hRS β hβ A hA ∅ (Set.empty_subset _) x
  have h1 := bubbleReflSwitch_currentSum_eq_tsum hRS β hβ A hA {x}
    (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hx)) x
  have e0 : symmDiff (A : Set V) (∅ ∪ θ '' ∅) = (A : Set V) := by
    rw [Set.image_empty, Set.union_empty]
    exact symmDiff_bot _
  have e1 : ({x} ∪ θ '' {x} : Set V) = {x, θ x} := by
    rw [Set.image_singleton]
    rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [h0, h1]
  refine tsum_congr fun m ↦ ?_
  refine if_ctx_congr Iff.rfl (fun hc ↦ ?_) fun _ ↦ rfl
  obtain ⟨-, -, h, hh, hr⟩ := hc
  have hhL : h ∉ L := fun hL ↦ Finset.disjoint_left.1 hRS.disjoint_plane hL hh
  rw [currentGraph_eq_indCurrent] at hr
  have hcard := bubble_card_filter_sources_left E _ L x h hx hhL hr
  congr 3
  refine (congrArg Finset.card ?_).trans (hcard.trans (congrArg Finset.card ?_))
  · ext K
    simp only [Finset.mem_filter, Set.mem_empty_iff_false, iff_false]
  · ext K
    simp only [Finset.mem_filter, Set.mem_singleton_iff]

/-- `Z^∅[x ↔ H] = Z^{x, θ x}` (referee L4c(i)). -/
theorem bubble_connH_currentSum (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (x : V)
    (hx : x ∈ L) :
    bubbleCurrentSum E (fun _ ↦ β) ∅ (fun n ↦ bubbleConnH E θ L H n x) =
      currentSum E (fun _ ↦ β) {x, θ x} := by
  have h := bubble_reflected_switch hRS β hβ ∅ (Finset.empty_subset L) x hx
  rw [Finset.coe_empty] at h
  have h0 : symmDiff (∅ : Set V) {x, θ x} = {x, θ x} := bot_symmDiff _
  rw [h, h0, ← bubbleCurrentSum_true]
  exact bubbleCurrentSum_congr E _ _ fun n hn ↦
    iff_of_true (bubble_fold_parity_cross hRS n x x hx hx hn).1 trivial

/-- **Lemma 2.4** in its exact form (referee L4c(i)): the probability, under the sourceless
current measure, that `x ∈ L` is connected to the plane is `⟨σ_x σ_{θ x}⟩`. -/
theorem bubble_mean_connH (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (x : V)
    (hx : x ∈ L) :
    bubbleMean E (fun _ ↦ β) (Set.indicator {n : E → ℕ | bubbleConnH E θ L H n x} fun _ ↦ 1) =
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S x * spin S (θ x)) := by
  rw [bubbleMean_indicator, bubble_connH_currentSum hRS β hβ x hx,
    SwitchingAux.gibbs_two Vs E _ hRS.valid (fun _ _ ↦ hβ) (bubbleRS_ne_image hRS hx hx)
      (bubbleRS_left_subset hRS hx) (bubbleRS_map_verts hRS (bubbleRS_left_subset hRS hx))]

/-- `Z^{o Δ x}[o ↮ H] = Z^{o Δ x} - Z^{o, θ x}` (referee L4c(ii)). -/
theorem bubble_notConnH_currentSum (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (o x : V)
    (ho : o ∈ L) (hx : x ∈ L) :
    bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ ¬ bubbleConnH E θ L H n o) =
      currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x}) -
        currentSum E (fun _ ↦ β) {o, θ x} := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hsub : symmDiff ({o} : Finset V) {x} ⊆ L := by
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [Finset.mem_singleton.1 h]
    · rwa [Finset.mem_singleton.1 h]
  have hsw := bubble_reflected_switch hRS β hβ (symmDiff ({o} : Finset V) {x}) hsub x hx
  rw [Finset.coe_symmDiff, Finset.coe_singleton, Finset.coe_singleton] at hsw
  have hxθ : x ≠ θ x := bubbleRS_ne_image hRS hx hx
  have hoθ : o ≠ θ x := bubbleRS_ne_image hRS ho hx
  have hset : symmDiff (symmDiff ({o} : Set V) {x}) {x, θ x} = {o, θ x} := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    by_cases h1 : v = o <;> by_cases h2 : v = x <;> by_cases h3 : v = θ x <;>
      simp_all
  rw [hset] at hsw
  have hcross : bubbleCurrentSum E (fun _ ↦ β) {o, θ x} (fun n ↦ bubbleConnH E θ L H n x) =
      currentSum E (fun _ ↦ β) {o, θ x} := by
    rw [← bubbleCurrentSum_true]
    exact bubbleCurrentSum_congr E _ _ fun n hn ↦
      iff_of_true (bubble_fold_parity_cross hRS n o x ho hx hn).2 trivial
  have hsame : bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
      (fun n ↦ ¬ bubbleConnH E θ L H n o) =
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ ¬ bubbleConnH E θ L H n x) :=
    bubbleCurrentSum_congr E _ _ fun n hn ↦
      not_congr (bubble_fold_parity_same hRS n o x ho hx hn).1
  have hadd := bubbleCurrentSum_add_not E (fun _ ↦ β) hJ (symmDiff ({o} : Set V) {x})
    (fun n ↦ bubbleConnH E θ L H n x)
  rw [hsame, ← hadd, hsw, hcross]
  ring

/-- **Site-plane Messager–Miracle-Solé inequality** (referee L4c(ii)): for `o, x ∈ L`,
`⟨σ_o σ_{θ x}⟩ ≤ ⟨σ_o σ_x⟩`. -/
theorem bubble_siteplane_mms (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (o x : V)
    (ho : o ∈ L) (hx : x ∈ L) :
    graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S (θ x)) ≤
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S x) := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hoV := bubbleRS_left_subset hRS ho
  have hxV := bubbleRS_left_subset hRS hx
  rw [SwitchingAux.gibbs_two Vs E _ hRS.valid hJ (bubbleRS_ne_image hRS ho hx) hoV
      (bubbleRS_map_verts hRS hxV),
    bubble_graphGibbs_pair Vs E _ hRS.valid hJ hoV hxV,
    div_le_div_iff_of_pos_right (currentSum_empty_pos E _ hJ), ← sub_nonneg,
    ← bubble_notConnH_currentSum hRS β hβ o x ho hx]
  exact bubbleCurrentSum_nonneg E _ hJ _ _

end Ising3D
