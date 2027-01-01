import Ising.Shared.Criticality.BubbleDivergence.Split

/-!
# Bubble divergence, stage S5 (L4b): the fold-parity lemma

In a reflection structure `BubbleRS Vs E θ L H` (locked statements, to be proved; the paper uses
them silently in Lemma 2.4 and in (2.26), (2.27)):

* `bubble_fold_parity_cross`: a current with sources `{a, θ b}`, `a, b ∈ L`, connects both `a`
  and `b` to the plane `H` in the fold graph;
* `bubble_fold_parity_same`: for a current with sources `{a} Δ {b}`, `a, b ∈ L`, the point `a`
  is connected to the plane iff `b` is, and if they are not, `a` and `b` are connected in the
  fold graph.

Both follow from the handshake lemma `bubble_even_card_sources_closed` applied to the fold
cluster of a point (which is closed under the bonds carrying current when it does not meet `H`)
or to its mirror image.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V] {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
  {L H : Finset V}

/-- A bond of the fold graph is a bond of the graph. -/
theorem bubble_fold_adj_mem (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {u v : V}
    (h : (bubbleFoldGraph E θ L n).Adj u v) : s(u, v) ∈ E := by
  unfold bubbleFoldGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨_, hp | hp⟩, _⟩ := h
  · exact mem_of_bubbleVal_pos E n hp
  · have h1 := hRS.map_mem _ (mem_of_bubbleVal_pos E n hp)
    rwa [Sym2.map_mk, Sym2.map_mk, hRS.invol u, hRS.invol v] at h1

/-- A fold neighbour of a point of the left part lies in the left part or in the plane. -/
theorem bubble_fold_adj_left_or_plane (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {u v : V}
    (hu : u ∈ L) (h : (bubbleFoldGraph E θ L n).Adj u v) : v ∈ L ∨ v ∈ H := by
  have he := bubble_fold_adj_mem hRS n h
  have hv := (hRS.valid _ he).2 v (Sym2.mem_mk_right u v)
  have hvL := hRS.no_cross _ he u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v) hu
  rw [hRS.verts] at hv
  rcases Finset.mem_union.1 hv with hv | hv
  · exact Finset.mem_union.1 hv
  · exact absurd hv hvL

/-- The fold cluster of a point `a` of the left part which is not connected to the plane lies
in the left part. -/
theorem bubble_fold_reach_left (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {a v : V} (ha : a ∈ L)
    (hna : ¬ bubbleConnH E θ L H n a) (h : (bubbleFoldGraph E θ L n).Reachable a v) : v ∈ L := by
  obtain ⟨p⟩ := h
  suffices hs : ∀ u w (q : (bubbleFoldGraph E θ L n).Walk u w), u ∈ L →
      (bubbleFoldGraph E θ L n).Reachable a u → w ∈ L from
    hs a v p ha (SimpleGraph.Reachable.refl a)
  intro u w q
  induction q with
  | nil => exact fun hu _ ↦ hu
  | cons hadj q ih =>
    intro hu hr
    have hr' := hr.trans hadj.reachable
    refine ih ?_ hr'
    rcases bubble_fold_adj_left_or_plane hRS n hu hadj with h | h
    · exact h
    · exact absurd ⟨_, h, hr'⟩ hna

/-- The fold cluster `W` (inside the left part) of a point `a ∈ L` which is not connected to
the plane is closed under the bonds carrying current. -/
theorem bubble_fold_cluster_closed (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {a : V}
    (ha : a ∈ L) (hna : ¬ bubbleConnH E θ L H n a) (W : Finset V)
    (hW : ∀ v, v ∈ W ↔ v ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable a v) :
    ∀ e : E, 0 < n e → ∀ u ∈ (e : Sym2 V), ∀ v ∈ (e : Sym2 V), u ∈ W → v ∈ W := by
  intro e hpos u hu v hv huW
  by_cases huv : u = v
  · exact huv ▸ huW
  have he : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
  obtain ⟨huL, hr⟩ := (hW u).1 huW
  have hadj : (bubbleFoldGraph E θ L n).Adj u v := by
    unfold bubbleFoldGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨⟨u, Sym2.mem_mk_left u v, huL⟩, Or.inl ?_⟩, huv⟩
    rw [← he, bubbleVal_coe]
    exact hpos
  have hr' := hr.trans hadj.reachable
  exact (hW v).2 ⟨bubble_fold_reach_left hRS n ha hna hr', hr'⟩

/-- The mirror image of the fold cluster `W` (inside the left part) of a point `a ∈ L` which is
not connected to the plane is closed under the bonds carrying current. -/
theorem bubble_fold_cluster_image_closed (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {a : V}
    (ha : a ∈ L) (hna : ¬ bubbleConnH E θ L H n a) (W : Finset V)
    (hW : ∀ v, v ∈ W ↔ v ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable a v) :
    ∀ e : E, 0 < n e → ∀ u ∈ (e : Sym2 V), ∀ v ∈ (e : Sym2 V), u ∈ W.image θ →
      v ∈ W.image θ := by
  intro e hpos u hu v hv huW
  by_cases huv : u = v
  · exact huv ▸ huW
  have he : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
  obtain ⟨t, htW, rfl⟩ := Finset.mem_image.1 huW
  obtain ⟨htL, hr⟩ := (hW t).1 htW
  have hadj : (bubbleFoldGraph E θ L n).Adj t (θ v) := by
    unfold bubbleFoldGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨⟨t, Sym2.mem_mk_left _ _, htL⟩, Or.inr ?_⟩, fun h ↦ huv ?_⟩
    · rw [Sym2.map_mk, hRS.invol v, ← he, bubbleVal_coe]
      exact hpos
    · rw [h, hRS.invol v]
  have hr' := hr.trans hadj.reachable
  exact Finset.mem_image.2
    ⟨θ v, (hW _).2 ⟨bubble_fold_reach_left hRS n ha hna hr', hr'⟩, hRS.invol v⟩

omit [DecidableEq V] in
/-- A finite set containing exactly one point with the property `p` contains an odd number of
points with the property `p`. -/
theorem bubble_fold_not_even_card (W : Finset V) (p : V → Prop) [DecidablePred p] {x : V}
    (hx : x ∈ W) (hpx : p x) (huniq : ∀ v ∈ W, p v → v = x) : ¬ Even (W.filter p).card := by
  rw [Finset.card_eq_one.2 ⟨x, ?_⟩]
  · exact Nat.not_even_one
  · ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq v h.1 h.2, fun h ↦ h ▸ ⟨hx, hpx⟩⟩

/-- **Fold parity, crossing sources** (referee L4b(a)): a current with sources `{a, θ b}`,
`a, b ∈ L`, connects both `a` and `b` to the plane in the fold graph. -/
theorem bubble_fold_parity_cross (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) (a b : V)
    (ha : a ∈ L) (hb : b ∈ L) (hn : currentSources E n = {a, θ b}) :
    bubbleConnH E θ L H n a ∧ bubbleConnH E θ L H n b := by
  classical
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hRS.valid e he).1
  constructor
  · by_contra hna
    let W := L.filter fun v ↦ (bubbleFoldGraph E θ L n).Reachable a v
    have hW : ∀ v, v ∈ W ↔ v ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable a v :=
      fun v ↦ Finset.mem_filter
    refine bubble_fold_not_even_card W (· ∈ currentSources E n)
      ((hW a).2 ⟨ha, SimpleGraph.Reachable.refl a⟩) ?_ ?_
      (bubble_even_card_sources_closed E hE n W (bubble_fold_cluster_closed hRS n ha hna W hW))
    · rw [hn]
      exact Set.mem_insert a _
    · intro v hv hs
      rw [hn] at hs
      rcases hs with hs | hs
      · exact hs
      · exact absurd (Set.mem_singleton_iff.1 hs) (bubbleRS_ne_image hRS ((hW v).1 hv).1 hb)
  · by_contra hnb
    let W := L.filter fun v ↦ (bubbleFoldGraph E θ L n).Reachable b v
    have hW : ∀ v, v ∈ W ↔ v ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable b v :=
      fun v ↦ Finset.mem_filter
    refine bubble_fold_not_even_card (W.image θ) (· ∈ currentSources E n)
      (Finset.mem_image_of_mem θ ((hW b).2 ⟨hb, SimpleGraph.Reachable.refl b⟩)) ?_ ?_
      (bubble_even_card_sources_closed E hE n _
        (bubble_fold_cluster_image_closed hRS n hb hnb W hW))
    · rw [hn]
      exact Set.mem_insert_of_mem _ rfl
    · intro v hv hs
      rw [hn] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
      rcases hs with hs | hs
      · exact absurd hs.symm (bubbleRS_ne_image hRS ha ((hW t).1 ht).1)
      · exact hs

/-- For a current with sources `{a} Δ {b}`, a point `a ∈ L` which is not connected to the plane
is connected to `b` in the fold graph. -/
theorem bubble_fold_reach_of_not_connH (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {a b : V}
    (ha : a ∈ L) (hn : currentSources E n = symmDiff ({a} : Set V) {b})
    (hna : ¬ bubbleConnH E θ L H n a) : (bubbleFoldGraph E θ L n).Reachable a b := by
  classical
  by_contra hab
  have hne : a ≠ b := fun h ↦ hab (h ▸ SimpleGraph.Reachable.refl a)
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hRS.valid e he).1
  let W := L.filter fun v ↦ (bubbleFoldGraph E θ L n).Reachable a v
  have hW : ∀ v, v ∈ W ↔ v ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable a v :=
    fun v ↦ Finset.mem_filter
  refine bubble_fold_not_even_card W (· ∈ currentSources E n)
    ((hW a).2 ⟨ha, SimpleGraph.Reachable.refl a⟩) ?_ ?_
    (bubble_even_card_sources_closed E hE n W (bubble_fold_cluster_closed hRS n ha hna W hW))
  · rw [hn, Set.mem_symmDiff]
    exact Or.inl ⟨rfl, hne⟩
  · intro v hv hs
    rw [hn, Set.mem_symmDiff] at hs
    rcases hs with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact hs
    · exact absurd (Set.mem_singleton_iff.1 hs ▸ ((hW v).1 hv).2) hab

/-- **Fold parity, sources on the left** (referee L4b(b)): for a current with sources
`{a} Δ {b}`, `a, b ∈ L`, the point `a` is connected to the plane iff `b` is; if they are not,
then `a` and `b` are connected in the fold graph. -/
theorem bubble_fold_parity_same (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) (a b : V)
    (ha : a ∈ L) (hb : b ∈ L) (hn : currentSources E n = symmDiff ({a} : Set V) {b}) :
    (bubbleConnH E θ L H n a ↔ bubbleConnH E θ L H n b) ∧
      (¬ bubbleConnH E θ L H n a → (bubbleFoldGraph E θ L n).Reachable a b) := by
  have hn' : currentSources E n = symmDiff ({b} : Set V) {a} := by rw [hn, symmDiff_comm]
  have hconn : ∀ u v : V, (bubbleFoldGraph E θ L n).Reachable u v →
      bubbleConnH E θ L H n v → bubbleConnH E θ L H n u := by
    rintro u v hr ⟨h, hH, hr'⟩
    exact ⟨h, hH, hr.trans hr'⟩
  refine ⟨⟨fun hca ↦ ?_, fun hcb ↦ ?_⟩, bubble_fold_reach_of_not_connH hRS n ha hn⟩
  · by_contra hnb
    exact hnb (hconn b a (bubble_fold_reach_of_not_connH hRS n hb hn' hnb) hca)
  · by_contra hna
    exact hna (hconn a b (bubble_fold_reach_of_not_connH hRS n ha hn hna) hcb)

end Ising3D
