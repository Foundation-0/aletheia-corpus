import Ising.Shared.Pressure.Convergence.AnisoGasDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# Connected components of bond sets
-/

namespace Ising3D

/-- Membership in `sitesOf`: a site is met by `G` iff it is an endpoint of a bond of `G`. -/
theorem mem_sitesOf_iff (G : Finset Bond) (y : Site) :
    y ∈ sitesOf G ↔ ∃ b ∈ G, b.1 = y ∨ b.1 + unitVec b.2 = y := by
  simp only [sitesOf, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, hb, Or.inl h⟩
    · exact ⟨b, hb, Or.inr h⟩
  · rintro ⟨b, hb, h | h⟩
    · exact Or.inl ⟨b, hb, h⟩
    · exact Or.inr ⟨b, hb, h⟩

/-- Adjacency in `bondGraph E`: two sites are adjacent iff they are the endpoints of a bond. -/
theorem bondGraph_adj_iff (E : Finset Bond) (u v : Site) :
    (bondGraph E).Adj u v ↔
      ∃ b ∈ E, (b.1 = u ∧ b.1 + unitVec b.2 = v) ∨ (b.1 = v ∧ b.1 + unitVec b.2 = u) := by
  rw [bondGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨b, hb, h1, h2⟩ | ⟨b, hb, h1, h2⟩⟩
    · exact ⟨b, hb, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨b, hb, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨bond_fst_ne_snd b, Or.inl ⟨b, hb, rfl, rfl⟩⟩
    · exact ⟨(bond_fst_ne_snd b).symm, Or.inr ⟨b, hb, rfl, rfl⟩⟩

/-- The two endpoints of a bond of `E` are adjacent in `bondGraph E`. -/
theorem bondGraph_adj_of_mem {E : Finset Bond} {b : Bond} (hb : b ∈ E) :
    (bondGraph E).Adj b.1 (b.1 + unitVec b.2) :=
  (bondGraph_adj_iff E _ _).2 ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩

/-- `bondGraph` is monotone in the bond set. -/
theorem bondGraph_mono {E F : Finset Bond} (h : E ⊆ F) : bondGraph E ≤ bondGraph F := by
  intro u v huv
  obtain ⟨b, hb, hb'⟩ := (bondGraph_adj_iff E u v).1 huv
  exact (bondGraph_adj_iff F u v).2 ⟨b, h hb, hb'⟩

/-- A set of sites containing `x` and closed under adjacency contains every site reachable
from `x`. -/
theorem mem_of_reachable_of_adj_closed {G : SimpleGraph Site} {T : Set Site} {x y : Site}
    (hxy : G.Reachable x y) (hx : x ∈ T) (hT : ∀ u v, u ∈ T → G.Adj u v → v ∈ T) : y ∈ T := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (hT _ _ hx h)

/-- For a bond `b ∈ E` with endpoint `y`, the base point of `b` is reachable from `x` iff `y`
is. -/
theorem reachable_fst_iff_of_endpoint {E : Finset Bond} {b : Bond} (hb : b ∈ E) {x y : Site}
    (hy : b.1 = y ∨ b.1 + unitVec b.2 = y) :
    (bondGraph E).Reachable x b.1 ↔ (bondGraph E).Reachable x y := by
  rcases hy with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h.trans (bondGraph_adj_of_mem hb).reachable,
      fun h ↦ h.trans (bondGraph_adj_of_mem hb).reachable.symm⟩

/-- Membership in a component. -/
theorem mem_component_iff (E : Finset Bond) (x : Site) (b : Bond) :
    b ∈ component E x ↔ b ∈ E ∧ (bondGraph E).Reachable x b.1 := by
  classical
  simp [component]

/-- The component is a subset. -/
theorem component_subset (E : Finset Bond) (x : Site) : component E x ⊆ E := by
  intro b hb
  exact ((mem_component_iff E x b).1 hb).1

/-- The sites of the component of `x` are reachable from `x`. -/
theorem reachable_of_mem_sitesOf_component {E : Finset Bond} {x y : Site}
    (hy : y ∈ sitesOf (component E x)) : (bondGraph E).Reachable x y := by
  obtain ⟨b, hb, hby⟩ := (mem_sitesOf_iff _ y).1 hy
  obtain ⟨hbE, hr⟩ := (mem_component_iff E x b).1 hb
  exact (reachable_fst_iff_of_endpoint hbE hby).1 hr

/-- The sites of the component of `x` are the sites joined to `x`. -/
theorem mem_sitesOf_component_iff (E : Finset Bond) (x y : Site) (hx : x ∈ sitesOf E) :
    y ∈ sitesOf (component E x) ↔ (bondGraph E).Reachable x y := by
  refine ⟨reachable_of_mem_sitesOf_component, fun h ↦ ?_⟩
  have hyE : y ∈ sitesOf E := by
    refine mem_of_reachable_of_adj_closed (T := {z | z ∈ sitesOf E}) h hx ?_
    intro u v _ huv
    obtain ⟨b, hb, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (bondGraph_adj_iff E u v).1 huv
    · exact (mem_sitesOf_iff E v).2 ⟨b, hb, Or.inr h2⟩
    · exact (mem_sitesOf_iff E v).2 ⟨b, hb, Or.inl h1⟩
  obtain ⟨b, hb, hby⟩ := (mem_sitesOf_iff E y).1 hyE
  refine (mem_sitesOf_iff _ y).2 ⟨b, ?_, hby⟩
  exact (mem_component_iff E x b).2 ⟨hb, (reachable_fst_iff_of_endpoint hb hby).2 h⟩

open Classical in
/-- The degree of a site in the component of `x`. -/
theorem bondDegree_component (E : Finset Bond) (x y : Site) :
    bondDegree (component E x) y =
      if (bondGraph E).Reachable x y then bondDegree E y else 0 := by
  unfold bondDegree
  split_ifs with h
  · congr 1
    ext b
    simp only [Finset.mem_filter, mem_component_iff]
    constructor
    · rintro ⟨⟨hb, _⟩, hby⟩
      exact ⟨hb, hby⟩
    · rintro ⟨hb, hby⟩
      refine ⟨⟨hb, ?_⟩, hby⟩
      rcases hby with hby | hby
      · exact (reachable_fst_iff_of_endpoint hb (Or.inl hby)).2 h
      · exact (reachable_fst_iff_of_endpoint hb (Or.inr hby)).2 h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hby
    obtain ⟨hbE, hr⟩ := (mem_component_iff E x b).1 hb
    rcases hby with hby | hby
    · exact h ((reachable_fst_iff_of_endpoint hbE (Or.inl hby)).1 hr)
    · exact h ((reachable_fst_iff_of_endpoint hbE (Or.inr hby)).1 hr)

open Classical in
/-- The degree of a site in the complement of the component of `x`. -/
theorem bondDegree_sdiff_component (E : Finset Bond) (x y : Site) :
    bondDegree (E \ component E x) y =
      if (bondGraph E).Reachable x y then 0 else bondDegree E y := by
  unfold bondDegree
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hby
    rw [Finset.mem_sdiff, mem_component_iff] at hb
    rcases hby with hby | hby
    · exact hb.2 ⟨hb.1, (reachable_fst_iff_of_endpoint hb.1 (Or.inl hby)).2 h⟩
    · exact hb.2 ⟨hb.1, (reachable_fst_iff_of_endpoint hb.1 (Or.inr hby)).2 h⟩
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_component_iff]
    constructor
    · rintro ⟨⟨hb, _⟩, hby⟩
      exact ⟨hb, hby⟩
    · rintro ⟨hb, hby⟩
      refine ⟨⟨hb, fun hr ↦ h ?_⟩, hby⟩
      rcases hby with hby | hby
      · exact (reachable_fst_iff_of_endpoint hb (Or.inl hby)).1 hr.2
      · exact (reachable_fst_iff_of_endpoint hb (Or.inr hby)).1 hr.2

/-- A component of an even bond set is even. -/
theorem isEvenSet_component {E : Finset Bond} (hE : IsEvenSet E) (x : Site) :
    IsEvenSet (component E x) := by
  intro y
  rw [bondDegree_component]
  split_ifs
  · exact hE y
  · exact ⟨0, rfl⟩

/-- The complement of a component of an even bond set is even. -/
theorem isEvenSet_sdiff_component {E : Finset Bond} (hE : IsEvenSet E) (x : Site) :
    IsEvenSet (E \ component E x) := by
  intro y
  rw [bondDegree_sdiff_component]
  split_ifs
  · exact ⟨0, rfl⟩
  · exact hE y

/-- A component is connected through its own bonds. -/
theorem reachable_component (E : Finset Bond) (x y : Site)
    (hy : y ∈ sitesOf (component E x)) : (bondGraph (component E x)).Reachable x y := by
  refine mem_of_reachable_of_adj_closed (T := {z | (bondGraph (component E x)).Reachable x z})
    (reachable_of_mem_sitesOf_component hy) (SimpleGraph.Reachable.refl x) ?_
  intro u v hu huv
  have huE : (bondGraph E).Reachable x u := hu.mono (bondGraph_mono (component_subset E x))
  obtain ⟨b, hb, hbuv⟩ := (bondGraph_adj_iff E u v).1 huv
  have hbu : b.1 = u ∨ b.1 + unitVec b.2 = u := by
    rcases hbuv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hbC : b ∈ component E x :=
    (mem_component_iff E x b).2 ⟨hb, (reachable_fst_iff_of_endpoint hb hbu).2 huE⟩
  exact hu.trans ((bondGraph_adj_iff _ u v).2 ⟨b, hbC, hbuv⟩).reachable

/-- The complement of a component does not touch it. -/
theorem disjoint_sitesOf_sdiff_component (E : Finset Bond) (x : Site) :
    Disjoint (sitesOf (E \ component E x)) (sitesOf (component E x)) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  have hr := reachable_of_mem_sitesOf_component hy'
  obtain ⟨b, hb, hby⟩ := (mem_sitesOf_iff _ y).1 hy
  rw [Finset.mem_sdiff] at hb
  exact hb.2 ((mem_component_iff E x b).2 ⟨hb.1, (reachable_fst_iff_of_endpoint hb.1 hby).2 hr⟩)

/-- A connected bond set through `x` is the component of `x` in its union with any bond set
that does not touch it. -/
theorem component_union_eq {γ E' : Finset Bond} {x : Site} (hx : x ∈ sitesOf γ)
    (hconn : ∀ y ∈ sitesOf γ, (bondGraph γ).Reachable x y)
    (hdisj : Disjoint (sitesOf E') (sitesOf γ)) : component (γ ∪ E') x = γ := by
  have hmono : bondGraph γ ≤ bondGraph (γ ∪ E') := bondGraph_mono Finset.subset_union_left
  have hclosed : ∀ z, (bondGraph (γ ∪ E')).Reachable x z → z ∈ sitesOf γ := by
    intro z hz
    refine mem_of_reachable_of_adj_closed (T := {z | z ∈ sitesOf γ}) hz hx ?_
    intro u v hu huv
    obtain ⟨b, hb, hbuv⟩ := (bondGraph_adj_iff _ u v).1 huv
    have hbu : b.1 = u ∨ b.1 + unitVec b.2 = u := by
      rcases hbuv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hbv : b.1 = v ∨ b.1 + unitVec b.2 = v := by
      rcases hbuv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    rcases Finset.mem_union.1 hb with hbγ | hbE'
    · exact (mem_sitesOf_iff γ v).2 ⟨b, hbγ, hbv⟩
    · exact absurd hu (Finset.disjoint_left.1 hdisj ((mem_sitesOf_iff E' u).2 ⟨b, hbE', hbu⟩))
  ext b
  rw [mem_component_iff]
  constructor
  · rintro ⟨hb, hr⟩
    rcases Finset.mem_union.1 hb with hbγ | hbE'
    · exact hbγ
    · exact absurd (hclosed _ hr)
        (Finset.disjoint_left.1 hdisj ((mem_sitesOf_iff E' b.1).2 ⟨b, hbE', Or.inl rfl⟩))
  · intro hb
    refine ⟨Finset.mem_union_left _ hb, (hconn _ ?_).mono hmono⟩
    exact (mem_sitesOf_iff γ b.1).2 ⟨b, hb, Or.inl rfl⟩

end Ising3D
