import Ising.PaperII.Arithmetic.Supports.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2J: connected finite vertex sets

Tools for `appendices/A-finite-lattice.tex` of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`: the predicate `p2J_conn G A` ("the
graph induced on `A` is connected", Mathlib's `SimpleGraph.Connected` of `G.induce A`) in the
form used in the proofs.

* `p2J_conn_iff`: `A` is connected iff it is nonempty and any two of its points are joined by a
  chain of edges of `G` that stays in `A`;
* `p2J_not_conn_split`: a nonempty set that is not connected is the union of two nonempty
  disjoint parts joined by no edge (the decomposition `A = A₁ ⊔ A₂` in the proof of
  `lem:support`);
* `p2J_conn_image`, `p2J_conn_of_image`, `p2J_conn_image_iff`: connectedness is transported by
  maps that preserve (respectively reflect) adjacency on `A`;
* `p2J_conn_exists_adj`: in a connected set with two points every point has a neighbour.
-/

namespace Ising3D

variable {W : Type*}

/-- A finite vertex set is connected iff it is nonempty and any two of its points are joined by
a chain of edges all of whose vertices lie in the set. -/
theorem p2J_conn_iff (G : SimpleGraph W) (A : Finset W) :
    p2J_conn G A ↔ A.Nonempty ∧ ∀ u ∈ A, ∀ v ∈ A,
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u v := by
  rw [p2J_conn, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hpre, ⟨⟨a, ha⟩⟩⟩
    refine ⟨⟨a, ha⟩, fun u hu v hv ↦ ?_⟩
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hpre ⟨u, hu⟩ ⟨v, hv⟩)
    exact Relation.ReflTransGen.lift (r := (G.induce (A : Set W)).Adj)
      (p := fun a b ↦ G.Adj a b ∧ b ∈ A) Subtype.val (fun a b hab ↦ ⟨hab, b.2⟩) _ _ h
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨fun u v ↦ ?_, ⟨⟨a, ha⟩⟩⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u.1 w →
        ∃ hw : w ∈ (A : Set W),
          Relation.ReflTransGen (G.induce (A : Set W)).Adj u ⟨w, hw⟩ := by
      intro w hw
      induction hw with
      | refl => exact ⟨u.2, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨hb, ih⟩ := ih
        exact ⟨hbc.2, ih.tail hbc.1⟩
    obtain ⟨_, h2⟩ := key v.1 (h u.1 u.2 v.1 v.2)
    exact h2

/-- A connected set is not empty. -/
theorem p2J_conn_nonempty {G : SimpleGraph W} {A : Finset W} (h : p2J_conn G A) :
    A.Nonempty :=
  ((p2J_conn_iff G A).1 h).1

/-- A connected set has at least one point. -/
theorem p2J_conn_card_pos {G : SimpleGraph W} {A : Finset W} (h : p2J_conn G A) :
    1 ≤ A.card :=
  Finset.card_pos.2 (p2J_conn_nonempty h)

/-- A single vertex is connected. -/
theorem p2J_conn_singleton (G : SimpleGraph W) (v : W) : p2J_conn G {v} := by
  rw [p2J_conn_iff]
  refine ⟨Finset.singleton_nonempty v, fun u hu w hw ↦ ?_⟩
  rw [Finset.mem_singleton] at hu hw
  rw [hu, hw]

/-- **The decomposition in the proof of `lem:support`.** A nonempty set that is not connected is
`A₁ ⊔ A₂` with both parts nonempty and no edge joining them. -/
theorem p2J_not_conn_split [DecidableEq W] (G : SimpleGraph W) (A : Finset W)
    (hne : A.Nonempty) (hA : ¬p2J_conn G A) :
    ∃ T₁ T₂ : Finset W, T₁.Nonempty ∧ T₂.Nonempty ∧ Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = A ∧
      ∀ a ∈ T₁, ∀ b ∈ T₂, ¬G.Adj a b := by
  classical
  rw [p2J_conn_iff] at hA
  push Not at hA
  obtain ⟨u, hu, v, hv, huv⟩ := hA hne
  refine ⟨A.filter fun w ↦ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u w,
    A.filter fun w ↦ ¬Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u w,
    ⟨u, Finset.mem_filter.2 ⟨hu, Relation.ReflTransGen.refl⟩⟩,
    ⟨v, Finset.mem_filter.2 ⟨hv, huv⟩⟩, Finset.disjoint_filter_filter_not _ _ _,
    Finset.filter_union_filter_not_eq _ _, ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_filter] at ha hb
  exact hb.2 (ha.2.tail ⟨hab, hb.1⟩)

/-- The image of a connected set under a map that preserves adjacency on it is connected. -/
theorem p2J_conn_image {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    (G' : SimpleGraph W') (f : W → W') (A : Finset W)
    (hadj : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → G'.Adj (f u) (f v)) (hA : p2J_conn G A) :
    p2J_conn G' (A.image f) := by
  rw [p2J_conn_iff] at hA ⊢
  refine ⟨hA.1.image f, fun u' hu' v' hv' ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u w → w ∈ A ∧
      Relation.ReflTransGen (fun a b ↦ G'.Adj a b ∧ b ∈ A.image f) (f u) (f w) := by
    intro w hw
    induction hw with
    | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      exact ⟨hbc.2, ih.2.tail ⟨hadj _ ih.1 _ hbc.2 hbc.1, Finset.mem_image_of_mem f hbc.2⟩⟩
  exact (key v (hA.2 u hu v hv)).2

/-- If `f` is injective on `A` and reflects adjacency on `A`, and the image of `A` is connected,
then `A` is connected. -/
theorem p2J_conn_of_image {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    (G' : SimpleGraph W') (f : W → W') (A : Finset W) (hf : Set.InjOn f A)
    (hadj : ∀ u ∈ A, ∀ v ∈ A, G'.Adj (f u) (f v) → G.Adj u v)
    (hA : p2J_conn G' (A.image f)) : p2J_conn G A := by
  rw [p2J_conn_iff] at hA ⊢
  obtain ⟨⟨a', ha'⟩, hreach⟩ := hA
  obtain ⟨a, ha, -⟩ := Finset.mem_image.1 ha'
  refine ⟨⟨a, ha⟩, fun u hu v hv ↦ ?_⟩
  have key : ∀ w', Relation.ReflTransGen (fun a b ↦ G'.Adj a b ∧ b ∈ A.image f) (f u) w' →
      ∃ w ∈ A, f w = w' ∧ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) u w := by
    intro w' hw'
    induction hw' with
    | refl => exact ⟨u, hu, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨w, hw, rfl, ih⟩ := ih
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hbc.2
      exact ⟨c, hc, rfl, ih.tail ⟨hadj w hw c hc hbc.1, hc⟩⟩
  obtain ⟨w, hw, hwv, h⟩ := key (f v)
    (hreach (f u) (Finset.mem_image_of_mem f hu) (f v) (Finset.mem_image_of_mem f hv))
  rwa [hf hw hv hwv] at h

/-- Connectedness is invariant under a map that is injective on `A` and preserves and reflects
adjacency on `A`. -/
theorem p2J_conn_image_iff {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    (G' : SimpleGraph W') (f : W → W') (A : Finset W) (hf : Set.InjOn f A)
    (hadj : ∀ u ∈ A, ∀ v ∈ A, G'.Adj (f u) (f v) ↔ G.Adj u v) :
    p2J_conn G' (A.image f) ↔ p2J_conn G A :=
  ⟨p2J_conn_of_image G G' f A hf fun u hu v hv ↦ (hadj u hu v hv).1,
    p2J_conn_image G G' f A fun u hu v hv ↦ (hadj u hu v hv).2⟩

/-- In a connected set with two distinct points, every point has a neighbour in the set. -/
theorem p2J_conn_exists_adj {G : SimpleGraph W} {A : Finset W} (hA : p2J_conn G A) {u v : W}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) : ∃ w ∈ A, G.Adj u w := by
  rw [p2J_conn_iff] at hA
  rcases Relation.ReflTransGen.cases_head (hA.2 u hu v hv) with h | ⟨c, hc, -⟩
  · exact absurd h huv
  · exact ⟨c, hc.2, hc.1⟩

end Ising3D
