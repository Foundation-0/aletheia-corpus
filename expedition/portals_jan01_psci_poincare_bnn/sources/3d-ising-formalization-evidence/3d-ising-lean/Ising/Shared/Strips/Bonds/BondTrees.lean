import Ising.Shared.Strips.Bonds.BondComponents
import Ising.Shared.Strips.Bonds.BondEigen

/-!
# Bond sets connecting a set of sites, forests and all-odd spanning trees

Graph-theoretic input of the strip normal form, in the language of `bondGraph`:

* `bondConnects J S`: any two sites of `S` are joined by a path of bonds of `J`;
* `bondAcyclic J`: `J` is a forest, i.e. it has no non-empty even sub-bond-set;
* `IsOddSpanTree J S`: `J` is a spanning tree of `S` all of whose sites have odd degree.

A bond set connecting `S` has at least `|S| - 1` bonds; in the case of equality it is a tree on
the vertex set `S`. A bond set that does not connect `S` leaves a cut separating two sites of
`S`.
-/

open Finset

namespace Ising3D

/-- `J` connects `S`: any two sites of `S` are joined by a path of bonds of `J`. -/
def bondConnects (J : Finset Bond) (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (bondGraph J).Reachable x y

/-- `J` is a forest: its only even sub-bond-set is the empty one (no cycles). -/
def bondAcyclic (J : Finset Bond) : Prop :=
  ∀ B ⊆ J, oddSites B = ∅ → B = ∅

/-- `J` is an all-odd spanning tree of `S`: it connects `S`, has `|S| - 1` bonds, and its set
of odd sites is `S`. (Then `J` is a tree with vertex set exactly `S`, see
`sitesOf_eq_of_isOddSpanTree` and `bondAcyclic_of_isOddSpanTree`.) -/
def IsOddSpanTree (J : Finset Bond) (S : Finset Site) : Prop :=
  bondConnects J S ∧ J.card + 1 = S.card ∧ oddSites J = S

/-- Connecting is monotone in the bond set. -/
theorem bondConnects_mono {J J' : Finset Bond} (h : J ⊆ J') {S : Finset Site}
    (hJ : bondConnects J S) : bondConnects J' S :=
  fun x hx y hy ↦ (hJ x hx y hy).mono (bondGraph_mono h)

/-- Connecting is antitone in the set of sites. -/
theorem bondConnects_subset {J : Finset Bond} {S S' : Finset Site} (h : S' ⊆ S)
    (hJ : bondConnects J S) : bondConnects J S' :=
  fun x hx y hy ↦ hJ x (h hx) y (h hy)

/-- A sub-bond-set of a forest is a forest. -/
theorem bondAcyclic_mono {J J' : Finset Bond} (h : J ⊆ J') (hJ' : bondAcyclic J') :
    bondAcyclic J :=
  fun B hB hodd ↦ hJ' B (hB.trans h) hodd

/-- A non-empty forest has an odd site. -/
theorem oddSites_ne_empty_of_bondAcyclic {J : Finset Bond} (hJ : bondAcyclic J) (hne : J ≠ ∅) :
    oddSites J ≠ ∅ :=
  fun h ↦ hne (hJ J (Finset.Subset.refl J) h)

/-- A site reachable from `x` through the bonds of `J` is `x` or a site of `J`. -/
theorem reachable_eq_or_mem_sitesOf {J : Finset Bond} {x y : Site}
    (h : (bondGraph J).Reachable x y) : y = x ∨ y ∈ sitesOf J := by
  refine mem_of_reachable_of_adj_closed (T := {z | z = x ∨ z ∈ sitesOf J}) h (Or.inl rfl) ?_
  intro u v _ huv
  right
  obtain ⟨b, hb, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (bondGraph_adj_iff J u v).1 huv
  · exact (mem_sitesOf_iff J v).2 ⟨b, hb, Or.inr h2⟩
  · exact (mem_sitesOf_iff J v).2 ⟨b, hb, Or.inl h1⟩

/-- The edges of `bondGraph J` are the images of the bonds of `J`. -/
theorem edgeSet_bondGraph_subset_image (J : Finset Bond) :
    (bondGraph J).edgeSet ⊆ (fun b : Bond ↦ s(b.1, b.1 + unitVec b.2)) '' (J : Set Bond) := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (bondGraph_adj_iff J u v).1 he
    · exact ⟨b, hb, show s(b.1, b.1 + unitVec b.2) = s(u, v) by rw [h2, h1]⟩
    · exact ⟨b, hb, show s(b.1, b.1 + unitVec b.2) = s(u, v) by rw [h2, h1, Sym2.eq_swap]⟩

/-- `bondGraph J` has at most `|J|` edges. -/
theorem card_edgeSet_bondGraph_le (J : Finset Bond) :
    Nat.card (bondGraph J).edgeSet ≤ J.card := by
  have hfin : ((fun b : Bond ↦ s(b.1, b.1 + unitVec b.2)) '' (J : Set Bond)).Finite :=
    J.finite_toSet.image _
  calc Nat.card (bondGraph J).edgeSet
      ≤ Nat.card ((fun b : Bond ↦ s(b.1, b.1 + unitVec b.2)) '' (J : Set Bond)) :=
        Nat.card_mono hfin (edgeSet_bondGraph_subset_image J)
    _ ≤ Nat.card (J : Set Bond) := Nat.card_image_le J.finite_toSet
    _ = J.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset J)

/-- A bond set that connects `S` has at least `|S| - 1` bonds. -/
theorem card_le_of_bondConnects {J : Finset Bond} {S : Finset Site} (h : bondConnects J S) :
    S.card ≤ J.card + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  set C := (bondGraph J).connectedComponentMk x
  have hmem : ∀ y, y ∈ C ↔ (bondGraph J).Reachable x y := fun y ↦ by
    show y ∈ C.supp ↔ _
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  have hV := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have : Finite (bondGraph J).edgeSet :=
    ((J.finite_toSet.image _).subset (edgeSet_bondGraph_subset_image J)).to_subtype
  have hE : Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card (bondGraph J).edgeSet :=
    Nat.card_le_card_of_injective _
      (SimpleGraph.Hom.mapEdgeSet.injective C.toSimpleGraph_hom Subtype.val_injective)
  set T := (insert x (sitesOf J)).filter fun y ↦ (bondGraph J).Reachable x y
  have hT : Nat.card C = T.card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    rw [hmem, Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun hy ↦ ⟨reachable_eq_or_mem_sitesOf hy, hy⟩, And.right⟩
  have hST : S ⊆ T := fun y hy ↦
    Finset.mem_filter.2 ⟨Finset.mem_insert.2 (reachable_eq_or_mem_sitesOf (h x hx y hy)),
      h x hx y hy⟩
  have := Finset.card_le_card hST
  have := card_edgeSet_bondGraph_le J
  omega

/-- If the base point of `b` is not reachable from `x` through `J`, the sites reachable from `x`
through `J` are reachable through `J.erase b`. -/
theorem reachable_erase_of_not_reachable {J : Finset Bond} {b : Bond} {x y : Site}
    (hb : ¬ (bondGraph J).Reachable x b.1) (h : (bondGraph J).Reachable x y) :
    (bondGraph (J.erase b)).Reachable x y := by
  refine mem_of_reachable_of_adj_closed (T := {z | (bondGraph (J.erase b)).Reachable x z}) h
    (SimpleGraph.Reachable.refl x) ?_
  intro u v hu huv
  obtain ⟨b', hb', hb'uv⟩ := (bondGraph_adj_iff J u v).1 huv
  have hne : b' ≠ b := by
    rintro rfl
    have hbu : b'.1 = u ∨ b'.1 + unitVec b'.2 = u := by
      rcases hb'uv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    exact hb ((reachable_fst_iff_of_endpoint hb' hbu).2
      (hu.mono (bondGraph_mono (Finset.erase_subset _ J))))
  exact SimpleGraph.Reachable.trans hu
    ((bondGraph_adj_iff _ u v).2 ⟨b', Finset.mem_erase.2 ⟨hne, hb'⟩, hb'uv⟩).reachable

/-- If the two ends of `b` are joined through `J.erase b`, removing `b` from `J` does not change
reachability. -/
theorem reachable_erase_of_reachable {J : Finset Bond} {b : Bond} {x y : Site}
    (hb : (bondGraph (J.erase b)).Reachable b.1 (b.1 + unitVec b.2))
    (h : (bondGraph J).Reachable x y) : (bondGraph (J.erase b)).Reachable x y := by
  refine mem_of_reachable_of_adj_closed (T := {z | (bondGraph (J.erase b)).Reachable x z}) h
    (SimpleGraph.Reachable.refl x) ?_
  intro u v hu huv
  obtain ⟨b', hb', hb'uv⟩ := (bondGraph_adj_iff J u v).1 huv
  by_cases hne : b' = b
  · subst hne
    rcases hb'uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SimpleGraph.Reachable.trans hu hb
    · exact SimpleGraph.Reachable.trans hu hb.symm
  · exact SimpleGraph.Reachable.trans hu
      ((bondGraph_adj_iff _ u v).2 ⟨b', Finset.mem_erase.2 ⟨hne, hb'⟩, hb'uv⟩).reachable

/-- A bond set with `|S| - 1` bonds that connects `S` has all its sites in `S`. -/
theorem sitesOf_subset_of_bondConnects {J : Finset Bond} {S : Finset Site}
    (h : bondConnects J S) (hcard : J.card + 1 = S.card) : sitesOf J ⊆ S := by
  intro y hy
  by_contra hyS
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp at hcard
  obtain ⟨b, hb, hby⟩ := (mem_sitesOf_iff J y).1 hy
  by_cases hxy : (bondGraph J).Reachable x y
  · have key : ∀ z, z = y ∨ z ∈ S → (bondGraph J).Reachable x z := fun z hz ↦ by
      rcases hz with rfl | hz
      · exact hxy
      · exact h x hx z hz
    have hc : bondConnects J (insert y S) := fun s hs t ht ↦
      (key s (Finset.mem_insert.1 hs)).symm.trans (key t (Finset.mem_insert.1 ht))
    have := card_le_of_bondConnects hc
    rw [Finset.card_insert_of_notMem hyS] at this
    omega
  · have hnb : ¬ (bondGraph J).Reachable x b.1 := fun hr ↦
      hxy ((reachable_fst_iff_of_endpoint hb hby).1 hr)
    have hc : bondConnects (J.erase b) S := fun s hs t ht ↦
      (reachable_erase_of_not_reachable hnb (h x hx s hs)).symm.trans
        (reachable_erase_of_not_reachable hnb (h x hx t ht))
    have := card_le_of_bondConnects hc
    rw [Finset.card_erase_of_mem hb] at this
    have : 0 < J.card := Finset.card_pos.2 ⟨b, hb⟩
    omega

/-- The handshake lemma: a bond set has an even number of odd sites. -/
theorem card_oddSites_even (E : Finset Bond) : Even (oddSites E).card := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [oddSites_empty]; exact ⟨0, rfl⟩
  | insert b E hb ih =>
    rw [oddSites_insert E b hb, Finset.symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 := Finset.card_sdiff_add_card_inter (oddSites E) {b.1, b.1 + unitVec b.2}
    have h2 := Finset.card_sdiff_add_card_inter {b.1, b.1 + unitVec b.2} (oddSites E)
    rw [Finset.card_pair (bond_fst_ne_snd b), Finset.inter_comm] at h2
    rw [Nat.even_iff] at ih ⊢
    omega

/-- In an even bond set, the two ends of a bond `b` are joined by the other bonds. -/
theorem reachable_erase_of_oddSites_eq_empty {B : Finset Bond} {b : Bond} (hb : b ∈ B)
    (hodd : oddSites B = ∅) : (bondGraph (B.erase b)).Reachable b.1 (b.1 + unitVec b.2) := by
  classical
  by_contra hnr
  have hE : oddSites (B.erase b) = {b.1, b.1 + unitVec b.2} := by
    have := oddSites_insert (B.erase b) b (Finset.notMem_erase b B)
    rw [Finset.insert_erase hb, hodd] at this
    exact symmDiff_eq_bot.1 this.symm
  have hC : oddSites (component (B.erase b) b.1) = {b.1} := by
    ext y
    rw [mem_oddSites, bondDegree_component, Finset.mem_singleton]
    split_ifs with hy
    · rw [← mem_oddSites, hE, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | rfl)
        · exact h
        · exact absurd hy hnr
      · exact Or.inl
    · constructor
      · intro h0
        exact absurd h0 (by decide)
      · rintro rfl
        exact absurd (SimpleGraph.Reachable.refl _) hy
  have := card_oddSites_even (component (B.erase b) b.1)
  rw [hC, Finset.card_singleton] at this
  exact absurd this (by decide)

/-- A bond set with `|S| - 1` bonds that connects `S` is a forest. -/
theorem bondAcyclic_of_bondConnects {J : Finset Bond} {S : Finset Site}
    (h : bondConnects J S) (hcard : J.card + 1 = S.card) : bondAcyclic J := by
  intro B hB hodd
  by_contra hne
  obtain ⟨b, hbB⟩ := Finset.ne_empty_iff_nonempty.1 hne
  have hr : (bondGraph (J.erase b)).Reachable b.1 (b.1 + unitVec b.2) :=
    (reachable_erase_of_oddSites_eq_empty hbB hodd).mono
      (bondGraph_mono (Finset.erase_subset_erase b hB))
  have hc : bondConnects (J.erase b) S := fun s hs t ht ↦
    reachable_erase_of_reachable hr (h s hs t ht)
  have := card_le_of_bondConnects hc
  rw [Finset.card_erase_of_mem (hB hbB)] at this
  have : 0 < J.card := Finset.card_pos.2 ⟨b, hB hbB⟩
  omega

/-- A bond set that does not connect `S` leaves a cut: a set of sites `A`, closed under the
bonds of `J`, that contains some but not all sites of `S`. -/
theorem exists_cut_of_not_bondConnects {J : Finset Bond} {S : Finset Site}
    (h : ¬ bondConnects J S) :
    ∃ A : Finset Site, (∀ b ∈ J, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) ∧
      (S ∩ A).Nonempty ∧ (S \ A).Nonempty := by
  classical
  simp only [bondConnects, not_forall] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨(S ∪ sitesOf J).filter fun z ↦ (bondGraph J).Reachable x z, fun b hb ↦ ?_,
    ⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · have h1 : b.1 ∈ sitesOf J := (mem_sitesOf_iff J _).2 ⟨b, hb, Or.inl rfl⟩
    have h2 : b.1 + unitVec b.2 ∈ sitesOf J := (mem_sitesOf_iff J _).2 ⟨b, hb, Or.inr rfl⟩
    simp only [Finset.mem_filter, Finset.mem_union, h1, h2, or_true, true_and]
    exact reachable_fst_iff_of_endpoint hb (Or.inr rfl)
  · simp [hx]
  · simp [hy, hxy]

/-- The vertex set of an all-odd spanning tree of `S` is `S`. -/
theorem sitesOf_eq_of_isOddSpanTree {J : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) : sitesOf J = S :=
  Finset.Subset.antisymm (sitesOf_subset_of_bondConnects h.1 h.2.1)
    (h.2.2 ▸ oddSites_subset_sitesOf J)

/-- An all-odd spanning tree is a forest. -/
theorem bondAcyclic_of_isOddSpanTree {J : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) : bondAcyclic J :=
  bondAcyclic_of_bondConnects h.1 h.2.1

/-- In a forest all of whose sites are odd, a proper sub-bond-set has fewer odd sites than the
forest has sites. -/
theorem card_oddSites_lt_of_ssubset {J F : Finset Bond} (hJ : bondAcyclic J)
    (hodd : oddSites J = sitesOf J) (hF : F ⊂ J) : (oddSites F).card < (sitesOf J).card := by
  have hsub : oddSites F ⊆ sitesOf J :=
    (oddSites_subset_sitesOf F).trans (sitesOf_mono hF.subset)
  refine lt_of_le_of_ne (Finset.card_le_card hsub) fun heq ↦ ?_
  have hFJ : oddSites F = oddSites J := by
    rw [hodd]
    exact Finset.eq_of_subset_of_card_le hsub heq.ge
  have h2 : oddSites (J \ F) = ∅ := by
    have := oddSites_union_of_disjoint (Finset.disjoint_sdiff : Disjoint F (J \ F))
    rw [Finset.union_sdiff_of_subset hF.subset, hFJ] at this
    exact symmDiff_eq_left.1 this.symm
  exact hF.2 (Finset.sdiff_eq_empty_iff_subset.1 (hJ (J \ F) Finset.sdiff_subset h2))

/-- In an all-odd spanning tree of `S`, a non-empty proper sub-bond-set `F` has
`0 < |∂F| / 2 < |S| / 2`. -/
theorem card_oddSites_half_of_isOddSpanTree {J F : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) (hF : F ⊂ J) (hne : F ≠ ∅) :
    0 < (oddSites F).card / 2 ∧ (oddSites F).card / 2 < S.card / 2 := by
  have hJ := bondAcyclic_of_isOddSpanTree h
  have hS := sitesOf_eq_of_isOddSpanTree h
  have hlt := card_oddSites_lt_of_ssubset hJ (h.2.2.trans hS.symm) hF
  rw [hS] at hlt
  have hne' := oddSites_ne_empty_of_bondAcyclic (bondAcyclic_mono hF.subset hJ) hne
  have hpos : 0 < (oddSites F).card :=
    Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne')
  have he1 := card_oddSites_even F
  have he2 := card_oddSites_even J
  rw [h.2.2] at he2
  rw [Nat.even_iff] at he1 he2
  omega

end Ising3D
