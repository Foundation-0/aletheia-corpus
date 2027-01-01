import Ising.Shared.Anisotropic.NormalForms.Main

/-!
# Local orders, the comparison tree and the specialisation of the weights
(audit entries TAp2, TAp5)

`manuscript/ising_obstructions_combined.tex`, l.2668-2674 and l.2722-2751 (proof of Lemma
`aniso:tree-amplitude`). `J` is an all-odd tree on a set `S` of `2r` sites, with all degrees `1`
or `3`. A family of local orders (`combQA_IsLocalOrder`) chooses at each trivalent vertex `v` an
ordering `(e₁, e₂, e₃) = (ord v 0, ord v 1, ord v 2)` of its incident bonds; the comparison arcs
are `e₁ → e₂` and `e₂ → e₃` (`combQA_arcs`), and the comparison graph has the bonds of `J` as
vertices and the arcs as edges (`combQA_compGraph`).

* `combQA_compGraph_isTree` (TAp2): the comparison graph (on the `m = 2r - 1` bonds of `J`) is a
  tree; it has `2(r - 1) = m - 1` arcs, no two of them opposite.
* `combQA_alpha2`: twice the exponent `α_e`, the sum over the two ends of `e` of `+1` at a leaf
  and `+1, -1, +1` in the local order at a trivalent vertex; `combQA_alpha = α_e`.
* `combQA_alpha_sum` (TAp5, l.2723-2728): `α_e ∈ {-1, 0, 1}` and `Σ_e α_e = r`, so
  `∏_e ζ^{α_e} = 1` for an `r`-th root of unity.
* `combQA_prefix_alpha`, `combQA_prefix_weight` (TAp5, l.2730-2737): for a prefix `C` compatible
  with the local orders, `Σ_{e ∈ C} α_e = |∂C|/2`, hence `U_C = ζ^{|∂C|/2}`.
* `combQA_arc_alpha`, `combQA_arc_weight` (TAp5, l.2742-2751): at a trivalent vertex ordered as
  `(e_i, e_j, e_k)` the cut of the arc `e_i → e_j` is the branch `i` with its incident bond, the
  cut of `e_j → e_k` is the complement of the branch `k`, and `U_{i→j} = ζ^{t_i}`,
  `U_{j→k} = ζ^{-t_k}`, `t_a = (b_a + 1)/2`.

The bounds `1 ≤ |∂C|/2 ≤ r - 1` for proper non-empty `C` and `1 ≤ t_a ≤ r - 1`, `Σ_a t_a = r + 1`
are in the library (`card_oddSites_half_of_isOddSpanTree`, `combA_branch_t_bounds`).

The proofs are carried by the auxiliary lemmas `combQA_ord_*`: a lattice bond is determined by
its two ends (`combQA_ord_bond_eq_of_two_sites`), so the arcs of different vertices are different
and never opposite; the local chains connect the comparison graph on `J` (`combQA_ord_reach`);
sums of `2 α_e` are computed by double counting over the two ends of the bonds
(`combQA_ord_double_count`, `combQA_ord_sum_alpha2`); and the two arc cuts at a trivalent vertex
are the set of bonds meeting a branch and the complement of such a set
(`combQA_ord_branchBonds`, `combQA_ord_arcCut_eq`, `combQA_ord_sum_branchBonds`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- A family of local orders of the tree `J` on `S`: at each trivalent vertex `v`,
`(ord v 0, ord v 1, ord v 2)` is an enumeration of the three bonds of `J` at `v`. -/
def combQA_IsLocalOrder (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) : Prop :=
  ∀ v ∈ combA_trivalent J S, Function.Injective (ord v) ∧
    ∀ b : Bond, b ∈ combA_incident J v ↔ ∃ i, ord v i = b

/-- The comparison arcs `e₁(v) → e₂(v)` and `e₂(v) → e₃(v)` of a family of local orders. -/
def combQA_arcs (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) :
    Finset (Bond × Bond) :=
  (combA_trivalent J S).image (fun v ↦ (ord v 0, ord v 1)) ∪
    (combA_trivalent J S).image fun v ↦ (ord v 1, ord v 2)

/-- The comparison graph on the bonds: two bonds are adjacent if they are joined by a comparison
arc. -/
def combQA_compGraph (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) :
    SimpleGraph Bond :=
  SimpleGraph.fromRel fun e e' ↦ (e, e') ∈ combQA_arcs J S ord

/-! ### Auxiliary lemmas: the bonds at a trivalent vertex -/

section OrdBasics

variable {J : Finset Bond} {S : Finset Site} {ord : Site → Fin 3 → Bond}

/-- A lattice bond is determined by its two ends: two bonds meeting the same two distinct sites
are equal. -/
theorem combQA_ord_bond_eq_of_two_sites {a b : Bond} {v w : Site} (hvw : v ≠ w)
    (hav : a.1 = v ∨ a.1 + unitVec a.2 = v) (haw : a.1 = w ∨ a.1 + unitVec a.2 = w)
    (hbv : b.1 = v ∨ b.1 + unitVec b.2 = v) (hbw : b.1 = w ∨ b.1 + unitVec b.2 = w) :
    a = b := by
  have hinj : ∀ d e : Fin 3, unitVec d = unitVec e → d = e := by
    intro d e h
    by_contra hne
    have := congrFun h d
    simp [unitVec, hne] at this
  have hsum : ∀ d e : Fin 3, unitVec d + unitVec e ≠ 0 := by
    intro d e h
    have := congrFun h d
    simp only [unitVec, Pi.add_apply, Pi.single_apply, Pi.zero_apply] at this
    split_ifs at this <;> omega
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at hav haw hbv hbw
  rcases hav with h1 | h1 <;> rcases haw with h2 | h2 <;> rcases hbv with h3 | h3 <;>
    rcases hbw with h4 | h4
  all_goals first
    | exact absurd (h1.symm.trans h2) hvw
    | exact absurd (h3.symm.trans h4) hvw
    | exact absurd (show unitVec a2 + unitVec b2 = 0 by linear_combination h2 - h1 + h3 - h4)
        (hsum a2 b2)
    | exact absurd (show unitVec a2 + unitVec b2 = 0 by linear_combination h1 - h2 + h4 - h3)
        (hsum a2 b2)
    | (have h5 : a1 = b1 := h1.trans h3.symm
       have h6 : unitVec a2 = unitVec b2 := by linear_combination h2 - h4 - h1 + h3
       rw [h5, hinj _ _ h6])
    | (have h5 : a1 = b1 := h2.trans h4.symm
       have h6 : unitVec a2 = unitVec b2 := by linear_combination h1 - h3 - h2 + h4
       rw [h5, hinj _ _ h6])

/-- The bonds of a local order at a trivalent vertex belong to `J` and meet the vertex. -/
theorem combQA_ord_mem (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) (i : Fin 3) :
    ord v i ∈ J ∧ ((ord v i).1 = v ∨ (ord v i).1 + unitVec (ord v i).2 = v) :=
  combA_mem_incident.1 (((hord v hv).2 _).2 ⟨i, rfl⟩)

/-- A bond of `J` at a trivalent vertex is one of the three bonds of the local order. -/
theorem combQA_ord_exists_index (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) {b : Bond} (hb : b ∈ J)
    (hbv : b.1 = v ∨ b.1 + unitVec b.2 = v) : ∃ i, ord v i = b :=
  ((hord v hv).2 b).1 (combA_mem_incident.2 ⟨hb, hbv⟩)

/-- A site of `S` met by two different bonds of `J` is trivalent. -/
theorem combQA_ord_trivalent_of_two (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    {x : Site} (hx : x ∈ S) {a b : Bond} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b)
    (hax : a.1 = x ∨ a.1 + unitVec a.2 = x) (hbx : b.1 = x ∨ b.1 + unitVec b.2 = x) :
    x ∈ combA_trivalent J S := by
  refine Finset.mem_filter.2 ⟨hx, (hdeg x hx).resolve_left fun h1 ↦ ?_⟩
  have h2 : ({a, b} : Finset Bond) ⊆ combA_incident J x := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact combA_mem_incident.2 ⟨ha, hax⟩
    · exact combA_mem_incident.2 ⟨hb, hbx⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_pair hab, combA_card_incident, h1] at h3
  omega

/-- Two different bonds of the local order at a trivalent vertex `v` have no common site other
than `v`. -/
theorem combQA_ord_site_unique (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) {i j : Fin 3} (hij : i ≠ j) {w : Site}
    (hi : (ord v i).1 = w ∨ (ord v i).1 + unitVec (ord v i).2 = w)
    (hj : (ord v j).1 = w ∨ (ord v j).1 + unitVec (ord v j).2 = w) : v = w := by
  by_contra hne
  exact hij ((hord v hv).1 (combQA_ord_bond_eq_of_two_sites hne (combQA_ord_mem hord hv i).2 hi
    (combQA_ord_mem hord hv j).2 hj))

/-- If two different bonds of the local order at `v` are bonds of the local order at `w`, then
`v = w` and the indices agree. -/
theorem combQA_ord_index_eq (hord : combQA_IsLocalOrder J S ord) {v w : Site}
    (hv : v ∈ combA_trivalent J S) (hw : w ∈ combA_trivalent J S) {i j k l : Fin 3}
    (hij : i ≠ j) (h1 : ord v i = ord w k) (h2 : ord v j = ord w l) :
    v = w ∧ i = k ∧ j = l := by
  have hvw : v = w := combQA_ord_site_unique hord hv hij
    (by rw [h1]; exact (combQA_ord_mem hord hw k).2)
    (by rw [h2]; exact (combQA_ord_mem hord hw l).2)
  subst hvw
  exact ⟨rfl, (hord v hv).1 h1, (hord v hv).1 h2⟩

/-- Membership in the comparison arcs: an arc is `e₁(v) → e₂(v)` or `e₂(v) → e₃(v)` at a
trivalent vertex `v`. -/
theorem combQA_ord_mem_arcs {a : Bond × Bond} :
    a ∈ combQA_arcs J S ord ↔
      ∃ v ∈ combA_trivalent J S, a = (ord v 0, ord v 1) ∨ a = (ord v 1, ord v 2) := by
  simp only [combQA_arcs, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- There are two comparison arcs for each trivalent vertex. -/
theorem combQA_ord_card_arcs (hord : combQA_IsLocalOrder J S ord) :
    (combQA_arcs J S ord).card = 2 * (combA_trivalent J S).card := by
  classical
  unfold combQA_arcs
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · omega
  · intro v hv w hw h
    simp only [Prod.mk.injEq] at h
    exact (combQA_ord_index_eq hord (Finset.mem_coe.1 hv) (Finset.mem_coe.1 hw) (by decide)
      h.1 h.2).1
  · intro v hv w hw h
    simp only [Prod.mk.injEq] at h
    exact (combQA_ord_index_eq hord (Finset.mem_coe.1 hv) (Finset.mem_coe.1 hw) (by decide)
      h.1 h.2).1
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha1
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 ha2
    simp only [Prod.mk.injEq] at h
    exact absurd (combQA_ord_index_eq hord hw hv (by decide) h.1 h.2).2.1 (by decide)

/-- Adjacency in the comparison graph: one of the two orientations is a comparison arc. -/
theorem combQA_ord_adj_iff (hord : combQA_IsLocalOrder J S ord) (e f : Bond) :
    (combQA_compGraph J S ord).Adj e f ↔
      (e, f) ∈ combQA_arcs J S ord ∨ (f, e) ∈ combQA_arcs J S ord := by
  have hne : ∀ a ∈ combQA_arcs J S ord, a.1 ≠ a.2 := by
    intro a ha
    obtain ⟨v, hv, rfl | rfl⟩ := combQA_ord_mem_arcs.1 ha
    · exact fun h ↦ absurd ((hord v hv).1 h) (by decide)
    · exact fun h ↦ absurd ((hord v hv).1 h) (by decide)
  rw [combQA_compGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h ↦ h.2
  · rintro (h | h)
    · exact ⟨hne _ h, Or.inl h⟩
    · exact ⟨(hne _ h).symm, Or.inr h⟩

/-- The comparison graph induced on `J` has at most as many edges as there are comparison
arcs. -/
theorem combQA_ord_card_edgeSet_le (J : Finset Bond) (S : Finset Site)
    (ord : Site → Fin 3 → Bond) :
    Nat.card ((combQA_compGraph J S ord).induce (J : Set Bond)).edgeSet ≤
      (combQA_arcs J S ord).card := by
  have hsub : (combQA_compGraph J S ord).edgeSet ⊆
      (fun a : Bond × Bond ↦ s(a.1, a.2)) '' (combQA_arcs J S ord : Set (Bond × Bond)) := by
    intro e he
    induction e using Sym2.ind with
    | h u w =>
      rw [SimpleGraph.mem_edgeSet, combQA_compGraph, SimpleGraph.fromRel_adj] at he
      rcases he.2 with h | h
      · exact ⟨(u, w), h, rfl⟩
      · exact ⟨(w, u), h, Sym2.eq_swap⟩
  have hfin : ((fun a : Bond × Bond ↦ s(a.1, a.2)) ''
      (combQA_arcs J S ord : Set (Bond × Bond))).Finite := (Finset.finite_toSet _).image _
  have : Finite (combQA_compGraph J S ord).edgeSet := (hfin.subset hsub).to_subtype
  calc Nat.card ((combQA_compGraph J S ord).induce (J : Set Bond)).edgeSet
      ≤ Nat.card (combQA_compGraph J S ord).edgeSet :=
        Nat.card_le_card_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective
          (SimpleGraph.Embedding.induce _).toHom Subtype.val_injective)
    _ ≤ Nat.card ((fun a : Bond × Bond ↦ s(a.1, a.2)) ''
          (combQA_arcs J S ord : Set (Bond × Bond))) := Nat.card_mono hfin hsub
    _ ≤ Nat.card (combQA_arcs J S ord : Set (Bond × Bond)) :=
        Nat.card_image_le (Finset.finite_toSet _)
    _ = (combQA_arcs J S ord).card :=
        (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset _)

/-- Two bonds of `J` at a common site are joined in the comparison graph induced on `J`: the
local chain at a trivalent vertex connects its three bonds. -/
theorem combQA_ord_reach_of_share (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {a b : Bond} (ha : a ∈ J) (hb : b ∈ J) {x : Site}
    (hax : a.1 = x ∨ a.1 + unitVec a.2 = x) (hbx : b.1 = x ∨ b.1 + unitVec b.2 = x) :
    ((combQA_compGraph J S ord).induce (J : Set Bond)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl _
  have hxS : x ∈ S := by
    rw [← sitesOf_eq_of_isOddSpanTree hJ]
    exact (mem_sitesOf_iff J x).2 ⟨a, ha, hax⟩
  have hx := combQA_ord_trivalent_of_two hdeg hxS ha hb hab hax hbx
  have h0 := (combQA_ord_mem hord hx 0).1
  have h1 := (combQA_ord_mem hord hx 1).1
  have h2 := (combQA_ord_mem hord hx 2).1
  have h01 : ((combQA_compGraph J S ord).induce (J : Set Bond)).Adj ⟨ord x 0, h0⟩
      ⟨ord x 1, h1⟩ :=
    (combQA_ord_adj_iff hord _ _).2 (Or.inl (combQA_ord_mem_arcs.2 ⟨x, hx, Or.inl rfl⟩))
  have h12 : ((combQA_compGraph J S ord).induce (J : Set Bond)).Adj ⟨ord x 1, h1⟩
      ⟨ord x 2, h2⟩ :=
    (combQA_ord_adj_iff hord _ _).2 (Or.inl (combQA_ord_mem_arcs.2 ⟨x, hx, Or.inr rfl⟩))
  have key : ∀ (i : Fin 3) (h : ord x i ∈ J),
      ((combQA_compGraph J S ord).induce (J : Set Bond)).Reachable ⟨ord x i, h⟩
        ⟨ord x 1, h1⟩ := by
    intro i
    fin_cases i <;> intro h
    · exact h01.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable.symm
  obtain ⟨i, rfl⟩ := combQA_ord_exists_index hord hx ha hax
  obtain ⟨j, rfl⟩ := combQA_ord_exists_index hord hx hb hbx
  exact (key i ha).trans (key j hb).symm

/-- The comparison graph induced on `J` is connected: any two bonds of `J` are joined. -/
theorem combQA_ord_reach (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {a b : Bond} (ha : a ∈ J) (hb : b ∈ J) :
    ((combQA_compGraph J S ord).induce (J : Set Bond)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  have ha1 : a.1 ∈ S := hS ▸ (mem_sitesOf_iff J _).2 ⟨a, ha, Or.inl rfl⟩
  have hb1 : b.1 ∈ S := hS ▸ (mem_sitesOf_iff J _).2 ⟨b, hb, Or.inl rfl⟩
  have key := mem_of_reachable_of_adj_closed
    (T := {z | ∀ (c : Bond) (hc : c ∈ J), (c.1 = z ∨ c.1 + unitVec c.2 = z) →
      ((combQA_compGraph J S ord).induce (J : Set Bond)).Reachable ⟨a, ha⟩ ⟨c, hc⟩})
    (hJ.1 a.1 ha1 b.1 hb1)
    (fun c hc hcz ↦ combQA_ord_reach_of_share hJ hdeg hord ha hc (Or.inl rfl) hcz) ?_
  · exact key b hb (Or.inl rfl)
  · intro u w hu huw c hc hcw
    obtain ⟨d, hd, hduw⟩ := (bondGraph_adj_iff J u w).1 huw
    have hdu : d.1 = u ∨ d.1 + unitVec d.2 = u := by
      rcases hduw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hdw : d.1 = w ∨ d.1 + unitVec d.2 = w := by
      rcases hduw with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    exact (hu d hd hdu).trans (combQA_ord_reach_of_share hJ hdeg hord hd hc hdw hcw)

end OrdBasics

/-- **TAp2** (l.2668-2674). For an all-odd tree `J` on `2r` sites and a family of local orders,
the comparison graph on the `m = 2r - 1` bonds of `J` is a tree: it has `2(r - 1) = m - 1` arcs,
no two of them opposite, and it is connected because each local chain connects the bonds at its
vertex. -/
theorem combQA_compGraph_isTree {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) :
    ((combQA_compGraph J S ord).induce (J : Set Bond)).IsTree ∧ J.card = 2 * r - 1 ∧
      (combQA_arcs J S ord).card = 2 * (r - 1) ∧
      (∀ a ∈ combQA_arcs J S ord, a.1 ∈ J ∧ a.2 ∈ J ∧ (a.2, a.1) ∉ combQA_arcs J S ord) ∧
      ∀ e e' : Bond, (combQA_compGraph J S ord).Adj e e' ↔
        (e, e') ∈ combQA_arcs J S ord ∨ (e', e) ∈ combQA_arcs J S ord := by
  classical
  have hJc := hJ.2.1
  have hcardJ : J.card = 2 * r - 1 := by omega
  have harcs : (combQA_arcs J S ord).card = 2 * (r - 1) := by
    rw [combQA_ord_card_arcs hord]
    exact congrArg (2 * ·) (combA_card_trivalent hJ hS hdeg)
  refine ⟨?_, hcardJ, harcs, ?_, combQA_ord_adj_iff hord⟩
  · obtain ⟨b0, hb0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have : Nonempty (J : Set Bond) := ⟨⟨b0, hb0⟩⟩
    have hconn : ((combQA_compGraph J S ord).induce (J : Set Bond)).Connected :=
      ⟨fun a b ↦ combQA_ord_reach hJ hdeg hord a.2 b.2⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    have hV : Nat.card (J : Set Bond) = J.card :=
      (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset J)
    have hE := combQA_ord_card_edgeSet_le J S ord
    omega
  · intro a ha
    obtain ⟨v, hv, rfl | rfl⟩ := combQA_ord_mem_arcs.1 ha
    · refine ⟨(combQA_ord_mem hord hv 0).1, (combQA_ord_mem hord hv 1).1, fun h ↦ ?_⟩
      obtain ⟨w, hw, h | h⟩ := combQA_ord_mem_arcs.1 h
      · simp only [Prod.mk.injEq] at h
        exact absurd (combQA_ord_index_eq hord hv hw (by decide) h.1 h.2).2.1 (by decide)
      · simp only [Prod.mk.injEq] at h
        exact absurd (combQA_ord_index_eq hord hv hw (by decide) h.1 h.2).2.2 (by decide)
    · refine ⟨(combQA_ord_mem hord hv 1).1, (combQA_ord_mem hord hv 2).1, fun h ↦ ?_⟩
      obtain ⟨w, hw, h | h⟩ := combQA_ord_mem_arcs.1 h
      · simp only [Prod.mk.injEq] at h
        exact absurd (combQA_ord_index_eq hord hv hw (by decide) h.1 h.2).2.1 (by decide)
      · simp only [Prod.mk.injEq] at h
        exact absurd (combQA_ord_index_eq hord hv hw (by decide) h.1 h.2).2.2 (by decide)

/-- Twice the endpoint assignment of the bond `e` at its end `x`: `+1/2` at a leaf, and
`+1/2, -1/2, +1/2` in the chosen local order at a trivalent vertex. -/
def combQA_halfSign (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) (x : Site)
    (e : Bond) : ℤ :=
  if x ∈ combA_trivalent J S ∧ e = ord x 1 then -1 else 1

/-- `2 α_e`: the sum of the two endpoint assignments of the bond `e`, doubled. -/
def combQA_alpha2 (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) (e : Bond) :
    ℤ :=
  combQA_halfSign J S ord e.1 e + combQA_halfSign J S ord (e.1 + unitVec e.2) e

/-- The exponent `α_e ∈ {-1, 0, 1}` of the specialisation `v_e = ζ^{α_e}`. -/
def combQA_alpha (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) (e : Bond) :
    ℤ :=
  combQA_alpha2 J S ord e / 2

/-! ### Auxiliary lemmas: endpoint signs and double counting -/

section OrdSigns

variable {J : Finset Bond} {S : Finset Site} {ord : Site → Fin 3 → Bond}

/-- The exponent `α_e` is `-1`, `0` or `1`, and `2 α_e` is the doubled sum of the two endpoint
assignments. -/
theorem combQA_ord_alpha_cases (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond)
    (e : Bond) :
    (combQA_alpha J S ord e = -1 ∨ combQA_alpha J S ord e = 0 ∨ combQA_alpha J S ord e = 1) ∧
      2 * combQA_alpha J S ord e = combQA_alpha2 J S ord e := by
  unfold combQA_alpha combQA_alpha2 combQA_halfSign
  split_ifs <;> simp

/-- Summing the exponents: `2 Σ_{e ∈ D} α_e = Σ_{e ∈ D} 2 α_e`. -/
theorem combQA_ord_two_mul_sum_alpha (J : Finset Bond) (S : Finset Site)
    (ord : Site → Fin 3 → Bond) (D : Finset Bond) :
    2 * ∑ e ∈ D, combQA_alpha J S ord e = ∑ e ∈ D, combQA_alpha2 J S ord e := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ (combQA_ord_alpha_cases J S ord e).2

/-- A product of integer powers of a non-zero number is the power of the sum of the
exponents. -/
theorem combQA_ord_prod_zpow {ζ : ℂ} (hζ : ζ ≠ 0) (D : Finset Bond) (f : Bond → ℤ) :
    ∏ e ∈ D, ζ ^ f e = ζ ^ ∑ e ∈ D, f e := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert b D hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ hζ]

/-- Double counting over the two ends of the bonds: for a bond set `D` with all sites in `S`,
`Σ_{e ∈ D} (f(e⁻, e) + f(e⁺, e)) = Σ_{x ∈ S} Σ_{e ∈ D at x} f(x, e)`. -/
theorem combQA_ord_double_count {D : Finset Bond} {S : Finset Site} (hDS : sitesOf D ⊆ S)
    (f : Site → Bond → ℤ) :
    ∑ e ∈ D, (f e.1 e + f (e.1 + unitVec e.2) e) =
      ∑ x ∈ S, ∑ e ∈ combA_incident D x, f x e := by
  simp only [combA_incident, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h1 : b.1 ∈ S := hDS ((mem_sitesOf_iff D _).2 ⟨b, hb, Or.inl rfl⟩)
  have h2 : b.1 + unitVec b.2 ∈ S := hDS ((mem_sitesOf_iff D _).2 ⟨b, hb, Or.inr rfl⟩)
  have hne := bond_fst_ne_snd b
  have hsplit : ∀ x, (if b.1 = x ∨ b.1 + unitVec b.2 = x then f x b else 0) =
      (if b.1 = x then f x b else 0) + (if b.1 + unitVec b.2 = x then f x b else 0) := by
    intro x
    by_cases hx1 : b.1 = x
    · subst hx1
      simp only [true_or, ↓reduceIte, hne.symm, add_zero]
    · simp only [hx1, false_or, ↓reduceIte, zero_add]
  simp only [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [h1, h2, ↓reduceIte]

/-- The sum of `2 α_e` over a bond set `D ⊆ J` is the sum over the sites of the endpoint
assignments of the bonds of `D` at the site. -/
theorem combQA_ord_sum_alpha2 (hJ : IsOddSpanTree J S) (ord : Site → Fin 3 → Bond)
    {D : Finset Bond} (hD : D ⊆ J) :
    ∑ e ∈ D, combQA_alpha2 J S ord e =
      ∑ x ∈ S, ∑ e ∈ combA_incident D x, combQA_halfSign J S ord x e :=
  combQA_ord_double_count ((sitesOf_mono hD).trans (sitesOf_eq_of_isOddSpanTree hJ).le)
    (combQA_halfSign J S ord)

/-- The endpoint assignments along the local order at a trivalent vertex are `+1, -1, +1`. -/
theorem combQA_ord_halfSign_ord (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) (i : Fin 3) :
    combQA_halfSign J S ord v (ord v i) = if i = 1 then -1 else 1 := by
  unfold combQA_halfSign
  by_cases hi : i = 1
  · subst hi
    simp only [hv, and_self, ↓reduceIte]
  · have hne : ord v i ≠ ord v 1 := fun h ↦ hi ((hord v hv).1 h)
    simp only [hv, hne, and_false, hi, ↓reduceIte]

/-- At a site that is not trivalent every endpoint assignment is `+1`. -/
theorem combQA_ord_halfSign_leaf {x : Site} (hx : x ∉ combA_trivalent J S)
    (ord : Site → Fin 3 → Bond) (e : Bond) : combQA_halfSign J S ord x e = 1 := by
  simp only [combQA_halfSign, hx, false_and, ↓reduceIte]

/-- A sum over the bonds of `D ⊆ J` at a trivalent vertex, written along the local order. -/
theorem combQA_ord_sum_incident {M : Type*} [AddCommMonoid M]
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S)
    {D : Finset Bond} (hD : D ⊆ J) (f : Bond → M) :
    ∑ e ∈ combA_incident D v, f e = ∑ i : Fin 3, if ord v i ∈ D then f (ord v i) else 0 := by
  classical
  have hinc : combA_incident D v = (Finset.univ.filter fun i ↦ ord v i ∈ D).image (ord v) := by
    ext b
    simp only [combA_mem_incident, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hb, hbv⟩
      obtain ⟨i, rfl⟩ := combQA_ord_exists_index hord hv (hD hb) hbv
      exact ⟨i, hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, (combQA_ord_mem hord hv i).2⟩
  rw [hinc, Finset.sum_image ((hord v hv).1.injOn), Finset.sum_filter]

/-- The endpoint assignments of the bonds of `D ⊆ J` at a trivalent vertex add up to
`[e₁ ∈ D] - [e₂ ∈ D] + [e₃ ∈ D]`. -/
theorem combQA_ord_site_sum_tri (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) {D : Finset Bond} (hD : D ⊆ J) :
    ∑ e ∈ combA_incident D v, combQA_halfSign J S ord v e =
      (if ord v 0 ∈ D then 1 else 0) - (if ord v 1 ∈ D then 1 else 0) +
        (if ord v 2 ∈ D then 1 else 0) := by
  have h0 : combQA_halfSign J S ord v (ord v 0) = 1 := by
    rw [combQA_ord_halfSign_ord hord hv]
    rfl
  have h1 : combQA_halfSign J S ord v (ord v 1) = -1 := by
    rw [combQA_ord_halfSign_ord hord hv]
    rfl
  have h2 : combQA_halfSign J S ord v (ord v 2) = 1 := by
    rw [combQA_ord_halfSign_ord hord hv]
    rfl
  rw [combQA_ord_sum_incident hord hv hD, Fin.sum_univ_three, h0, h1, h2]
  split_ifs <;> simp

/-- The degree in `D ⊆ J` of a trivalent vertex is `[e₁ ∈ D] + [e₂ ∈ D] + [e₃ ∈ D]`. -/
theorem combQA_ord_bondDegree_tri (hord : combQA_IsLocalOrder J S ord) {v : Site}
    (hv : v ∈ combA_trivalent J S) {D : Finset Bond} (hD : D ⊆ J) :
    bondDegree D v = (if ord v 0 ∈ D then 1 else 0) + (if ord v 1 ∈ D then 1 else 0) +
      (if ord v 2 ∈ D then 1 else 0) := by
  rw [← combA_card_incident, Finset.card_eq_sum_ones,
    combQA_ord_sum_incident hord hv hD, Fin.sum_univ_three]

/-- At a site that is not trivalent the endpoint assignments of the bonds of `D` add up to the
degree in `D`. -/
theorem combQA_ord_site_sum_leaf {x : Site} (hx : x ∉ combA_trivalent J S)
    (ord : Site → Fin 3 → Bond) (D : Finset Bond) :
    ∑ e ∈ combA_incident D x, combQA_halfSign J S ord x e = (bondDegree D x : ℤ) := by
  rw [Finset.sum_congr rfl fun e _ ↦ combQA_ord_halfSign_leaf hx ord e, Finset.sum_const,
    combA_card_incident, nsmul_eq_mul, mul_one]

/-- At every site of the tree the endpoint assignments of its bonds add up to `1`. -/
theorem combQA_ord_site_sum_one (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {x : Site} (hx : x ∈ S) :
    ∑ e ∈ combA_incident J x, combQA_halfSign J S ord x e = 1 := by
  by_cases hxt : x ∈ combA_trivalent J S
  · rw [combQA_ord_site_sum_tri hord hxt subset_rfl]
    simp only [(combQA_ord_mem hord hxt _).1, ↓reduceIte]
    norm_num
  · rw [combQA_ord_site_sum_leaf hxt]
    have h1 : bondDegree J x = 1 :=
      (hdeg x hx).resolve_right fun h3 ↦ hxt (Finset.mem_filter.2 ⟨hx, h3⟩)
    rw [h1]
    rfl

/-- The exponents `2 α_e` of the bonds of the tree add up to the number of its sites. -/
theorem combQA_ord_sum_alpha2_tree (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) :
    ∑ e ∈ J, combQA_alpha2 J S ord e = S.card := by
  rw [combQA_ord_sum_alpha2 hJ ord subset_rfl,
    Finset.sum_congr rfl fun x hx ↦ combQA_ord_site_sum_one hdeg hord hx, Finset.sum_const,
    nsmul_eq_mul, mul_one]

end OrdSigns

/-- **TAp5** (l.2723-2728): `α_e ∈ {-1, 0, 1}`, `2 α_e` is the doubled sum of the endpoint
assignments, `Σ_e α_e = r`, and therefore `∏_e ζ^{α_e} = 1` for every `r`-th root of unity
`ζ`. -/
theorem combQA_alpha_sum {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) :
    (∀ e, combQA_alpha J S ord e = -1 ∨ combQA_alpha J S ord e = 0 ∨
        combQA_alpha J S ord e = 1) ∧
      (∀ e, 2 * combQA_alpha J S ord e = combQA_alpha2 J S ord e) ∧
      ∑ e ∈ J, combQA_alpha J S ord e = r ∧
      ∀ ζ : ℂ, ζ ^ r = 1 → ∏ e ∈ J, ζ ^ combQA_alpha J S ord e = 1 := by
  have hJc := hJ.2.1
  have hsum : ∑ e ∈ J, combQA_alpha J S ord e = r := by
    have h1 := combQA_ord_two_mul_sum_alpha J S ord J
    rw [combQA_ord_sum_alpha2_tree hJ hdeg hord, hS] at h1
    push_cast at h1
    omega
  refine ⟨fun e ↦ (combQA_ord_alpha_cases J S ord e).1,
    fun e ↦ (combQA_ord_alpha_cases J S ord e).2, hsum, fun ζ hζ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hζ
    exact zero_ne_one hζ
  rw [combQA_ord_prod_zpow hζ0, hsum, zpow_natCast, hζ]

/-- A set `C` of bonds of `J` is a prefix compatible with the local orders: at each trivalent
vertex the bonds of `C` form an initial segment of the local order. -/
def combQA_IsPrefix (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond)
    (C : Finset Bond) : Prop :=
  C ⊆ J ∧ ∀ v ∈ combA_trivalent J S, (ord v 1 ∈ C → ord v 0 ∈ C) ∧ (ord v 2 ∈ C → ord v 1 ∈ C)

/-- For a prefix `C` compatible with the local orders, the endpoint assignments of the bonds of
`C` at a site of `S` add up to `1` if the site has odd degree in `C` and to `0` otherwise. -/
theorem combQA_ord_site_sum_prefix {J : Finset Bond} {S : Finset Site}
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {C : Finset Bond} (hC : combQA_IsPrefix J S ord C)
    {x : Site} (hx : x ∈ S) :
    ∑ e ∈ combA_incident C x, combQA_halfSign J S ord x e =
      if x ∈ oddSites C then 1 else 0 := by
  by_cases hxt : x ∈ combA_trivalent J S
  · rw [combQA_ord_site_sum_tri hord hxt hC.1]
    simp only [mem_oddSites, combQA_ord_bondDegree_tri hord hxt hC.1]
    obtain ⟨p1, p2⟩ := hC.2 x hxt
    by_cases c0 : ord x 0 ∈ C <;> by_cases c1 : ord x 1 ∈ C <;> by_cases c2 : ord x 2 ∈ C <;>
      simp only [c0, c1, c2, ↓reduceIte] <;>
      first
        | exact absurd (p1 c1) c0
        | exact absurd (p2 c2) c1
        | decide
  · rw [combQA_ord_site_sum_leaf hxt]
    simp only [mem_oddSites]
    have h1 : bondDegree J x = 1 :=
      (hdeg x hx).resolve_right fun h3 ↦ hxt (Finset.mem_filter.2 ⟨hx, h3⟩)
    have hle : bondDegree C x ≤ bondDegree J x :=
      Finset.card_le_card (Finset.filter_subset_filter _ hC.1)
    have h01 : bondDegree C x = 0 ∨ bondDegree C x = 1 := by omega
    rcases h01 with h | h <;> simp [h]

/-- **TAp5** (l.2730-2734): for a prefix `C` compatible with the local orders,
`Σ_{e ∈ C} α_e = |∂C|/2` (an initial segment of length `0, 1, 2, 3` at a trivalent vertex
contributes `0, 1/2, 0, 1/2`). -/
theorem combQA_prefix_alpha {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {C : Finset Bond} (hC : combQA_IsPrefix J S ord C) :
    ∑ e ∈ C, combQA_alpha2 J S ord e = (oddSites C).card ∧
      ∑ e ∈ C, combQA_alpha J S ord e = ((oddSites C).card / 2 : ℕ) := by
  have hsub : oddSites C ⊆ S := (oddSites_subset_sitesOf C).trans
    ((sitesOf_mono hC.1).trans (sitesOf_eq_of_isOddSpanTree hJ).le)
  have hsum : ∑ e ∈ C, combQA_alpha2 J S ord e = (oddSites C).card := by
    rw [combQA_ord_sum_alpha2 hJ ord hC.1,
      Finset.sum_congr rfl fun x hx ↦ combQA_ord_site_sum_prefix hdeg hord hC hx,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  refine ⟨hsum, ?_⟩
  have h1 := combQA_ord_two_mul_sum_alpha J S ord C
  rw [hsum] at h1
  omega

/-- **TAp5** (l.2735-2737): `U_C = ζ^{|∂C|/2}` for the specialisation `v_e = ζ^{α_e}` and a
prefix `C` compatible with the local orders. -/
theorem combQA_prefix_weight {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {C : Finset Bond} (hC : combQA_IsPrefix J S ord C)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∏ e ∈ C, ζ ^ combQA_alpha J S ord e = ζ ^ ((oddSites C).card / 2) := by
  rw [combQA_ord_prod_zpow hζ, (combQA_prefix_alpha hJ hdeg hord hC).2, zpow_natCast]

open Classical in
/-- The cut `D_a` of the comparison arc `e → e'`: the bonds of `J` in the component of the tail
`e` of the comparison graph with the edge of the arc removed. -/
noncomputable def combQA_arcCut (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond)
    (e e' : Bond) : Finset Bond :=
  J.filter fun z ↦ ((combQA_compGraph J S ord).deleteEdges {s(e, e')}).Reachable e z

/-! ### Auxiliary lemmas: the arc cuts and the branches -/

section OrdCuts

variable {J : Finset Bond} {S : Finset Site} {ord : Site → Fin 3 → Bond}

/-- A vertex property preserved along the edges of a graph is preserved by reachability. -/
theorem combQA_ord_reach_invariant {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hP : ∀ a b, G.Adj a b → (P a ↔ P b)) {a b : V} (h : G.Reachable a b) : P a ↔ P b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hP _ _ hadj).trans ih

/-- Removing the edge `{p, q}` from a graph leaves every vertex that was joined to `p` joined to
`p` or to `q`. -/
theorem combQA_ord_reach_deleteEdge {V : Type*} (G : SimpleGraph V) (p q : V) {u z : V}
    (h : G.Reachable u z)
    (hu : (G.deleteEdges {s(p, q)}).Reachable p u ∨ (G.deleteEdges {s(p, q)}).Reachable q u) :
    (G.deleteEdges {s(p, q)}).Reachable p z ∨ (G.deleteEdges {s(p, q)}).Reachable q z := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    apply ih
    by_cases he : s(a, b) = s(p, q)
    · rcases Sym2.eq_iff.1 he with ⟨-, hb⟩ | ⟨-, hb⟩
      · rw [hb]
        exact Or.inr (SimpleGraph.Reachable.refl _)
      · rw [hb]
        exact Or.inl (SimpleGraph.Reachable.refl _)
    · have hadj2 : (G.deleteEdges {s(p, q)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, he⟩
      rcases hu with h1 | h1
      · exact Or.inl (h1.trans hadj2.reachable)
      · exact Or.inr (h1.trans hadj2.reachable)

/-- The bonds of `J` meeting the branch of `J` at `v` through the bond `b`: the bond `b` itself
and the bonds of `J` joining two sites of the branch. -/
noncomputable def combQA_ord_branchBonds (J : Finset Bond) (v : Site) (b : Bond) :
    Finset Bond :=
  J.filter fun c ↦ c.1 ∈ combA_branch J v b ∨ c.1 + unitVec c.2 ∈ combA_branch J v b

/-- Membership in the bonds meeting a branch. -/
theorem combQA_ord_mem_branchBonds {v : Site} {b c : Bond} :
    c ∈ combQA_ord_branchBonds J v b ↔
      c ∈ J ∧ (c.1 ∈ combA_branch J v b ∨ c.1 + unitVec c.2 ∈ combA_branch J v b) :=
  Finset.mem_filter

/-- The bonds meeting a branch are bonds of `J`. -/
theorem combQA_ord_branchBonds_subset (J : Finset Bond) (v : Site) (b : Bond) :
    combQA_ord_branchBonds J v b ⊆ J :=
  Finset.filter_subset _ _

/-- A bond of `J` that does not meet `v` has both ends or no end in a given branch at `v`. -/
theorem combQA_ord_branch_closed {v : Site} (b : Bond) {c : Bond} (hc : c ∈ J)
    (hcv : ¬ (c.1 = v ∨ c.1 + unitVec c.2 = v)) :
    c.1 ∈ combA_branch J v b ↔ c.1 + unitVec c.2 ∈ combA_branch J v b := by
  classical
  have hcd : c ∈ combA_del J v := Finset.mem_filter.2 ⟨hc, hcv⟩
  have h1 : c.1 ∈ sitesOf J := (mem_sitesOf_iff J _).2 ⟨c, hc, Or.inl rfl⟩
  have h2 : c.1 + unitVec c.2 ∈ sitesOf J := (mem_sitesOf_iff J _).2 ⟨c, hc, Or.inr rfl⟩
  rw [combA_branch, Finset.mem_filter, Finset.mem_filter]
  simp only [h1, h2, true_and]
  exact reachable_fst_iff_of_endpoint hcd (Or.inr rfl)

/-- A bond of `J` at a site `x ≠ v` meets a branch at `v` iff `x` lies in the branch. -/
theorem combQA_ord_mem_branchBonds_iff {v : Site} {b : Bond}
    (hvb : v ∉ combA_branch J v b) {x : Site} (hxv : x ≠ v) {a : Bond} (ha : a ∈ J)
    (hax : a.1 = x ∨ a.1 + unitVec a.2 = x) :
    a ∈ combQA_ord_branchBonds J v b ↔ x ∈ combA_branch J v b := by
  rw [combQA_ord_mem_branchBonds]
  by_cases hav : a.1 = v ∨ a.1 + unitVec a.2 = v
  · rcases hax with h1 | h1 <;> rcases hav with h2 | h2
    · exact absurd (h1.symm.trans h2) hxv
    · rw [h2, h1]
      simp only [ha, hvb, or_false, true_and]
    · rw [h1, h2]
      simp only [ha, hvb, false_or, true_and]
    · exact absurd (h1.symm.trans h2) hxv
  · have hcl := combQA_ord_branch_closed b ha hav
    have hx : x ∈ combA_branch J v b ↔ a.1 ∈ combA_branch J v b := by
      rcases hax with h1 | h1
      · rw [h1]
      · rw [hcl, h1]
    rw [hx]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact hcl.2 h
    · exact fun h ↦ ⟨ha, Or.inl h⟩

/-- At a trivalent vertex `v`, the bond `ord v j` meets the branch through `ord v i` iff
`j = i`. -/
theorem combQA_ord_mem_branchBonds_ord (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S)
    (i j : Fin 3) : ord v j ∈ combQA_ord_branchBonds J v (ord v i) ↔ j = i := by
  classical
  have hdeg3 : ∀ x ∈ S, bondDegree J x ≤ 3 := fun x hx ↦ by
    rcases hdeg x hx with h | h <;> omega
  obtain ⟨h1, h2⟩ := combA_branch_props _ J S rfl hJ hdeg3 v hv
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  obtain ⟨hjJ, hjv⟩ := combQA_ord_mem hord hv j
  have hinc : ∀ k, ord v k ∈ combA_incident J v := fun k ↦
    combA_mem_incident.2 (combQA_ord_mem hord hv k)
  have hvi : v ∉ combA_branch J v (ord v i) := (h1 _ (hinc i)).2
  have hym := combA_far_meets hjv
  have hyv := combA_far_ne hjv
  have hyS : combA_far v (ord v j) ∈ S := by
    rw [← hS]
    exact (mem_sitesOf_iff J _).2 ⟨ord v j, hjJ, hym⟩
  have hyj : combA_far v (ord v j) ∈ combA_branch J v (ord v j) := by
    rw [combA_branch, Finset.mem_filter]
    exact ⟨hS ▸ hyS, SimpleGraph.Reachable.refl _⟩
  rw [combQA_ord_mem_branchBonds_iff hvi hyv hjJ hym]
  obtain ⟨c, -, huniq⟩ := h2 _ hyS hyv
  constructor
  · intro hyi
    exact (hord v hv).1 ((huniq _ ⟨hinc j, hyj⟩).trans (huniq _ ⟨hinc i, hyi⟩).symm)
  · rintro rfl
    exact hyj

/-- Along a comparison arc, membership in the bonds meeting the branch through `ord v i` at the
trivalent vertex `v` can change only on an arc at `v` containing `ord v i`. -/
theorem combQA_ord_arc_branchBonds (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S)
    (i : Fin 3) {a b : Bond} (hab : (a, b) ∈ combQA_arcs J S ord) :
    (a ∈ combQA_ord_branchBonds J v (ord v i) ↔ b ∈ combQA_ord_branchBonds J v (ord v i)) ∨
      (a = ord v 0 ∧ b = ord v 1 ∧ i ≠ 2) ∨ (a = ord v 1 ∧ b = ord v 2 ∧ i ≠ 0) := by
  have hm := combQA_ord_mem_branchBonds_ord hJ hdeg hord hv i
  obtain ⟨w, hw, h⟩ := combQA_ord_mem_arcs.1 hab
  by_cases hwv : w = v
  · rw [hwv] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      by_cases hi : i = 2
      · left
        rw [h.1, h.2, hm, hm, hi]
        decide
      · exact Or.inr (Or.inl ⟨h.1, h.2, hi⟩)
    · simp only [Prod.mk.injEq] at h
      by_cases hi : i = 0
      · left
        rw [h.1, h.2, hm, hm, hi]
        decide
      · exact Or.inr (Or.inr ⟨h.1, h.2, hi⟩)
  · left
    have hdeg3 : ∀ x ∈ S, bondDegree J x ≤ 3 := fun x hx ↦ by
      rcases hdeg x hx with h | h <;> omega
    obtain ⟨h1, -⟩ := combA_branch_props _ J S rfl hJ hdeg3 v hv
    have hvi : v ∉ combA_branch J v (ord v i) :=
      (h1 _ (combA_mem_incident.2 (combQA_ord_mem hord hv i))).2
    have key : ∀ k, ord w k ∈ combQA_ord_branchBonds J v (ord v i) ↔
        w ∈ combA_branch J v (ord v i) := fun k ↦
      combQA_ord_mem_branchBonds_iff hvi hwv (combQA_ord_mem hord hw k).1
        (combQA_ord_mem hord hw k).2
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2, key, key]
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2, key, key]

/-- With the edge of the arc `e₁(v) → e₂(v)` removed, the comparison graph does not leave the
bonds meeting the branch of `e₁(v)`; with the edge of `e₂(v) → e₃(v)` removed, it does not leave
the bonds meeting the branch of `e₃(v)`. -/
theorem combQA_ord_cut_invariant (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S) :
    (∀ a b, ((combQA_compGraph J S ord).deleteEdges {s(ord v 0, ord v 1)}).Adj a b →
        (a ∈ combQA_ord_branchBonds J v (ord v 0) ↔
          b ∈ combQA_ord_branchBonds J v (ord v 0))) ∧
      ∀ a b, ((combQA_compGraph J S ord).deleteEdges {s(ord v 1, ord v 2)}).Adj a b →
        (a ∈ combQA_ord_branchBonds J v (ord v 2) ↔
          b ∈ combQA_ord_branchBonds J v (ord v 2)) := by
  constructor
  · intro a b hab
    rw [SimpleGraph.deleteEdges_adj, combQA_ord_adj_iff hord] at hab
    obtain ⟨harc, hdel⟩ := hab
    rcases harc with h | h
    · rcases combQA_ord_arc_branchBonds hJ hdeg hord hv 0 h with h1 | ⟨h1, h2, -⟩ | ⟨-, -, h1⟩
      · exact h1
      · rw [h1, h2] at hdel
        exact absurd (Set.mem_singleton _) hdel
      · exact absurd rfl h1
    · rcases combQA_ord_arc_branchBonds hJ hdeg hord hv 0 h with h1 | ⟨h1, h2, -⟩ | ⟨-, -, h1⟩
      · exact h1.symm
      · rw [h1, h2] at hdel
        exact absurd (Set.mem_singleton_iff.2 Sym2.eq_swap) hdel
      · exact absurd rfl h1
  · intro a b hab
    rw [SimpleGraph.deleteEdges_adj, combQA_ord_adj_iff hord] at hab
    obtain ⟨harc, hdel⟩ := hab
    rcases harc with h | h
    · rcases combQA_ord_arc_branchBonds hJ hdeg hord hv 2 h with h1 | ⟨-, -, h1⟩ | ⟨h1, h2, -⟩
      · exact h1
      · exact absurd rfl h1
      · rw [h1, h2] at hdel
        exact absurd (Set.mem_singleton _) hdel
    · rcases combQA_ord_arc_branchBonds hJ hdeg hord hv 2 h with h1 | ⟨-, -, h1⟩ | ⟨h1, h2, -⟩
      · exact h1.symm
      · exact absurd rfl h1
      · rw [h1, h2] at hdel
        exact absurd (Set.mem_singleton_iff.2 Sym2.eq_swap) hdel

/-- The cut of the arc `e₁(v) → e₂(v)` is the set of bonds meeting the branch of `e₁(v)`, and
the cut of the arc `e₂(v) → e₃(v)` is the complement in `J` of the set of bonds meeting the
branch of `e₃(v)`. -/
theorem combQA_ord_arcCut_eq (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S) :
    combQA_arcCut J S ord (ord v 0) (ord v 1) = combQA_ord_branchBonds J v (ord v 0) ∧
      combQA_arcCut J S ord (ord v 1) (ord v 2) =
        J \ combQA_ord_branchBonds J v (ord v 2) := by
  classical
  obtain ⟨inv0, inv2⟩ := combQA_ord_cut_invariant hJ hdeg hord hv
  have hmem := combQA_ord_mem_branchBonds_ord hJ hdeg hord hv
  have hreach : ∀ {a z : Bond}, a ∈ J → z ∈ J →
      (combQA_compGraph J S ord).Reachable a z := fun ha hz ↦
    (combQA_ord_reach hJ hdeg hord ha hz).map (SimpleGraph.Embedding.induce _).toHom
  constructor
  · ext z
    rw [combQA_arcCut, Finset.mem_filter]
    constructor
    · rintro ⟨-, hr⟩
      exact (combQA_ord_reach_invariant inv0 hr).1 ((hmem 0 0).2 rfl)
    · intro hz
      have hzJ : z ∈ J := (combQA_ord_mem_branchBonds.1 hz).1
      refine ⟨hzJ, ?_⟩
      rcases combQA_ord_reach_deleteEdge _ (ord v 0) (ord v 1)
        (hreach (combQA_ord_mem hord hv 0).1 hzJ) (Or.inl (SimpleGraph.Reachable.refl _))
        with h | h
      · exact h
      · exact absurd ((hmem 0 1).1 ((combQA_ord_reach_invariant inv0 h).2 hz)) (by decide)
  · ext z
    rw [combQA_arcCut, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hzJ, hr⟩
      refine ⟨hzJ, fun hz ↦ ?_⟩
      exact absurd ((hmem 2 1).1 ((combQA_ord_reach_invariant inv2 hr).2 hz)) (by decide)
    · rintro ⟨hzJ, hz⟩
      refine ⟨hzJ, ?_⟩
      rcases combQA_ord_reach_deleteEdge _ (ord v 1) (ord v 2)
        (hreach (combQA_ord_mem hord hv 1).1 hzJ) (Or.inl (SimpleGraph.Reachable.refl _))
        with h | h
      · exact h
      · exact absurd ((combQA_ord_reach_invariant inv2 h).1 ((hmem 2 2).2 rfl)) hz

/-- The exponents `2 α_e` of the bonds meeting the branch through `ord v i`, `i ≠ 1`, at a
trivalent vertex `v` add up to the number of sites of the branch plus one: every site of the
branch contributes `1`, and so does `v`. -/
theorem combQA_ord_sum_branchBonds (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S)
    {i : Fin 3} (hi : i ≠ 1) :
    ∑ e ∈ combQA_ord_branchBonds J v (ord v i), combQA_alpha2 J S ord e =
      ((combA_branch J v (ord v i)).card + 1 : ℕ) := by
  classical
  have hdeg3 : ∀ x ∈ S, bondDegree J x ≤ 3 := fun x hx ↦ by
    rcases hdeg x hx with h | h <;> omega
  obtain ⟨h1, -⟩ := combA_branch_props _ J S rfl hJ hdeg3 v hv
  have hvB : v ∉ combA_branch J v (ord v i) :=
    (h1 _ (combA_mem_incident.2 (combQA_ord_mem hord hv i))).2
  have hBS : combA_branch J v (ord v i) ⊆ S := combA_branch_subset hJ v _
  have hvS : v ∈ S := (Finset.mem_filter.1 hv).1
  have hDJ := combQA_ord_branchBonds_subset J v (ord v i)
  have h02 : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  have hsite : ∀ x ∈ S,
      ∑ e ∈ combA_incident (combQA_ord_branchBonds J v (ord v i)) x,
        combQA_halfSign J S ord x e =
      if x ∈ insert v (combA_branch J v (ord v i)) then 1 else 0 := by
    intro x hx
    by_cases hxv : x = v
    · rw [hxv, combQA_ord_site_sum_tri hord hv hDJ]
      simp only [combQA_ord_mem_branchBonds_ord hJ hdeg hord hv, Finset.mem_insert_self,
        ↓reduceIte]
      rcases h02 i hi with h | h <;> rw [h] <;> simp
    · have hinc : combA_incident (combQA_ord_branchBonds J v (ord v i)) x =
          if x ∈ combA_branch J v (ord v i) then combA_incident J x else ∅ := by
        ext a
        split_ifs with hxB
        · simp only [combA_mem_incident]
          constructor
          · rintro ⟨ha, hax⟩
            exact ⟨hDJ ha, hax⟩
          · rintro ⟨ha, hax⟩
            exact ⟨(combQA_ord_mem_branchBonds_iff hvB hxv ha hax).2 hxB, hax⟩
        · simp only [combA_mem_incident, Finset.notMem_empty, iff_false, not_and]
          intro ha hax
          exact hxB ((combQA_ord_mem_branchBonds_iff hvB hxv (hDJ ha) hax).1 ha)
      rw [hinc]
      by_cases hxB : x ∈ combA_branch J v (ord v i)
      · simp only [hxB, ↓reduceIte, Finset.mem_insert, or_true]
        exact combQA_ord_site_sum_one hdeg hord hx
      · simp only [hxB, ↓reduceIte, Finset.mem_insert, hxv, or_self, Finset.sum_empty]
  rw [combQA_ord_sum_alpha2 hJ ord hDJ, Finset.sum_congr rfl hsite, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.insert_subset hvS hBS),
    Finset.card_insert_of_notMem hvB]

end OrdCuts

/-- **TAp5** (l.2742-2751), the two arc cuts at a trivalent vertex `v` ordered as
`(e_i, e_j, e_k)`: the cut of `e_i → e_j` is the branch `i` with its incident bond, with
`Σ α = t_i`; the cut of `e_j → e_k` is the complement of the branch `k` with its incident bond,
with `Σ α = r - t_k`. Here `2 t_a = b_a + 1` with `b_a` the number of sites of the branch. -/
theorem combQA_arc_alpha {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S) :
    ∑ z ∈ combQA_arcCut J S ord (ord v 0) (ord v 1), combQA_alpha2 J S ord z =
        ((combA_branch J v (ord v 0)).card + 1 : ℕ) ∧
      ∑ z ∈ combQA_arcCut J S ord (ord v 1) (ord v 2), combQA_alpha2 J S ord z =
        2 * (r : ℤ) - ((combA_branch J v (ord v 2)).card + 1 : ℕ) := by
  classical
  obtain ⟨hc0, hc2⟩ := combQA_ord_arcCut_eq hJ hdeg hord hv
  constructor
  · rw [hc0, combQA_ord_sum_branchBonds hJ hdeg hord hv (by decide)]
  · rw [hc2, Finset.sum_sdiff_eq_sub (combQA_ord_branchBonds_subset J v _),
      combQA_ord_sum_alpha2_tree hJ hdeg hord,
      combQA_ord_sum_branchBonds hJ hdeg hord hv (by decide), hS]
    push_cast
    ring

/-- **TAp5** (l.2742-2747): for a primitive `r`-th root of unity `ζ` and the specialisation
`v_e = ζ^{α_e}`, the two arc cut products at a trivalent vertex ordered as `(e_i, e_j, e_k)` are
`U_{i→j} = ζ^{t_i}` and `U_{j→k} = ζ^{-t_k}`. -/
theorem combQA_arc_weight {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {v : Site} (hv : v ∈ combA_trivalent J S) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ∏ z ∈ combQA_arcCut J S ord (ord v 0) (ord v 1), ζ ^ combQA_alpha J S ord z =
        ζ ^ (((combA_branch J v (ord v 0)).card + 1) / 2) ∧
      ∏ z ∈ combQA_arcCut J S ord (ord v 1) (ord v 2), ζ ^ combQA_alpha J S ord z =
        (ζ ^ (((combA_branch J v (ord v 2)).card + 1) / 2))⁻¹ := by
  have hJc := hJ.2.1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨h0, h2⟩ := combQA_arc_alpha hJ hS hdeg hord hv
  have e0 := combQA_ord_two_mul_sum_alpha J S ord (combQA_arcCut J S ord (ord v 0) (ord v 1))
  have e2 := combQA_ord_two_mul_sum_alpha J S ord (combQA_arcCut J S ord (ord v 1) (ord v 2))
  rw [h0] at e0
  rw [h2] at e2
  constructor
  · have hsum : ∑ z ∈ combQA_arcCut J S ord (ord v 0) (ord v 1), combQA_alpha J S ord z =
        ((((combA_branch J v (ord v 0)).card + 1) / 2 : ℕ) : ℤ) := by omega
    rw [combQA_ord_prod_zpow hζ0, hsum, zpow_natCast]
  · have hsum : ∑ z ∈ combQA_arcCut J S ord (ord v 1) (ord v 2), combQA_alpha J S ord z =
        (r : ℤ) - ((((combA_branch J v (ord v 2)).card + 1) / 2 : ℕ) : ℤ) := by omega
    rw [combQA_ord_prod_zpow hζ0, hsum, zpow_sub₀ hζ0, zpow_natCast, zpow_natCast,
      hζ.pow_eq_one, one_div]

end Ising3D
