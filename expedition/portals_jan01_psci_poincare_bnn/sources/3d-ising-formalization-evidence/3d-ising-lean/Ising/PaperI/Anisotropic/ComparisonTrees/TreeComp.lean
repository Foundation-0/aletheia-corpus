import Ising.PaperI.Anisotropic.Transfer.TreeOrder
import Ising.PaperI.Anisotropic.Transfer.GapProduct

/-!
# The gap product and the block grouping on the comparison tree (audit gap G1(a), G1(b))

`manuscript/ising_obstructions_combined.tex`, l.2668-2720 (proof of Lemma
`aniso:tree-amplitude`). The abstract statements TAp3 (`combQA_gap_product`) and TAp4
(`combQA_block_grouping`, `combQA_cut_identity`) of `CombQAGapProduct.lean` are stated for an
oriented tree on a finite type `V`. Here they are instantiated on the comparison tree of TAp2
(`combQA_compGraph_isTree`, `CombQATreeOrder.lean`): `J` is an all-odd tree on `2r` sites with
degrees `1` or `3`, `ord` a family of local orders, `V = ↥J` (the edge-events),

* `combQ2A_tree_graph`: the comparison graph restricted to the bonds of `J`, a tree
  (`combQ2A_tree_graph_isTree`), oriented by the comparison arcs `combQ2A_tree_arcsV`
  (`combQ2A_tree_isOrientation`);
* `combQ2A_tree_eps lab a = 1_{label(e) > label(e')}` for an arc `a : e → e'` and edge labels
  `lab` (l.2681-2683), `combQ2A_tree_epsV` its version on `V × V`.

Results:

* `combQ2A_tree_tailSide_map`, `combQ2A_tree_cutProd` (G1(a)): the two definitions of the cut
  `D_a` agree: the tail side `combQA_tailSide` of TAp3/TAp4 on the comparison tree is the arc cut
  `combQA_arcCut` of TAp5, hence `U_a = ∏_{e ∈ D_a} v_e` is the same in both places.
* `combQ2A_tree_isIdeal_iff` (l.2711): a set of edges is an order ideal of the comparison
  orientation iff it is a prefix compatible with the local orders (`combQA_IsPrefix`);
  `combQ2A_tree_cut_identity`, `combQ2A_tree_cut_lt_one` (l.2711-2716): the cut identity
  `U_C = ∏_{a leaves C} U_a` and `0 < U_C < 1` on the domain, on the comparison tree.
* `combQ2A_tree_realises_iff` (G1(b), l.2677-2684): an integer time assignment `T` realises the
  local orders with ties broken by increasing edge label (`combQ2A_tree_Realises`: at every
  trivalent vertex the keys `(T_e, label(e))` increase lexicographically along the local order)
  iff its gap along every comparison arc `a : e → e'` satisfies `T_{e'} - T_e ≥ ε_a`.
* `combQ2A_tree_gap_product` (G1(a), eq. `aniso:gap-product` on the comparison tree): for
  positive `v` with `∏_e v_e = 1` and all `U_a < 1`, the sum of `∏_e v_e^{-T_e}` over the time
  assignments anchored at `e₀` that realise the local orders is `∏_a U_a^{ε_a} / (1 - U_a)`.
* `combQ2A_tree_block_grouping` (G1(a), TAp4 on the comparison tree): over any field, the sum
  over the ordered equal-time block partitions compatible with the local orders and labels of
  the prefix factors `U_C / (1 - U_C)` is `∏_a U_a^{ε_a} / (1 - U_a)`.
* `combQ2A_tree_same_sum` (l.2717-2719): on the real domain both are the same sum: the series of
  `combQ2A_tree_gap_product` has the block sum as its value.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The label indicator `ε_a = 1_{label(e) > label(e')}` of a comparison arc `a : e → e'`. -/
def combQ2A_tree_eps (lab : Bond → ℤ) (a : Bond × Bond) : ℕ :=
  if lab a.2 < lab a.1 then 1 else 0

/-- The label indicator on pairs of edge-events (elements of `↥J`). -/
def combQ2A_tree_epsV (J : Finset Bond) (lab : Bond → ℤ) (p : J × J) : ℕ :=
  combQ2A_tree_eps lab (p.1.1, p.2.1)

/-- The comparison arcs as pairs of edge-events (elements of `↥J`). -/
def combQ2A_tree_arcsV (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) :
    Finset (J × J) :=
  Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ combQA_arcs J S ord

/-- The comparison graph on the edge-events: the comparison graph of `CombQATreeOrder.lean`
restricted to the bonds of `J` (definitionally its induced graph on `J`). -/
def combQ2A_tree_graph (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond) :
    SimpleGraph J :=
  (combQA_compGraph J S ord).comap Subtype.val

/-- `T` realises the local orders `ord` with ties broken by increasing edge label: at every
trivalent vertex `v` the keys `(T_e, label(e))` of `ord v 0, ord v 1, ord v 2` increase strictly
in the lexicographic order. -/
def combQ2A_tree_Realises (J : Finset Bond) (S : Finset Site) (ord : Site → Fin 3 → Bond)
    (lab T : Bond → ℤ) : Prop :=
  ∀ v ∈ combA_trivalent J S, StrictMono fun i : Fin 3 ↦ toLex (T (ord v i), lab (ord v i))

/-- The time assignment on the bonds extending a time assignment `T` of the edge-events by `0`
off `J`. -/
def combQ2A_tree_ext (J : Finset Bond) (T : J → ℤ) (b : Bond) : ℤ :=
  if h : b ∈ J then T ⟨b, h⟩ else 0

/-- The label indicator is at most one. -/
theorem combQ2A_tree_eps_le_one (lab : Bond → ℤ) (a : Bond × Bond) :
    combQ2A_tree_eps lab a ≤ 1 := by
  unfold combQ2A_tree_eps
  split_ifs <;> omega

/-- A strictly monotone map on `Fin 3` is one with `f 0 < f 1 < f 2`. -/
theorem combQ2A_tree_strictMono_three {α : Type*} [Preorder α] (f : Fin 3 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

/-- The lexicographic comparison of the keys `(T, label)` of two bonds with different labels is
the gap condition with the label indicator. -/
theorem combQ2A_tree_key_lt_iff {lab : Bond → ℤ} {x y : Bond} (h : lab x ≠ lab y)
    (T : Bond → ℤ) :
    toLex (T x, lab x) < toLex (T y, lab y) ↔
      (combQ2A_tree_eps lab (x, y) : ℤ) ≤ T y - T x := by
  rw [Prod.Lex.toLex_lt_toLex]
  unfold combQ2A_tree_eps
  simp only
  split_ifs with hl
  · push_cast
    constructor
    · rintro (h1 | ⟨_, h2⟩) <;> omega
    · intro h1
      left
      omega
  · push_cast
    constructor
    · rintro (h1 | ⟨h1, _⟩) <;> omega
    · intro h1
      rcases lt_or_eq_of_le (show T x ≤ T y by omega) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, lt_of_le_of_ne (not_lt.1 hl) h⟩

/-- The edge-events of `J`, mapped to the bonds, are the bonds of `J`. -/
theorem combQ2A_tree_univ_map (J : Finset Bond) :
    (Finset.univ : Finset J).map (Function.Embedding.subtype (· ∈ J)) = J := by
  rw [Finset.univ_eq_attach, Finset.attach_map_val]

section Comp

variable {J : Finset Bond} {S : Finset Site} {ord : Site → Fin 3 → Bond}

/-- Both ends of a comparison arc are bonds of `J`. -/
theorem combQ2A_tree_arc_mem (hord : combQA_IsLocalOrder J S ord) {a : Bond × Bond}
    (ha : a ∈ combQA_arcs J S ord) : a.1 ∈ J ∧ a.2 ∈ J := by
  obtain ⟨v, hv, rfl | rfl⟩ := combQA_ord_mem_arcs.1 ha
  · exact ⟨(combQA_ord_mem hord hv 0).1, (combQA_ord_mem hord hv 1).1⟩
  · exact ⟨(combQA_ord_mem hord hv 1).1, (combQA_ord_mem hord hv 2).1⟩

/-- Both ends of an edge of the comparison graph are bonds of `J`. -/
theorem combQ2A_tree_adj_mem (hord : combQA_IsLocalOrder J S ord) {x y : Bond}
    (h : (combQA_compGraph J S ord).Adj x y) : x ∈ J ∧ y ∈ J := by
  rcases (combQA_ord_adj_iff hord x y).1 h with h | h
  · exact combQ2A_tree_arc_mem hord h
  · exact (combQ2A_tree_arc_mem hord h).symm

/-- Membership in the comparison arcs on the edge-events. -/
theorem combQ2A_tree_mem_arcsV {p : J × J} :
    p ∈ combQ2A_tree_arcsV J S ord ↔ (p.1.1, p.2.1) ∈ combQA_arcs J S ord := by
  simp [combQ2A_tree_arcsV]

/-- **TAp2 on the edge-events**: the comparison graph on the bonds of `J` is a tree. -/
theorem combQ2A_tree_graph_isTree {r : ℕ} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) : (combQ2A_tree_graph J S ord).IsTree :=
  (combQA_compGraph_isTree hJ hS hdeg hord).1

/-- The comparison arcs orient the comparison tree: every edge carries exactly one arc. -/
theorem combQ2A_tree_isOrientation {r : ℕ} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) :
    combQA_IsOrientation (combQ2A_tree_graph J S ord) (combQ2A_tree_arcsV J S ord) := by
  refine ⟨fun x y ↦ ?_, fun x y hxy hyx ↦ ?_⟩
  · rw [combQ2A_tree_graph, SimpleGraph.comap_adj, combQA_ord_adj_iff hord,
      combQ2A_tree_mem_arcsV, combQ2A_tree_mem_arcsV]
  · rw [combQ2A_tree_mem_arcsV] at hxy hyx
    exact ((combQA_compGraph_isTree hJ hS hdeg hord).2.2.2.1 _ hxy).2.2 hyx

/-- An edge `s(x, y)` of edge-events is the edge `s(a₁, a₂)` iff the underlying bonds form the
same edge. -/
theorem combQ2A_tree_sym2_val_iff {x y a b : J} :
    s(x.1, y.1) = s(a.1, b.1) ↔ s(x, y) = s(a, b) := by
  simp only [Sym2.eq_iff, Subtype.ext_iff]

/-- Membership in the tail side `D_a` of TAp3/TAp4 on the comparison tree is membership in the
arc cut `D_a` of TAp5. -/
theorem combQ2A_tree_mem_tailSide (hord : combQA_IsLocalOrder J S ord) (a : J × J) (z : J) :
    z ∈ combQA_tailSide (combQ2A_tree_graph J S ord) a ↔
      z.1 ∈ combQA_arcCut J S ord a.1.1 a.2.1 := by
  classical
  rw [combQA_gap_mem_tailSide, combQA_arcCut, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨z.2, ?_⟩
    let φ : (combQ2A_tree_graph J S ord).deleteEdges {s(a.1, a.2)} →g
        (combQA_compGraph J S ord).deleteEdges {s(a.1.1, a.2.1)} :=
      { toFun := Subtype.val
        map_rel' := by
          intro x y hxy
          rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          rw [Set.mem_singleton_iff, combQ2A_tree_sym2_val_iff]
          exact hxy.2 }
    exact h.map φ
  · rintro ⟨-, h⟩
    obtain ⟨p⟩ := h
    have key : ∀ (x y : Bond)
        (p : ((combQA_compGraph J S ord).deleteEdges {s(a.1.1, a.2.1)}).Walk x y) (hx : x ∈ J),
        ∃ hy : y ∈ J, ((combQ2A_tree_graph J S ord).deleteEdges {s(a.1, a.2)}).Reachable
          ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y p
      induction p with
      | nil => exact fun hx ↦ ⟨hx, SimpleGraph.Reachable.refl _⟩
      | @cons x w y hxw p ih =>
        intro hx
        rw [SimpleGraph.deleteEdges_adj] at hxw
        have hw := (combQ2A_tree_adj_mem hord hxw.1).2
        obtain ⟨hy, hr⟩ := ih hw
        refine ⟨hy, SimpleGraph.Reachable.trans ?_ hr⟩
        refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hxw.1, ?_⟩
        rw [Set.mem_singleton_iff, ← combQ2A_tree_sym2_val_iff]
        exact hxw.2
    obtain ⟨_, hr⟩ := key _ _ p a.1.2
    exact hr

/-- **G1(a): the two definitions of `D_a` agree.** On the comparison tree, the tail side
`combQA_tailSide` of TAp3/TAp4 (the component of the tail after removing the arc), mapped to the
bonds, is the arc cut `combQA_arcCut` of TAp5. -/
theorem combQ2A_tree_tailSide_map (hord : combQA_IsLocalOrder J S ord) (a : J × J) :
    (combQA_tailSide (combQ2A_tree_graph J S ord) a).map (Function.Embedding.subtype (· ∈ J)) =
      combQA_arcCut J S ord a.1.1 a.2.1 := by
  classical
  ext z
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (combQ2A_tree_mem_tailSide hord a w).1 hw
  · intro hz
    have hzJ : z ∈ J := (Finset.mem_filter.1 hz).1
    exact ⟨⟨z, hzJ⟩, (combQ2A_tree_mem_tailSide hord a ⟨z, hzJ⟩).2 hz, rfl⟩

/-- The cut products agree: `combQA_cutProd` of TAp3/TAp4 on the comparison tree, for weights
`v` on the bonds, is the product of `v` over the arc cut of TAp5. -/
theorem combQ2A_tree_cutProd {M : Type*} [CommMonoid M] (hord : combQA_IsLocalOrder J S ord)
    (v : Bond → M) (a : J × J) :
    combQA_cutProd (combQ2A_tree_graph J S ord) (fun e ↦ v e.1) a =
      ∏ z ∈ combQA_arcCut J S ord a.1.1 a.2.1, v z := by
  rw [← combQ2A_tree_tailSide_map hord a, Finset.prod_map, combQA_cutProd]
  rfl

/-- Products over the comparison arcs on the edge-events are products over the comparison
arcs. -/
theorem combQ2A_tree_prod_arcsV {M : Type*} [CommMonoid M] (hord : combQA_IsLocalOrder J S ord)
    (F : Bond × Bond → M) :
    ∏ p ∈ combQ2A_tree_arcsV J S ord, F (p.1.1, p.2.1) = ∏ a ∈ combQA_arcs J S ord, F a := by
  classical
  rw [← Finset.prod_image (s := combQ2A_tree_arcsV J S ord) (g := fun p : J × J ↦ (p.1.1, p.2.1))
    (f := F)]
  · congr 1
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact combQ2A_tree_mem_arcsV.1 hp
    · intro ha
      obtain ⟨h1, h2⟩ := combQ2A_tree_arc_mem hord ha
      exact ⟨(⟨a.1, h1⟩, ⟨a.2, h2⟩), combQ2A_tree_mem_arcsV.2 ha, rfl⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- (l.2711) A set of edge-events is an order ideal of the comparison orientation iff, as a set
of bonds, it is a prefix compatible with the local orders. -/
theorem combQ2A_tree_isIdeal_iff (hord : combQA_IsLocalOrder J S ord) (C : Finset J) :
    combQA_gap_IsIdeal (combQ2A_tree_arcsV J S ord) C ↔
      combQA_IsPrefix J S ord (C.map (Function.Embedding.subtype (· ∈ J))) := by
  have hmem : ∀ b : Bond, b ∈ C.map (Function.Embedding.subtype (· ∈ J)) ↔
      ∃ h : b ∈ J, (⟨b, h⟩ : J) ∈ C := by
    intro b
    simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨h, hb⟩
      exact ⟨_, hb, rfl⟩
  constructor
  · intro hI
    refine ⟨fun b hb ↦ ((hmem b).1 hb).1, fun v hv ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
    · obtain ⟨hJ1, hC1⟩ := (hmem _).1 h1
      have h0 := (combQA_ord_mem hord hv 0).1
      have harc : ((⟨ord v 0, h0⟩, ⟨ord v 1, hJ1⟩) : J × J) ∈ combQ2A_tree_arcsV J S ord :=
        combQ2A_tree_mem_arcsV.2 (combQA_ord_mem_arcs.2 ⟨v, hv, Or.inl rfl⟩)
      exact (hmem _).2 ⟨h0, hI _ harc hC1⟩
    · obtain ⟨hJ2, hC2⟩ := (hmem _).1 h2
      have h1 := (combQA_ord_mem hord hv 1).1
      have harc : ((⟨ord v 1, h1⟩, ⟨ord v 2, hJ2⟩) : J × J) ∈ combQ2A_tree_arcsV J S ord :=
        combQ2A_tree_mem_arcsV.2 (combQA_ord_mem_arcs.2 ⟨v, hv, Or.inr rfl⟩)
      exact (hmem _).2 ⟨h1, hI _ harc hC2⟩
  · intro hP p hp h2
    obtain ⟨v, hv, h | h⟩ := combQA_ord_mem_arcs.1 (combQ2A_tree_mem_arcsV.1 hp)
    · simp only [Prod.mk.injEq] at h
      have hb : ord v 1 ∈ C.map (Function.Embedding.subtype (· ∈ J)) :=
        (hmem _).2 ⟨h.2 ▸ p.2.2, by simpa [← h.2] using h2⟩
      obtain ⟨_, hc⟩ := (hmem _).1 ((hP.2 v hv).1 hb)
      simpa [← h.1] using hc
    · simp only [Prod.mk.injEq] at h
      have hb : ord v 2 ∈ C.map (Function.Embedding.subtype (· ∈ J)) :=
        (hmem _).2 ⟨h.2 ▸ p.2.2, by simpa [← h.2] using h2⟩
      obtain ⟨_, hc⟩ := (hmem _).1 ((hP.2 v hv).2 hb)
      simpa [← h.1] using hc

/-- A prefix compatible with the local orders is the image of an order ideal of the comparison
orientation on the edge-events. -/
theorem combQ2A_tree_prefix_subtype (hord : combQA_IsLocalOrder J S ord) {C : Finset Bond}
    (hC : combQA_IsPrefix J S ord C) :
    (C.subtype (· ∈ J)).map (Function.Embedding.subtype (· ∈ J)) = C ∧
      combQA_gap_IsIdeal (combQ2A_tree_arcsV J S ord) (C.subtype (· ∈ J)) := by
  have hmap : (C.subtype (· ∈ J)).map (Function.Embedding.subtype (· ∈ J)) = C := by
    rw [Finset.subtype_map, Finset.filter_true_of_mem fun x hx ↦ hC.1 hx]
  exact ⟨hmap, (combQ2A_tree_isIdeal_iff hord _).2 (by rw [hmap]; exact hC)⟩

/-- **TAp4 cut identity on the comparison tree** (l.2711-2715). For weights `v` on the edges with
`∏_e v_e = 1` (in any commutative monoid) and a prefix `C` compatible with the local orders,
`U_C = ∏_{e ∈ C} v_e` is the product of the arc products `U_a` over the comparison arcs leaving
`C`. -/
theorem combQ2A_tree_cut_identity {M : Type*} [CommMonoid M] {r : ℕ} (hJ : IsOddSpanTree J S)
    (hS : S.card = 2 * r) (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) (v : Bond → M) (hprod : ∏ e ∈ J, v e = 1)
    {C : Finset Bond} (hC : combQA_IsPrefix J S ord C) :
    ∏ e ∈ C, v e = ∏ a ∈ (combQA_arcs J S ord).filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C),
      ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z := by
  classical
  obtain ⟨hmap, hI⟩ := combQ2A_tree_prefix_subtype hord hC
  have h := combQA_cut_identity (combQ2A_tree_graph J S ord)
    (combQ2A_tree_graph_isTree hJ hS hdeg hord) (combQ2A_tree_arcsV J S ord)
    (combQ2A_tree_isOrientation hJ hS hdeg hord) (fun e ↦ v e.1)
    (by rw [Finset.prod_coe_sort J v]; exact hprod) _ hI
  have hL : ∏ e ∈ C.subtype (· ∈ J), v e.1 = ∏ e ∈ C, v e := by
    conv_rhs => rw [← hmap]
    rw [Finset.prod_map]
    rfl
  rw [← hL, h, Finset.prod_filter, Finset.prod_filter, ← combQ2A_tree_prod_arcsV hord]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Finset.mem_subtype]
  rw [combQ2A_tree_cutProd hord v a]

/-- **TAp4 on the comparison tree** (l.2716): on the real domain `v > 0`, `∏_e v_e = 1`, all
`U_a < 1`, every proper non-empty prefix `C` compatible with the local orders has
`0 < U_C < 1`. -/
theorem combQ2A_tree_cut_lt_one {r : ℕ} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) (v : Bond → ℝ) (hv : ∀ e ∈ J, 0 < v e)
    (hprod : ∏ e ∈ J, v e = 1)
    (hU : ∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z < 1)
    {C : Finset Bond} (hC : combQA_IsPrefix J S ord C) (hne : C.Nonempty) (hCJ : C ≠ J) :
    0 < ∏ e ∈ C, v e ∧ ∏ e ∈ C, v e < 1 := by
  classical
  obtain ⟨hmap, hI⟩ := combQ2A_tree_prefix_subtype hord hC
  have hne' : (C.subtype (· ∈ J)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hC.1 hx⟩, by simpa using hx⟩
  have hne1 : C.subtype (· ∈ J) ≠ Finset.univ := by
    intro h1
    apply hCJ
    rw [← hmap, h1, combQ2A_tree_univ_map]
  have hlt := combQA_cut_lt_one (combQ2A_tree_graph J S ord)
    (combQ2A_tree_graph_isTree hJ hS hdeg hord) (combQ2A_tree_arcsV J S ord)
    (combQ2A_tree_isOrientation hJ hS hdeg hord) (fun e ↦ v e.1) (fun e ↦ hv e.1 e.2)
    (by rw [Finset.prod_coe_sort J v]; exact hprod)
    (fun a ha ↦ by
      rw [combQ2A_tree_cutProd hord v a]
      exact hU (a.1.1, a.2.1) (combQ2A_tree_mem_arcsV.1 ha)) _ hne' hne1 hI
  have heq : ∏ e ∈ C.subtype (· ∈ J), v e.1 = ∏ e ∈ C, v e := by
    conv_rhs => rw [← hmap]
    rw [Finset.prod_map]
    rfl
  rwa [heq] at hlt

/-- **G1(b)** (l.2677-2684): an integer time assignment `T` realises the local orders with ties
broken by increasing (distinct) edge labels iff its gap along every comparison arc
`a : e → e'` satisfies `g_a = T_{e'} - T_e ≥ ε_a = 1_{label(e) > label(e')}`. -/
theorem combQ2A_tree_realises_iff (hord : combQA_IsLocalOrder J S ord) {lab : Bond → ℤ}
    (hlab : Set.InjOn lab J) (T : Bond → ℤ) :
    combQ2A_tree_Realises J S ord lab T ↔
      ∀ a ∈ combQA_arcs J S ord, (combQ2A_tree_eps lab a : ℤ) ≤ T a.2 - T a.1 := by
  have hne : ∀ v ∈ combA_trivalent J S, ∀ i j : Fin 3, i ≠ j →
      lab (ord v i) ≠ lab (ord v j) := by
    intro v hv i j hij h
    exact hij ((hord v hv).1 (hlab (combQA_ord_mem hord hv i).1 (combQA_ord_mem hord hv j).1 h))
  unfold combQ2A_tree_Realises
  constructor
  · intro h a ha
    obtain ⟨v, hv, rfl | rfl⟩ := combQA_ord_mem_arcs.1 ha
    · exact (combQ2A_tree_key_lt_iff (hne v hv 0 1 (by decide)) T).1
        ((combQ2A_tree_strictMono_three _).1 (h v hv)).1
    · exact (combQ2A_tree_key_lt_iff (hne v hv 1 2 (by decide)) T).1
        ((combQ2A_tree_strictMono_three _).1 (h v hv)).2
  · intro h v hv
    rw [combQ2A_tree_strictMono_three]
    exact ⟨(combQ2A_tree_key_lt_iff (hne v hv 0 1 (by decide)) T).2
        (h _ (combQA_ord_mem_arcs.2 ⟨v, hv, Or.inl rfl⟩)),
      (combQ2A_tree_key_lt_iff (hne v hv 1 2 (by decide)) T).2
        (h _ (combQA_ord_mem_arcs.2 ⟨v, hv, Or.inr rfl⟩))⟩

/-- The gap conditions on the edge-events are the gap conditions of the extension by zero. -/
theorem combQ2A_tree_gapV_iff (hord : combQA_IsLocalOrder J S ord) (lab : Bond → ℤ)
    (T : J → ℤ) :
    (∀ p ∈ combQ2A_tree_arcsV J S ord, (combQ2A_tree_epsV J lab p : ℤ) ≤ T p.2 - T p.1) ↔
      ∀ a ∈ combQA_arcs J S ord,
        (combQ2A_tree_eps lab a : ℤ) ≤ combQ2A_tree_ext J T a.2 - combQ2A_tree_ext J T a.1 := by
  constructor
  · intro h a ha
    obtain ⟨h1, h2⟩ := combQ2A_tree_arc_mem hord ha
    have := h (⟨a.1, h1⟩, ⟨a.2, h2⟩) (combQ2A_tree_mem_arcsV.2 ha)
    simpa [combQ2A_tree_ext, h1, h2, combQ2A_tree_epsV] using this
  · intro h p hp
    have := h _ (combQ2A_tree_mem_arcsV.1 hp)
    simpa [combQ2A_tree_ext, p.1.2, p.2.2, combQ2A_tree_epsV] using this

/-- **G1(a): TAp3 (eq. `aniso:gap-product`) on the comparison tree.** Let `J` be an all-odd tree
on `2r` sites with degrees `1` or `3`, `ord` a family of local orders, `lab` distinct integer
labels of the edges, `e₀` an edge, and `v` positive weights on the edges with `∏_e v_e = 1` and
`U_a = ∏_{e ∈ D_a} v_e < 1` for every comparison arc `a` (`D_a` the arc cut). The time
assignments `T` on the edges (functions on the bonds vanishing off `J`) with `T_{e₀} = 0` that
realise the local orders with ties broken by labels satisfy
`Σ_T ∏_e v_e^{-T_e} = ∏_a U_a^{ε_a} / (1 - U_a)`. -/
theorem combQ2A_tree_gap_product {r : ℕ} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {lab : Bond → ℤ} (hlab : Set.InjOn lab J)
    {e₀ : Bond} (he₀ : e₀ ∈ J) (v : Bond → ℝ) (hv : ∀ e ∈ J, 0 < v e)
    (hprod : ∏ e ∈ J, v e = 1)
    (hU : ∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z < 1) :
    HasSum (fun T : {T : Bond → ℤ // (∀ e, e ∉ J → T e = 0) ∧ T e₀ = 0 ∧
        combQ2A_tree_Realises J S ord lab T} ↦ ∏ e ∈ J, v e ^ (-(T.1 e)))
      (∏ a ∈ combQA_arcs J S ord, (∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) ^
        combQ2A_tree_eps lab a / (1 - ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z)) := by
  classical
  have hT := combQ2A_tree_graph_isTree hJ hS hdeg hord
  have ho := combQ2A_tree_isOrientation hJ hS hdeg hord
  have hA := combQA_gap_product (combQ2A_tree_graph J S ord) hT (combQ2A_tree_arcsV J S ord) ho
    (combQ2A_tree_epsV J lab) ⟨e₀, he₀⟩ (fun e ↦ v e.1) (fun e ↦ hv e.1 e.2)
    (by rw [Finset.prod_coe_sort J v]; exact hprod)
    (fun a ha ↦ by
      rw [combQ2A_tree_cutProd hord v a]
      exact hU (a.1.1, a.2.1) (combQ2A_tree_mem_arcsV.1 ha))
  -- the two parametrisations of the time assignments
  let e : {T : Bond → ℤ // (∀ e, e ∉ J → T e = 0) ∧ T e₀ = 0 ∧
        combQ2A_tree_Realises J S ord lab T} ≃
      {T : J → ℤ // T ⟨e₀, he₀⟩ = 0 ∧ ∀ a ∈ combQ2A_tree_arcsV J S ord,
        (combQ2A_tree_epsV J lab a : ℤ) ≤ T a.2 - T a.1} :=
    { toFun := fun T ↦ ⟨fun x ↦ T.1 x.1, T.2.2.1, by
        have h := (combQ2A_tree_gapV_iff hord lab fun x ↦ T.1 x.1).2
        refine h fun a ha ↦ ?_
        have h2 := (combQ2A_tree_realises_iff hord hlab T.1).1 T.2.2.2 a ha
        obtain ⟨h1, h3⟩ := combQ2A_tree_arc_mem hord ha
        simpa [combQ2A_tree_ext, h1, h3] using h2⟩
      invFun := fun T ↦ ⟨combQ2A_tree_ext J T.1, fun b hb ↦ by simp [combQ2A_tree_ext, hb],
        by simpa [combQ2A_tree_ext, he₀] using T.2.1,
        (combQ2A_tree_realises_iff hord hlab _).2
          ((combQ2A_tree_gapV_iff hord lab T.1).1 T.2.2)⟩
      left_inv := fun T ↦ by
        apply Subtype.ext
        funext b
        by_cases hb : b ∈ J
        · simp [combQ2A_tree_ext, hb]
        · simp [combQ2A_tree_ext, hb, T.2.1 b hb]
      right_inv := fun T ↦ by
        apply Subtype.ext
        funext x
        simp [combQ2A_tree_ext, x.2] }
  have hB := (e.hasSum_iff).2 hA
  convert hB using 1
  · funext T
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    exact (Finset.prod_coe_sort J fun x ↦ v x ^ (-(T.1 x))).symm
  · rw [← combQ2A_tree_prod_arcsV hord]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [combQ2A_tree_cutProd hord v a]
    rfl

/-- **G1(a): TAp4 (block grouping) on the comparison tree**, over any field. Let `v` be weights
on the edges with `∏_e v_e = 1`, no arc product `U_a = ∏_{e ∈ D_a} v_e` equal to `1`, and no
`U_C = ∏_{e ∈ C} v_e` equal to `1` for a proper non-empty prefix `C` compatible with the local
orders. Then the sum over the ordered partitions of the edges into equal-time blocks compatible
with the local orders and the label tie-break (`combQA_blockSum` with the label indicators) of
the prefix factors `U_C / (1 - U_C)` is `∏_a U_a^{ε_a} / (1 - U_a)`. -/
theorem combQ2A_tree_block_grouping {K : Type*} [Field K] {r : ℕ} (hJ : IsOddSpanTree J S)
    (hS : S.card = 2 * r) (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) (lab : Bond → ℤ) (v : Bond → K)
    (hprod : ∏ e ∈ J, v e = 1)
    (hU : ∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z ≠ 1)
    (hC : ∀ C : Finset Bond, combQA_IsPrefix J S ord C → C.Nonempty → C ≠ J →
      ∏ e ∈ C, v e ≠ 1) :
    combQA_blockSum (combQ2A_tree_arcsV J S ord) (combQ2A_tree_epsV J lab)
        (fun C ↦ (∏ e ∈ C, v e.1) / (1 - ∏ e ∈ C, v e.1)) Finset.univ =
      ∏ a ∈ combQA_arcs J S ord, (∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) ^
        combQ2A_tree_eps lab a / (1 - ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) := by
  classical
  have hT := combQ2A_tree_graph_isTree hJ hS hdeg hord
  have ho := combQ2A_tree_isOrientation hJ hS hdeg hord
  have h := combQA_block_grouping (combQ2A_tree_graph J S ord) hT (combQ2A_tree_arcsV J S ord)
    ho (combQ2A_tree_epsV J lab) (fun a _ ↦ combQ2A_tree_eps_le_one lab _) (fun e ↦ v e.1)
    (by rw [Finset.prod_coe_sort J v]; exact hprod)
    (fun a ha ↦ by
      rw [combQ2A_tree_cutProd hord v a]
      exact hU (a.1.1, a.2.1) (combQ2A_tree_mem_arcsV.1 ha))
    (fun C hne hC1 hI ↦ by
      have hP := (combQ2A_tree_isIdeal_iff hord C).1 hI
      have h1 : C.map (Function.Embedding.subtype (· ∈ J)) ≠ J := by
        intro h1
        exact hC1 (Finset.map_injective _ (h1.trans (combQ2A_tree_univ_map J).symm))
      have h2 := hC _ hP (hne.map) h1
      rwa [Finset.prod_map] at h2)
  rw [h, ← combQ2A_tree_prod_arcsV hord]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [combQ2A_tree_cutProd hord v a]
  rfl

/-- **The two groupings are the same sum** (l.2717-2719). On the real domain of
`combQ2A_tree_gap_product`, the series over the time assignments realising the local orders
has as its value the block sum over the ordered equal-time block partitions. -/
theorem combQ2A_tree_same_sum {r : ℕ} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3)
    (hord : combQA_IsLocalOrder J S ord) {lab : Bond → ℤ} (hlab : Set.InjOn lab J)
    {e₀ : Bond} (he₀ : e₀ ∈ J) (v : Bond → ℝ) (hv : ∀ e ∈ J, 0 < v e)
    (hprod : ∏ e ∈ J, v e = 1)
    (hU : ∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z < 1) :
    HasSum (fun T : {T : Bond → ℤ // (∀ e, e ∉ J → T e = 0) ∧ T e₀ = 0 ∧
        combQ2A_tree_Realises J S ord lab T} ↦ ∏ e ∈ J, v e ^ (-(T.1 e)))
      (combQA_blockSum (combQ2A_tree_arcsV J S ord) (combQ2A_tree_epsV J lab)
        (fun C ↦ (∏ e ∈ C, v e.1) / (1 - ∏ e ∈ C, v e.1)) Finset.univ) := by
  classical
  rw [combQ2A_tree_block_grouping hJ hS hdeg hord lab v hprod (fun a ha ↦ (hU a ha).ne)]
  · exact combQ2A_tree_gap_product hJ hS hdeg hord hlab he₀ v hv hprod hU
  · intro C hP hne hCJ
    exact (combQ2A_tree_cut_lt_one hJ hS hdeg hord v hv hprod hU hP hne hCJ).2.ne

end Comp

end Ising3D
