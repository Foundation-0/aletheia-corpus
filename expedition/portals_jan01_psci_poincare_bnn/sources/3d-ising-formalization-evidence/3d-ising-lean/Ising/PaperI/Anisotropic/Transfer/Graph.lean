import Ising.Shared.Lattice.PeriodicBoxes.Graph

/-!
# The vertex-deletion identity for finite graphs (audit entries ANAp1, ANAp2)

`manuscript/ising_obstructions_combined.tex`, l.372-379 (proof of Lemma `lem:analytic`). For a
finite graph `X = (V, E)` (edge set `E : Finset (Sym2 V)`) with even-subgraph polynomial
`D_X = evenDetEnum R E` and a vertex `v`:

* `combQA_deletion` (ANAp1, eq. `eq:deletion`):
  `D_X = D_{X - v} + Σ_{A ∋ v} z^{|A|} D_{X - V(A)}`, the sum over the non-empty connected even
  edge sets `A ⊆ E` incident to `v`; `D_{X - U}` is the polynomial of the edges that avoid `U`.
* `combQA_card_verts_le` (ANAp2): a connected edge set with `j` edges has at most `j + 1`
  vertices.
* `combQA_card_connected_le` (ANAp2): if every vertex has degree at most `Δ`, the number of
  connected edge sets with `j` edges incident to `v` is at most `Δ^{2j}` (doubling every edge
  gives a walk of length `2j` starting at `v`); in particular this bounds the number of
  connected even ones (`combQA_card_polymersAt_le`).

None of the statements needs the edge set to be loopless: a diagonal element `s(x, x)` of `E`
counts once in the degree of `x` and is ignored by `SimpleGraph.fromEdgeSet`.

Proofs. The identity is the decomposition of an even set `S` through `v` into the edges
`combQA_gr_comp S v` of the connected component of `v` and the rest. Both counting statements
grow a connected edge set one edge at a time from `v` (`combQA_gr_exists_edge`); for the second
one the edges are collected along a walk, a list of vertices in `combQA_gr_walks E (2 * j) v`,
by inserting a detour `x, y, x` for each new edge `s(x, y)`.

The library proves Lemma `lem:analytic` by deleting one edge at a time
(`combR_gsrc_two_point`, `CombRGraphZero.lean`); the identity `eq:deletion` is not used there.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex set `V(A)` of an edge set `A`: the vertices lying on an edge of `A`. -/
def combQA_gverts (A : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun x ↦ ∃ e ∈ A, x ∈ e

/-- The edge set `A` is even: every vertex lies on an even number of edges of `A`. -/
def combQA_geven (A : Finset (Sym2 V)) : Prop :=
  ∀ x : V, Even (A.filter fun e ↦ x ∈ e).card

/-- The edge set `A` is connected: any two of its vertices are joined by a path of edges of
`A`. -/
def combQA_gconn (A : Finset (Sym2 V)) : Prop :=
  ∀ x ∈ combQA_gverts A, ∀ y ∈ combQA_gverts A,
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable x y

open Classical in
/-- The non-empty connected even edge sets `A ⊆ E` incident to the vertex `v`. -/
noncomputable def combQA_polymersAt (E : Finset (Sym2 V)) (v : V) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter fun A ↦ v ∈ combQA_gverts A ∧ combQA_geven A ∧ combQA_gconn A

/-! ### Vertices and reachability -/

/-- A vertex belongs to `V(A)` iff it lies on an edge of `A`. -/
theorem combQA_gr_mem_gverts {A : Finset (Sym2 V)} {x : V} :
    x ∈ combQA_gverts A ↔ ∃ e ∈ A, x ∈ e := by
  simp [combQA_gverts]

/-- Adding the edge `s(x, y)` to `B` adds the vertices `x` and `y` to `V(B)`. -/
theorem combQA_gr_gverts_insert (B : Finset (Sym2 V)) (x y : V) :
    combQA_gverts (insert s(x, y) B) = insert x (insert y (combQA_gverts B)) := by
  ext z
  simp only [combQA_gr_mem_gverts, mem_insert, exists_eq_or_imp, Sym2.mem_iff, or_assoc]

omit [Fintype V] [DecidableEq V] in
/-- A property of vertices that holds at `v` and is inherited along every edge `s(x, y)` of
`S` with `x ≠ y` holds at every vertex reachable from `v` in the graph of `S`. -/
theorem combQA_gr_reach_closed {S : Finset (Sym2 V)} {P : V → Prop}
    (hcl : ∀ x y, P x → s(x, y) ∈ S → x ≠ y → P y) {v z : V} (hv : P v)
    (h : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z) : P z := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons hadj _ ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact ih (hcl _ _ hv (by exact_mod_cast hadj.1) hadj.2)

/-- Growth step: if `A` is connected, `v` is a vertex of `A` and `B` has fewer elements than
`A`, then some edge `s(x, y)` of `A` outside `B` has its end `x` in `{v} ∪ V(B)`. -/
theorem combQA_gr_exists_edge {A B : Finset (Sym2 V)} {v : V} (hA : combQA_gconn A)
    (hv : v ∈ combQA_gverts A) (hlt : B.card < A.card) :
    ∃ x y : V, s(x, y) ∈ A ∧ s(x, y) ∉ B ∧ x ∈ insert v (combQA_gverts B) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, heA, heB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ combQA_gverts A := combQA_gr_mem_gverts.mpr ⟨_, heA, Sym2.mem_mk_left a b⟩
    have hU : a ∈ insert v (combQA_gverts B) := by
      refine combQA_gr_reach_closed (S := A) (P := fun z ↦ z ∈ insert v (combQA_gverts B)) ?_
        (mem_insert_self _ _) (hA v hv a ha)
      intro x y hx hxy _
      by_cases hB : s(x, y) ∈ B
      · exact mem_insert_of_mem (combQA_gr_mem_gverts.mpr ⟨_, hB, Sym2.mem_mk_right x y⟩)
      · exact absurd hx (hcon x y hxy hB)
    exact hcon a b heA heB hU

/-- **ANAp2** (l.376): a connected edge set `A` with `|A| = j` has `|V(A)| ≤ j + 1`. -/
theorem combQA_card_verts_le (A : Finset (Sym2 V)) (hA : combQA_gconn A) :
    (combQA_gverts A).card ≤ A.card + 1 := by
  rcases (combQA_gverts A).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · simp [h0]
  have key : ∀ n ≤ A.card, ∃ B ⊆ A, B.card = n ∧
      (insert v (combQA_gverts B)).card ≤ n + 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨∅, empty_subset _, card_empty, ?_⟩
      simp [combQA_gverts]
    | succ n ih =>
      intro hn
      obtain ⟨B, hBA, hBn, hBc⟩ := ih (by omega)
      obtain ⟨x, y, hxyA, hxyB, hx⟩ := combQA_gr_exists_edge hA hv (B := B) (by omega)
      refine ⟨insert s(x, y) B, insert_subset hxyA hBA,
        by rw [card_insert_of_notMem hxyB, hBn], ?_⟩
      rw [combQA_gr_gverts_insert]
      have hsub : insert v (insert x (insert y (combQA_gverts B))) ⊆
          insert y (insert v (combQA_gverts B)) := by
        intro z hz
        simp only [mem_insert] at hz hx ⊢
        rcases hz with rfl | rfl | rfl | hz
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  obtain ⟨B, hBA, hBn, hBc⟩ := key A.card le_rfl
  have hB : B = A := eq_of_subset_of_card_le hBA hBn.ge
  subst hB
  exact (card_le_card (subset_insert _ _)).trans hBc

/-! ### Walks as lists of vertices -/

/-- The walks of length `n` starting at `v` in the graph `(V, E)`, as lists of vertices
`[v = w₀, w₁, …, wₙ]` with `s(wᵢ, wᵢ₊₁) ∈ E`. -/
def combQA_gr_walks (E : Finset (Sym2 V)) : ℕ → V → Finset (List V)
  | 0, v => {[v]}
  | n + 1, v => (Finset.univ.filter fun y ↦ s(v, y) ∈ E).biUnion fun y ↦
      (combQA_gr_walks E n y).image (List.cons v)

/-- A list is a walk of length `n + 1` from `v` iff it is `v` followed by a walk of length `n`
from a neighbour of `v`. -/
theorem combQA_gr_mem_walks_succ {E : Finset (Sym2 V)} {n : ℕ} {v : V} {w : List V} :
    w ∈ combQA_gr_walks E (n + 1) v ↔
      ∃ y, s(v, y) ∈ E ∧ ∃ u ∈ combQA_gr_walks E n y, v :: u = w := by
  simp [combQA_gr_walks]

/-- A walk from `v` starts with `v`. -/
theorem combQA_gr_walks_head {E : Finset (Sym2 V)} {n : ℕ} {v a : V} {l : List V}
    (h : a :: l ∈ combQA_gr_walks E n v) : a = v := by
  cases n with
  | zero =>
    simp only [combQA_gr_walks, mem_singleton, List.cons.injEq] at h
    exact h.1
  | succ n =>
    obtain ⟨y, _, u, _, hu⟩ := combQA_gr_mem_walks_succ.mp h
    exact (List.cons.inj hu).1.symm

/-- In a graph of maximal degree at most `Δ` there are at most `Δ ^ n` walks of length `n`
from a given vertex. -/
theorem combQA_gr_card_walks_le (E : Finset (Sym2 V)) {Δ : ℕ}
    (hdeg : ∀ x : V, (E.filter fun e ↦ x ∈ e).card ≤ Δ) (n : ℕ) (v : V) :
    (combQA_gr_walks E n v).card ≤ Δ ^ n := by
  induction n generalizing v with
  | zero => simp [combQA_gr_walks]
  | succ n ih =>
    have hnb : (Finset.univ.filter fun y ↦ s(v, y) ∈ E).card ≤ Δ := by
      refine le_trans (card_le_card_of_injOn (fun y ↦ s(v, y)) ?_ ?_) (hdeg v)
      · intro y hy
        have hy2 : s(v, y) ∈ E := by simpa using hy
        simp [hy2]
      · intro y _ y2 _ h
        exact Sym2.congr_right.mp h
    calc (combQA_gr_walks E (n + 1) v).card
        ≤ ∑ y ∈ Finset.univ.filter fun y ↦ s(v, y) ∈ E,
            ((combQA_gr_walks E n y).image (List.cons v)).card := card_biUnion_le
      _ ≤ ∑ y ∈ Finset.univ.filter fun y ↦ s(v, y) ∈ E, Δ ^ n :=
          sum_le_sum fun y _ ↦ card_image_le.trans (ih y)
      _ = (Finset.univ.filter fun y ↦ s(v, y) ∈ E).card * Δ ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_right _ hnb
      _ = Δ ^ (n + 1) := by ring

/-- Inserting a detour `x, y, x` along an edge `s(x, y)` of `E` at a visit of `x` turns a walk
of length `n` into a walk of length `n + 2` with the same starting point. -/
theorem combQA_gr_walks_detour {E : Finset (Sym2 V)} {x y : V} (hxy : s(x, y) ∈ E)
    (l₂ : List V) (l₁ : List V) (n : ℕ) (v : V)
    (h : l₁ ++ x :: l₂ ∈ combQA_gr_walks E n v) :
    l₁ ++ x :: y :: x :: l₂ ∈ combQA_gr_walks E (n + 2) v := by
  induction l₁ generalizing n v with
  | nil =>
    have hxv : x = v := combQA_gr_walks_head h
    subst hxv
    refine combQA_gr_mem_walks_succ.mpr ⟨y, hxy, _, ?_, rfl⟩
    exact combQA_gr_mem_walks_succ.mpr ⟨x, by rwa [Sym2.eq_swap], _, h, rfl⟩
  | cons a l ih =>
    cases n with
    | zero =>
      simp [combQA_gr_walks] at h
    | succ n =>
      obtain ⟨y2, hy2, u, hu, huw⟩ := combQA_gr_mem_walks_succ.mp h
      obtain ⟨rfl, rfl⟩ := List.cons.inj huw
      exact combQA_gr_mem_walks_succ.mpr ⟨y2, hy2, _, ih n y2 hu, rfl⟩

/-- The set of edges `s(wᵢ, wᵢ₊₁)` traversed by a list of vertices. -/
def combQA_gr_edges : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert s(a, b) (combQA_gr_edges (b :: l))

omit [Fintype V] in
/-- Inserting a detour `x, y, x` adds exactly the edge `s(x, y)` to the edges of a list. -/
theorem combQA_gr_edges_detour (x y : V) (l₂ : List V) (l₁ : List V) :
    combQA_gr_edges (l₁ ++ x :: y :: x :: l₂) =
      insert s(x, y) (combQA_gr_edges (l₁ ++ x :: l₂)) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, combQA_gr_edges]
    rw [Sym2.eq_swap (a := y), insert_idem]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append] at ih ⊢
      rw [combQA_gr_edges, ih, combQA_gr_edges, insert_comm]
    | cons b l =>
      simp only [List.cons_append] at ih ⊢
      rw [combQA_gr_edges, ih, combQA_gr_edges, insert_comm]

/-- Every connected set `A ⊆ E` through `v` is the edge set of a walk of length `2 |A|` from
`v`. -/
theorem combQA_gr_exists_walk {E A : Finset (Sym2 V)} {v : V} (hAE : A ⊆ E)
    (hA : combQA_gconn A) (hv : v ∈ combQA_gverts A) :
    ∃ w ∈ combQA_gr_walks E (2 * A.card) v, combQA_gr_edges w = A := by
  have key : ∀ n ≤ A.card, ∃ B ⊆ A, B.card = n ∧ ∃ w ∈ combQA_gr_walks E (2 * n) v,
      combQA_gr_edges w = B ∧ ∀ z ∈ insert v (combQA_gverts B), z ∈ w := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨∅, empty_subset _, card_empty, [v], by simp [combQA_gr_walks],
        by simp [combQA_gr_edges], ?_⟩
      intro z hz
      simpa [combQA_gverts] using hz
    | succ n ih =>
      intro hn
      obtain ⟨B, hBA, hBn, w, hw, hwB, hwv⟩ := ih (by omega)
      obtain ⟨x, y, hxyA, hxyB, hx⟩ := combQA_gr_exists_edge hA hv (B := B) (by omega)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hwv x hx)
      refine ⟨insert s(x, y) B, insert_subset hxyA hBA,
        by rw [card_insert_of_notMem hxyB, hBn], l₁ ++ x :: y :: x :: l₂,
        combQA_gr_walks_detour (hAE hxyA) l₂ l₁ (2 * n) v hw, ?_, ?_⟩
      · rw [combQA_gr_edges_detour, hwB]
      · intro z hz
        rw [combQA_gr_gverts_insert] at hz
        simp only [mem_insert] at hz
        have hzw : z = y ∨ z ∈ l₁ ++ x :: l₂ := by
          rcases hz with rfl | rfl | rfl | hz
          · exact Or.inr (hwv _ (mem_insert_self _ _))
          · exact Or.inr (by simp)
          · exact Or.inl rfl
          · exact Or.inr (hwv _ (mem_insert_of_mem hz))
        rcases hzw with rfl | h
        · simp
        · simp only [List.mem_append, List.mem_cons] at h ⊢
          tauto
  obtain ⟨B, hBA, hBn, w, hw, hwB, -⟩ := key A.card le_rfl
  have hB : B = A := eq_of_subset_of_card_le hBA hBn.ge
  subst hB
  exact ⟨w, hw, hwB⟩

open Classical in
/-- **ANAp2** (l.376-379): in a graph of maximal degree at most `Δ`, the number of connected
edge sets with `j` edges incident to a vertex `v` is at most `Δ^{2j}`. -/
theorem combQA_card_connected_le (E : Finset (Sym2 V)) {Δ : ℕ}
    (hdeg : ∀ x : V, (E.filter fun e ↦ x ∈ e).card ≤ Δ) (v : V) (j : ℕ) :
    (E.powerset.filter fun A ↦ A.card = j ∧ v ∈ combQA_gverts A ∧ combQA_gconn A).card ≤
      Δ ^ (2 * j) := by
  have hsub : (E.powerset.filter fun A ↦ A.card = j ∧ v ∈ combQA_gverts A ∧ combQA_gconn A) ⊆
      (combQA_gr_walks E (2 * j) v).image combQA_gr_edges := by
    intro A hA
    rw [mem_filter, mem_powerset] at hA
    obtain ⟨hAE, rfl, hv, hc⟩ := hA
    obtain ⟨w, hw, hwA⟩ := combQA_gr_exists_walk hAE hc hv
    exact mem_image.mpr ⟨w, hw, hwA⟩
  exact (card_le_card hsub).trans
    (card_image_le.trans (combQA_gr_card_walks_le E hdeg (2 * j) v))

/-- **ANAp2** (l.377-379), as written: `#{A ∋ v : |A| = j} ≤ Δ^{2j}` for the non-empty connected
even edge sets incident to `v`. -/
theorem combQA_card_polymersAt_le (E : Finset (Sym2 V)) {Δ : ℕ}
    (hdeg : ∀ x : V, (E.filter fun e ↦ x ∈ e).card ≤ Δ) (v : V) (j : ℕ) :
    ((combQA_polymersAt E v).filter fun A ↦ A.card = j).card ≤ Δ ^ (2 * j) := by
  classical
  refine le_trans (card_le_card ?_) (combQA_card_connected_le E hdeg v j)
  intro A hA
  rw [mem_filter, combQA_polymersAt, mem_filter] at hA
  rw [mem_filter]
  exact ⟨hA.1.1, hA.2, hA.1.2.1, hA.1.2.2.2⟩

/-! ### The component of `v` and the deletion identity -/

open Classical in
/-- The edges of `S` in the connected component of `v`: those with an end reachable from `v`
in the graph of `S`. -/
noncomputable def combQA_gr_comp (S : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  S.filter fun e ↦ ∃ x ∈ e, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x

/-- An edge belongs to the component of `v` iff it is in `S` and has an end reachable from
`v`. -/
theorem combQA_gr_mem_comp {S : Finset (Sym2 V)} {v : V} {e : Sym2 V} :
    e ∈ combQA_gr_comp S v ↔
      e ∈ S ∧ ∃ x ∈ e, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x := by
  classical
  rw [combQA_gr_comp, mem_filter]

/-- Every end of an edge of the component of `v` is reachable from `v`. -/
theorem combQA_gr_comp_reach {S : Finset (Sym2 V)} {v : V} {e : Sym2 V}
    (he : e ∈ combQA_gr_comp S v) {y : V} (hy : y ∈ e) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v y := by
  obtain ⟨heS, x, hx, hr⟩ := combQA_gr_mem_comp.mp he
  by_cases hxy : x = y
  · exact hxy ▸ hr
  · have hexy : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
    subst hexy
    exact hr.trans (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast heS, hxy⟩))

/-- A vertex reachable from `v` in the graph of `S` is reachable from `v` using only edges of
the component of `v`. -/
theorem combQA_gr_comp_reach_comp {S : Finset (Sym2 V)} {v z : V}
    (h : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z) :
    (SimpleGraph.fromEdgeSet (combQA_gr_comp S v : Set (Sym2 V))).Reachable v z := by
  have key : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z ∧
      (SimpleGraph.fromEdgeSet (combQA_gr_comp S v : Set (Sym2 V))).Reachable v z := by
    refine combQA_gr_reach_closed (S := S)
      (P := fun z ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z ∧
        (SimpleGraph.fromEdgeSet (combQA_gr_comp S v : Set (Sym2 V))).Reachable v z) ?_
      ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩ h
    rintro x y ⟨h1, h2⟩ hxy hne
    have hmem : s(x, y) ∈ combQA_gr_comp S v :=
      combQA_gr_mem_comp.mpr ⟨hxy, x, Sym2.mem_mk_left x y, h1⟩
    exact ⟨h1.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast hxy, hne⟩)),
      h2.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast hmem, hne⟩))⟩
  exact key.2

/-- The component of `v` in an even edge set is even. -/
theorem combQA_gr_comp_even {S : Finset (Sym2 V)} (hS : combQA_geven S) (v : V) :
    combQA_geven (combQA_gr_comp S v) := by
  intro x
  by_cases hr : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x
  · have hfil : (combQA_gr_comp S v).filter (fun e ↦ x ∈ e) = S.filter (fun e ↦ x ∈ e) := by
      ext e
      simp only [mem_filter, combQA_gr_mem_comp]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, x, h.2, hr⟩, h.2⟩⟩
    rw [hfil]
    exact hS x
  · have hfil : (combQA_gr_comp S v).filter (fun e ↦ x ∈ e) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hx ↦ hr (combQA_gr_comp_reach he hx)
    rw [hfil]
    simp

/-- The complement of the component of `v` in an even edge set is even. -/
theorem combQA_gr_sdiff_comp_even {S : Finset (Sym2 V)} (hS : combQA_geven S) (v : V) :
    combQA_geven (S \ combQA_gr_comp S v) := by
  intro x
  by_cases hr : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x
  · have hfil : (S \ combQA_gr_comp S v).filter (fun e ↦ x ∈ e) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hx ↦
        (mem_sdiff.mp he).2 (combQA_gr_mem_comp.mpr ⟨(mem_sdiff.mp he).1, x, hx, hr⟩)
    rw [hfil]
    simp
  · have hfil : (S \ combQA_gr_comp S v).filter (fun e ↦ x ∈ e) =
        S.filter (fun e ↦ x ∈ e) := by
      ext e
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, fun hc ↦ hr (combQA_gr_comp_reach hc h.2)⟩, h.2⟩⟩
    rw [hfil]
    exact hS x

/-- The component of `v` is connected. -/
theorem combQA_gr_comp_conn (S : Finset (Sym2 V)) (v : V) :
    combQA_gconn (combQA_gr_comp S v) := by
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := combQA_gr_mem_gverts.mp hx
  obtain ⟨f, hf, hyf⟩ := combQA_gr_mem_gverts.mp hy
  exact (combQA_gr_comp_reach_comp (combQA_gr_comp_reach he hxe)).symm.trans
    (combQA_gr_comp_reach_comp (combQA_gr_comp_reach hf hyf))

/-- For an even set `S ⊆ E` through `v`, the component of `v` is one of the connected even
sets incident to `v`. -/
theorem combQA_gr_comp_mem {E S : Finset (Sym2 V)} {v : V} (hSE : S ⊆ E)
    (hS : combQA_geven S) (hv : v ∈ combQA_gverts S) :
    combQA_gr_comp S v ∈ combQA_polymersAt E v := by
  classical
  rw [combQA_polymersAt, mem_filter, mem_powerset]
  obtain ⟨e, he, hve⟩ := combQA_gr_mem_gverts.mp hv
  exact ⟨fun f hf ↦ hSE (combQA_gr_mem_comp.mp hf).1,
    combQA_gr_mem_gverts.mpr
      ⟨e, combQA_gr_mem_comp.mpr ⟨he, v, hve, SimpleGraph.Reachable.refl v⟩, hve⟩,
    combQA_gr_comp_even hS v, combQA_gr_comp_conn S v⟩

/-- No edge of `S` outside the component of `v` meets a vertex of the component. -/
theorem combQA_gr_sdiff_comp_avoid {S : Finset (Sym2 V)} {v : V} {e : Sym2 V}
    (he : e ∈ S \ combQA_gr_comp S v) :
    ∀ w ∈ combQA_gverts (combQA_gr_comp S v), w ∉ e := by
  intro w hw hwe
  obtain ⟨f, hf, hwf⟩ := combQA_gr_mem_gverts.mp hw
  exact (mem_sdiff.mp he).2
    (combQA_gr_mem_comp.mpr ⟨(mem_sdiff.mp he).1, w, hwe, combQA_gr_comp_reach hf hwf⟩)

/-- An edge set avoiding all vertices of `A` is disjoint from `A`. -/
theorem combQA_gr_disjoint {A T : Finset (Sym2 V)}
    (hT : ∀ e ∈ T, ∀ w ∈ combQA_gverts A, w ∉ e) : Disjoint A T := by
  rw [disjoint_left]
  intro e heA heT
  induction e using Sym2.ind with
  | h a b =>
    exact hT _ heT a (combQA_gr_mem_gverts.mpr ⟨_, heA, Sym2.mem_mk_left a b⟩)
      (Sym2.mem_mk_left a b)

omit [Fintype V] in
/-- The union of two disjoint even edge sets is even. -/
theorem combQA_gr_union_even {A T : Finset (Sym2 V)} (hA : combQA_geven A)
    (hT : combQA_geven T) (hd : Disjoint A T) : combQA_geven (A ∪ T) := by
  intro x
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  exact (hA x).add (hT x)

/-- If `A` is connected through `v` and `T` avoids all vertices of `A`, the component of `v`
in `A ∪ T` is `A`. -/
theorem combQA_gr_comp_union {A T : Finset (Sym2 V)} {v : V} (hA : combQA_gconn A)
    (hv : v ∈ combQA_gverts A) (hT : ∀ e ∈ T, ∀ w ∈ combQA_gverts A, w ∉ e) :
    combQA_gr_comp (A ∪ T) v = A := by
  ext e
  rw [combQA_gr_mem_comp]
  constructor
  · rintro ⟨he, x, hxe, hr⟩
    have hx : x ∈ combQA_gverts A := by
      refine combQA_gr_reach_closed (S := A ∪ T) (P := fun z ↦ z ∈ combQA_gverts A) ?_ hv hr
      intro a b ha hab _
      rcases mem_union.mp hab with h | h
      · exact combQA_gr_mem_gverts.mpr ⟨_, h, Sym2.mem_mk_right a b⟩
      · exact absurd (Sym2.mem_mk_left a b) (hT _ h a ha)
    rcases mem_union.mp he with h | h
    · exact h
    · exact absurd hxe (hT e h x hx)
  · intro he
    refine ⟨mem_union_left _ he, ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      refine ⟨a, Sym2.mem_mk_left a b, ?_⟩
      have hr := hA v hv a (combQA_gr_mem_gverts.mpr ⟨_, he, Sym2.mem_mk_left a b⟩)
      exact hr.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast subset_union_left))

/-- The even subsets of `E`, the index set of the sum `evenDetEnum R E`. -/
def combQA_gr_evens (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter fun S ↦ ∀ v : V, Even (S.filter fun e ↦ v ∈ e).card

/-- A set is an even subset of `E` iff it is contained in `E` and even. -/
theorem combQA_gr_mem_evens {E S : Finset (Sym2 V)} :
    S ∈ combQA_gr_evens E ↔ S ⊆ E ∧ combQA_geven S := by
  rw [combQA_gr_evens, mem_filter, mem_powerset]
  rfl

/-- The even-subgraph polynomial as a sum over `combQA_gr_evens E`. -/
theorem combQA_gr_evenDetEnum_eq (R : Type*) [CommRing R] (E : Finset (Sym2 V)) :
    evenDetEnum R E = ∑ S ∈ combQA_gr_evens E, (Polynomial.X : Polynomial R) ^ S.card :=
  rfl

/-- The even subsets of `E` not through `v` are the even subsets of the edges avoiding `v`. -/
theorem combQA_gr_evens_filter_notMem (E : Finset (Sym2 V)) (v : V) :
    (combQA_gr_evens E).filter (fun S ↦ ¬ v ∈ combQA_gverts S) =
      combQA_gr_evens (E.filter fun e ↦ v ∉ e) := by
  ext S
  simp only [mem_filter, combQA_gr_mem_evens, combQA_gr_mem_gverts, subset_iff]
  constructor
  · rintro ⟨⟨hSE, hS⟩, hv⟩
    exact ⟨fun e he ↦ ⟨hSE he, fun hve ↦ hv ⟨e, he, hve⟩⟩, hS⟩
  · rintro ⟨hSE, hS⟩
    exact ⟨⟨fun e he ↦ (hSE he).1, hS⟩, fun ⟨e, he, hve⟩ ↦ (hSE he).2 hve⟩

/-- The even subsets of `E` whose component of `v` is a given `A`: their generating
polynomial is `X ^ |A|` times the polynomial of the edges avoiding `V(A)`. -/
theorem combQA_gr_sum_fibre (R : Type*) [CommRing R] (E : Finset (Sym2 V)) (v : V)
    {A : Finset (Sym2 V)} (hA : A ∈ combQA_polymersAt E v) :
    ∑ S ∈ ((combQA_gr_evens E).filter fun S ↦ v ∈ combQA_gverts S).filter
        (fun S ↦ combQA_gr_comp S v = A), (Polynomial.X : Polynomial R) ^ S.card =
      (Polynomial.X : Polynomial R) ^ A.card *
        evenDetEnum R (E.filter fun e ↦ ∀ w ∈ combQA_gverts A, w ∉ e) := by
  classical
  rw [combQA_polymersAt, mem_filter, mem_powerset] at hA
  obtain ⟨hAE, hvA, hAev, hAc⟩ := hA
  rw [combQA_gr_evenDetEnum_eq, mul_sum]
  refine sum_nbij' (fun S ↦ S \ A) (fun T ↦ A ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, combQA_gr_mem_evens] at hS
    obtain ⟨⟨⟨hSE, hSev⟩, -⟩, rfl⟩ := hS
    refine combQA_gr_mem_evens.mpr ⟨fun e he ↦ mem_filter.mpr
      ⟨hSE (mem_sdiff.mp he).1, combQA_gr_sdiff_comp_avoid he⟩, combQA_gr_sdiff_comp_even hSev v⟩
  · intro T hT
    rw [combQA_gr_mem_evens] at hT
    obtain ⟨hTE, hTev⟩ := hT
    have hav : ∀ e ∈ T, ∀ w ∈ combQA_gverts A, w ∉ e := fun e he ↦ (mem_filter.mp (hTE he)).2
    simp only [mem_filter, combQA_gr_mem_evens]
    refine ⟨⟨⟨union_subset hAE fun e he ↦ (mem_filter.mp (hTE he)).1,
      combQA_gr_union_even hAev hTev (combQA_gr_disjoint hav)⟩, ?_⟩,
      combQA_gr_comp_union hAc hvA hav⟩
    obtain ⟨e, he, hve⟩ := combQA_gr_mem_gverts.mp hvA
    exact combQA_gr_mem_gverts.mpr ⟨e, mem_union_left _ he, hve⟩
  · intro S hS
    simp only [mem_filter] at hS
    obtain ⟨-, rfl⟩ := hS
    exact union_sdiff_of_subset fun e he ↦ (combQA_gr_mem_comp.mp he).1
  · intro T hT
    rw [combQA_gr_mem_evens] at hT
    exact union_sdiff_cancel_left
      (combQA_gr_disjoint fun e he ↦ (mem_filter.mp (hT.1 he)).2)
  · intro S hS
    simp only [mem_filter] at hS
    obtain ⟨-, rfl⟩ := hS
    rw [← pow_add, add_comm,
      card_sdiff_add_card_eq_card fun e he ↦ (combQA_gr_mem_comp.mp he).1]

/-- **ANAp1** (l.373-375, eq. `eq:deletion`). For a finite graph and a vertex `v`,
`D_X = D_{X - v} + Σ_{A ∋ v} z^{|A|} D_{X - V(A)}`, where `A` runs over the non-empty connected
even edge sets incident to `v` and `X - U` keeps the edges that avoid every vertex of `U`
(decomposition according to the connected component of `v`). -/
theorem combQA_deletion (R : Type*) [CommRing R] (E : Finset (Sym2 V)) (v : V) :
    evenDetEnum R E = evenDetEnum R (E.filter fun e ↦ v ∉ e) +
      ∑ A ∈ combQA_polymersAt E v, (Polynomial.X : Polynomial R) ^ A.card *
        evenDetEnum R (E.filter fun e ↦ ∀ w ∈ combQA_gverts A, w ∉ e) := by
  classical
  have hmaps : ∀ S ∈ (combQA_gr_evens E).filter (fun S ↦ v ∈ combQA_gverts S),
      combQA_gr_comp S v ∈ combQA_polymersAt E v := by
    intro S hS
    rw [mem_filter, combQA_gr_mem_evens] at hS
    exact combQA_gr_comp_mem hS.1.1 hS.1.2 hS.2
  rw [combQA_gr_evenDetEnum_eq R E,
    ← sum_filter_not_add_sum_filter (combQA_gr_evens E) (fun S ↦ v ∈ combQA_gverts S),
    combQA_gr_evens_filter_notMem, ← combQA_gr_evenDetEnum_eq,
    ← sum_fiberwise_of_maps_to hmaps]
  congr 1
  exact sum_congr rfl fun A hA ↦ combQA_gr_sum_fibre R E v hA

end Ising3D
