import Ising.PaperII.Cubic.AnalyticPressure.Definitions

/-!
# Euler circuits and the count of rooted polymers (stage AF, I34)

Paper: Lemma 6.2 of `manuscript/cubic_ising_ams.tex` (Lemma `bulk:polymer-count`, tex 1113-1148),
for a
general loopless graph with edge set `E : Finset (Sym2 V)`. A walk is given by its start `v` and
the list `l` of the vertices it visits in turn; its edges are `cubAF_walkEdges v l` and its end is
`l.getLastD v`.

* `cubAF_exists_euler_circuit`: a connected even loopless edge set `γ` is the edge set of a
  closed walk from any of its vertices that uses every edge of `γ` exactly once. The proof is the
  maximal-trail argument: a trail (walk without repeated edges) in `γ` of maximal length uses
  every edge of `γ` at its end vertex (else it extends); by the parity count
  `cubAF_eu_even_deg_walk` its end has odd degree in the trail unless the trail is closed, so it
  is closed; rotating the closed trail, every edge of `γ` at any visited vertex is used; hence
  the visited vertices are closed under adjacency, and by connectedness every edge is used.
  Finally the circuit is rotated to start at the prescribed vertex.
* `cubAF_card_verts_le`: `|V(γ)| ≤ |γ|` for a polymer, since every vertex of `γ` has positive
  even degree, hence degree at least `2`, and the degrees sum to `2 |γ|`.
* `cubAF_card_polymersAt_le`: if every degree of `E` is at most `Δ`, at most `Δ^k` polymers
  with `k` edges contain the vertex `v`: the map from walks to their edge sets sends the walks of
  length `k` from `v` along `E` (at most `Δ^k` of them, `cubAF_eu_card_walks_le`) onto these
  polymers, by the Euler circuits.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

variable {V : Type*}

/-! ### Walks given by vertex lists -/

/-- The end of the walk `v, l₁, …, lₙ` is `l.getLastD v`. -/
theorem cubAF_eu_getLast_cons (v : V) (l : List V) :
    (v :: l).getLast (List.cons_ne_nil v l) = l.getLastD v :=
  List.getLast_eq_getLastD _

/-- The end of a concatenated walk: `(l₁ ++ l₂).getLastD v = l₂.getLastD (l₁.getLastD v)`. -/
theorem cubAF_eu_getLastD_append (v : V) (l₁ l₂ : List V) :
    (l₁ ++ l₂).getLastD v = l₂.getLastD (l₁.getLastD v) := by
  induction l₁ generalizing v with
  | nil => simp
  | cons w l ih => simp only [List.cons_append, List.getLastD_cons, ih]

/-- The edges of a concatenated walk: those of the first part, then those of the second part
started at the end of the first. -/
theorem cubAF_eu_walkEdges_append (v : V) (l₁ l₂ : List V) :
    cubAF_walkEdges v (l₁ ++ l₂) =
      cubAF_walkEdges v l₁ ++ cubAF_walkEdges (l₁.getLastD v) l₂ := by
  induction l₁ generalizing v with
  | nil => simp [cubAF_walkEdges]
  | cons w l ih => simp only [List.cons_append, cubAF_walkEdges, ih, List.getLastD_cons]

/-- A walk traverses one edge per step. -/
theorem cubAF_eu_length_walkEdges (v : V) (l : List V) :
    (cubAF_walkEdges v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons w l ih => simp [cubAF_walkEdges, ih]

/-- Rotating a closed walk to start at one of its visited vertices permutes its edges. -/
theorem cubAF_eu_rotate_perm (v : V) (l₁ l₂ : List V) (h : (l₁ ++ l₂).getLastD v = v) :
    (cubAF_walkEdges (l₁.getLastD v) (l₂ ++ l₁)).Perm (cubAF_walkEdges v (l₁ ++ l₂)) := by
  rw [cubAF_eu_getLastD_append] at h
  rw [cubAF_eu_walkEdges_append, cubAF_eu_walkEdges_append, h]
  exact List.perm_append_comm

/-- A rotated closed walk is closed. -/
theorem cubAF_eu_rotate_end (v : V) (l₁ l₂ : List V) (h : (l₁ ++ l₂).getLastD v = v) :
    (l₂ ++ l₁).getLastD (l₁.getLastD v) = l₁.getLastD v := by
  rw [cubAF_eu_getLastD_append] at h
  rw [cubAF_eu_getLastD_append, h]

/-- An endpoint of an edge of a walk is visited by the walk: it is the end of a prefix. -/
theorem cubAF_eu_exists_split (v : V) (l : List V) (e : Sym2 V) (u : V)
    (he : e ∈ cubAF_walkEdges v l) (hu : u ∈ e) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ u = l₁.getLastD v := by
  induction l generalizing v with
  | nil => simp [cubAF_walkEdges] at he
  | cons w l ih =>
    rw [cubAF_walkEdges, List.mem_cons] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.1 hu with h | h
      · exact ⟨[], w :: l, rfl, h⟩
      · exact ⟨[w], l, rfl, h⟩
    · obtain ⟨l₁, l₂, rfl, rfl⟩ := ih w he
      exact ⟨w :: l₁, l₂, rfl, List.getLastD_cons.symm⟩

variable [DecidableEq V]

/-- Adding a new edge `e ∉ A` raises the degree by one at its endpoints:
`deg_{A ∪ {e}}(u) = deg_A(u) + [u ∈ e]`. -/
theorem cubAF_eu_deg_insert {A : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ A) (u : V) :
    cubAA_deg (insert e A) u = cubAA_deg A u + if u ∈ e then 1 else 0 := by
  unfold cubAA_deg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' ↦ he (Finset.mem_filter.1 h').1)]
  · rfl

/-- Parity along a trail: for a walk from `v` without repeated or loop edges, the number
`deg(u) + [u = v] + [u = end]` is even at every vertex `u`, where `deg` is the degree in the set of
traversed edges. In particular the ends of an open trail have odd degree. -/
theorem cubAF_eu_even_deg_walk (v : V) (l : List V) (hnd : (cubAF_walkEdges v l).Nodup)
    (hd : ∀ e ∈ cubAF_walkEdges v l, ¬ e.IsDiag) (u : V) :
    Even (cubAA_deg (cubAF_walkEdges v l).toFinset u + (if u = v then 1 else 0) +
      (if u = l.getLastD v then 1 else 0)) := by
  induction l generalizing v with
  | nil =>
    by_cases h : u = v <;> simp [h, cubAF_walkEdges, cubAA_deg]
  | cons w l ih =>
    rw [cubAF_walkEdges, List.nodup_cons] at hnd
    have hvw : v ≠ w := fun h ↦ hd _ (List.mem_cons_self ..) (Sym2.mk_isDiag_iff.2 h)
    obtain ⟨m, hm⟩ := ih w hnd.2 (fun e he ↦ hd e (List.mem_cons_of_mem _ he))
    rw [cubAF_walkEdges, List.toFinset_cons,
      cubAF_eu_deg_insert (fun h ↦ hnd.1 (List.mem_toFinset.1 h)), List.getLastD_cons]
    simp only [Sym2.mem_iff]
    refine ⟨m + if u = v then 1 else 0, ?_⟩
    by_cases h1 : u = v
    · subst h1
      have h2 : ¬ u = w := hvw
      simp only [h2, true_or, ↓reduceIte] at hm ⊢
      omega
    · simp only [h1, ↓reduceIte, false_or] at hm ⊢
      omega

/-- **Euler circuits** (proof of Lemma 6.2, tex 1129-1140): a finite connected loopless edge set
with all degrees even has, from each of its vertices `v`, a closed walk `v, l₁, …, l_k = v`
traversing each of its `k` edges exactly once. -/
theorem cubAF_exists_euler_circuit (γ : Finset (Sym2 V)) (hγ : ∀ e ∈ γ, ¬ e.IsDiag)
    (heven : ∀ u : V, Even (cubAA_deg γ u)) (hconn : cubAA_IsConn γ) {v : V}
    (hv : v ∈ cubAA_verts γ) :
    ∃ l : List V, l.length = γ.card ∧ (cubAF_walkEdges v l).Nodup ∧
      (cubAF_walkEdges v l).toFinset = γ ∧ (v :: l).getLast (List.cons_ne_nil v l) = v := by
  classical
  -- trails of `γ` (walks using distinct edges of `γ`) have at most `γ.card` steps
  have hbound : ∀ (y : V) (l : List V), (cubAF_walkEdges y l).Nodup →
      (∀ e ∈ cubAF_walkEdges y l, e ∈ γ) → l.length ≤ γ.card := by
    intro y l h1 h2
    rw [← cubAF_eu_length_walkEdges y l, ← List.toFinset_card_of_nodup h1]
    exact Finset.card_le_card fun b hb ↦ h2 b (List.mem_toFinset.mp hb)
  -- a trail of `γ` of maximal length, from any starting vertex
  obtain ⟨y, l, hnd, hsub, hlen⟩ := Nat.findGreatest_spec (m := 0) (n := γ.card)
    (P := fun n ↦ ∃ (y : V) (l : List V),
      (cubAF_walkEdges y l).Nodup ∧ (∀ e ∈ cubAF_walkEdges y l, e ∈ γ) ∧ l.length = n)
    (Nat.zero_le _) ⟨v, [], by simp [cubAF_walkEdges], by simp [cubAF_walkEdges], rfl⟩
  have hmax : ∀ (y' : V) (l' : List V), (cubAF_walkEdges y' l').Nodup →
      (∀ e ∈ cubAF_walkEdges y' l', e ∈ γ) → l'.length ≤ l.length := fun y' l' h1 h2 ↦ by
    rw [hlen]
    exact Nat.le_findGreatest (hbound y' l' h1 h2) ⟨y', l', h1, h2, rfl⟩
  -- a trail of maximal length uses every edge of `γ` at its end
  have hext : ∀ (y' : V) (l' : List V), (cubAF_walkEdges y' l').Nodup →
      (∀ e ∈ cubAF_walkEdges y' l', e ∈ γ) → l'.length = l.length → ∀ e ∈ γ,
        l'.getLastD y' ∈ e → e ∈ cubAF_walkEdges y' l' := by
    intro y' l' h1 h2 hl e he hend
    by_contra hen
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hend
    have hw : cubAF_walkEdges y' (l' ++ [w]) =
        cubAF_walkEdges y' l' ++ [s(l'.getLastD y', w)] := by
      rw [cubAF_eu_walkEdges_append]
      rfl
    have := hmax y' (l' ++ [w])
      (by rw [hw, List.nodup_append_comm]; exact List.nodup_cons.mpr ⟨hen, h1⟩)
      (by
        rw [hw]
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h2 c hc
        · rw [List.mem_singleton.mp hc]
          exact he)
    simp at this
    omega
  -- the maximal trail is closed
  have hclosed : l.getLastD y = y := by
    by_contra hne
    have hev := cubAF_eu_even_deg_walk y l hnd (fun e he ↦ hγ e (hsub e he)) (l.getLastD y)
    have heq : cubAA_deg (cubAF_walkEdges y l).toFinset (l.getLastD y) =
        cubAA_deg γ (l.getLastD y) := by
      unfold cubAA_deg
      congr 1
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h ↦ ⟨hsub e h.1, h.2⟩, fun h ↦ ⟨hext y l hnd hsub rfl e h.1 h.2, h.2⟩⟩
    rw [heq] at hev
    simp only [hne, ↓reduceIte, add_zero] at hev
    exact Nat.even_add_one.mp hev (heven _)
  -- every edge of `γ` at a vertex visited by the maximal trail is used (rotate, then extend)
  have hfull : ∀ l₁ l₂ : List V, l = l₁ ++ l₂ → ∀ e ∈ γ, l₁.getLastD y ∈ e →
      e ∈ cubAF_walkEdges y l := by
    intro l₁ l₂ hl e he hend
    subst hl
    have hperm := cubAF_eu_rotate_perm y l₁ l₂ hclosed
    rw [← cubAF_eu_rotate_end y l₁ l₂ hclosed] at hend
    exact hperm.subset (hext _ _ (hperm.nodup_iff.mpr hnd)
      (fun e' he' ↦ hsub e' (hperm.subset he')) (by simp [add_comm]) e he hend)
  -- the vertices visited by the maximal trail are closed under adjacency
  have hstep : ∀ a b : V, (∃ l₁ l₂, l = l₁ ++ l₂ ∧ a = l₁.getLastD y) →
      (SimpleGraph.fromEdgeSet (γ : Set (Sym2 V))).Adj a b →
        ∃ l₁ l₂, l = l₁ ++ l₂ ∧ b = l₁.getLastD y := by
    rintro a b ⟨l₁, l₂, hl, rfl⟩ hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact cubAF_eu_exists_split y l _ b
      (hfull l₁ l₂ hl _ hadj.1 (Sym2.mem_mk_left _ _)) (Sym2.mem_mk_right _ _)
  have hreach : ∀ a b : V, (∃ l₁ l₂, l = l₁ ++ l₂ ∧ a = l₁.getLastD y) →
      (SimpleGraph.fromEdgeSet (γ : Set (Sym2 V))).Reachable a b →
        ∃ l₁ l₂, l = l₁ ++ l₂ ∧ b = l₁.getLastD y := by
    rintro a b ha ⟨p⟩
    induction p with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hstep _ _ ha hadj)
  -- the maximal trail is nonempty, so its start is a vertex of `γ`
  obtain ⟨e₀, he₀, hve₀⟩ := cubAA_mem_verts.1 hv
  obtain ⟨w₀, rfl⟩ := Sym2.mem_iff_exists.1 hve₀
  have hlpos : 0 < l.length := by
    have := hmax v [w₀] (by simp [cubAF_walkEdges]) (by simp [cubAF_walkEdges, he₀])
    simp at this
    omega
  obtain ⟨w, l', hl'⟩ := List.exists_cons_of_length_pos hlpos
  have hy : y ∈ cubAA_verts γ := by
    refine cubAA_mem_verts.2 ⟨s(y, w), hsub _ ?_, Sym2.mem_mk_left _ _⟩
    rw [hl', cubAF_walkEdges]
    exact List.mem_cons_self ..
  have hvV := hreach y v ⟨[], l, rfl, by simp⟩ (hconn y hy v hv)
  -- the maximal trail uses every edge of `γ`
  have hcover : (cubAF_walkEdges y l).toFinset = γ := by
    ext e
    rw [List.mem_toFinset]
    refine ⟨hsub e, fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∈ cubAA_verts γ := cubAA_mem_verts.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
      obtain ⟨l₁, l₂, hl, hu⟩ := hreach v a hvV (hconn v hv a ha)
      exact hfull l₁ l₂ hl _ he (hu ▸ Sym2.mem_mk_left _ _)
  -- rotate the maximal trail to start at `v`
  obtain ⟨l₁, l₂, rfl, rfl⟩ := hvV
  have hperm := cubAF_eu_rotate_perm y l₁ l₂ hclosed
  have hnd' := hperm.nodup_iff.mpr hnd
  refine ⟨l₂ ++ l₁, ?_, hnd', ?_, ?_⟩
  · rw [← cubAF_eu_length_walkEdges (l₁.getLastD y), ← List.toFinset_card_of_nodup hnd',
      List.toFinset_eq_of_perm _ _ hperm, hcover]
  · rw [List.toFinset_eq_of_perm _ _ hperm, hcover]
  · rw [cubAF_eu_getLast_cons]
    exact cubAF_eu_rotate_end y l₁ l₂ hclosed

/-- **Lemma 6.2, vertex bound** (tex 1116-1127): every polymer of a simple graph satisfies
`|V(γ)| ≤ |γ|` (each of its vertices has positive even degree, and the degrees sum to
`2|γ|`). -/
theorem cubAF_card_verts_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {γ : Finset (Sym2 V)} (hγ : γ ∈ cubAF_polymers E) :
    (cubAA_verts γ).card ≤ γ.card := by
  simp only [cubAF_polymers, cubAF_IsPolymer, Finset.mem_filter, Finset.mem_powerset] at hγ
  obtain ⟨-, -, hsub, -, heven⟩ := hγ
  have h2 : ∀ u ∈ cubAA_verts γ, 2 ≤ cubAA_deg γ u := by
    intro u hu
    have hpos := cubAA_deg_pos_iff.2 hu
    obtain ⟨m, hm⟩ := heven u
    omega
  have hsum := cubAA_sum_deg γ (fun e he ↦ hE e (hsub he)) (cubAA_verts γ) subset_rfl
  have : (cubAA_verts γ).card * 2 ≤ ∑ u ∈ cubAA_verts γ, cubAA_deg γ u := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum h2
  omega

/-! ### Counting walks -/

/-- The neighbours of `u` in the graph with edge set `E`: the vertices `w` with `{u, w} ∈ E`. -/
def cubAF_eu_nbrs (E : Finset (Sym2 V)) (u : V) : Finset V :=
  (cubAA_verts E).filter fun w ↦ s(u, w) ∈ E

/-- A vertex has at most `deg_E(u)` neighbours (`w ↦ {u, w}` is injective). -/
theorem cubAF_eu_card_nbrs_le (E : Finset (Sym2 V)) (u : V) :
    (cubAF_eu_nbrs E u).card ≤ cubAA_deg E u := by
  unfold cubAF_eu_nbrs cubAA_deg
  refine Finset.card_le_card_of_injOn (fun w ↦ s(u, w)) ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨hw.2, Sym2.mem_mk_left _ _⟩
  · intro a _ b _ h
    exact Sym2.congr_right.1 h

/-- The finite set `cubAF_eu_walks E u k` of walks of length `k` from `u` along edges of `E`,
given as vertex lists: a walk of length `k + 1` is a neighbour `w` of `u` followed by a walk of
length `k` from `w`. -/
def cubAF_eu_walks (E : Finset (Sym2 V)) : V → ℕ → Finset (List V)
  | _, 0 => {[]}
  | u, k + 1 => (cubAF_eu_nbrs E u).biUnion fun w ↦ (cubAF_eu_walks E w k).image (List.cons w)

/-- If every degree of `E` is at most `Δ`, there are at most `Δ^k` walks of length `k` from
any vertex. -/
theorem cubAF_eu_card_walks_le (E : Finset (Sym2 V)) (Δ : ℕ) (hdeg : ∀ u : V, cubAA_deg E u ≤ Δ)
    (u : V) (k : ℕ) : (cubAF_eu_walks E u k).card ≤ Δ ^ k := by
  induction k generalizing u with
  | zero => simp [cubAF_eu_walks]
  | succ k ih =>
    rw [cubAF_eu_walks]
    calc _ ≤ ∑ w ∈ cubAF_eu_nbrs E u, ((cubAF_eu_walks E w k).image (List.cons w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ cubAF_eu_nbrs E u, Δ ^ k :=
          Finset.sum_le_sum fun w _ ↦ Finset.card_image_le.trans (ih w)
      _ = (cubAF_eu_nbrs E u).card * Δ ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ k := Nat.mul_le_mul_right _ ((cubAF_eu_card_nbrs_le E u).trans (hdeg u))
      _ = Δ ^ (k + 1) := by ring

/-- Every walk from `u` along edges of `E` belongs to the walk set of its length. -/
theorem cubAF_eu_mem_walks (E : Finset (Sym2 V)) (u : V) (l : List V)
    (h : ∀ e ∈ cubAF_walkEdges u l, e ∈ E) : l ∈ cubAF_eu_walks E u l.length := by
  induction l generalizing u with
  | nil => simp [cubAF_eu_walks]
  | cons w l ih =>
    simp only [cubAF_walkEdges, List.mem_cons, forall_eq_or_imp] at h
    rw [List.length_cons, cubAF_eu_walks]
    refine Finset.mem_biUnion.2 ⟨w, ?_, Finset.mem_image.2 ⟨l, ih w h.2, rfl⟩⟩
    exact Finset.mem_filter.2 ⟨cubAA_mem_verts.2 ⟨_, h.1, Sym2.mem_mk_right _ _⟩, h.1⟩

/-- **Lemma 6.2, counting rooted polymers** (tex 1113-1148): in a simple graph of maximum
degree at most `Δ`, at most `Δ^k` polymers `γ` with `v ∈ V(γ)` have `|γ| = k` (an Euler circuit
from `v` is a walk of length `k` along edges of `G`, and it recovers `γ`). -/
theorem cubAF_card_polymersAt_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ Δ) (v : V) (k : ℕ) :
    ((cubAF_polymersAt E v).filter fun γ ↦ γ.card = k).card ≤ Δ ^ k := by
  have hsub : (cubAF_polymersAt E v).filter (fun γ ↦ γ.card = k) ⊆
      (cubAF_eu_walks E v k).image fun l ↦ (cubAF_walkEdges v l).toFinset := by
    intro γ hγ
    simp only [cubAF_polymersAt, cubAF_polymers, cubAF_IsPolymer, Finset.mem_filter,
      Finset.mem_powerset] at hγ
    obtain ⟨⟨⟨-, -, hsubE, hconn, heven⟩, hv⟩, hk⟩ := hγ
    obtain ⟨l, hl, -, hset, -⟩ :=
      cubAF_exists_euler_circuit γ (fun e he ↦ hE e (hsubE he)) heven hconn hv
    refine Finset.mem_image.2 ⟨l, ?_, hset⟩
    rw [← hk, ← hl]
    exact cubAF_eu_mem_walks E v l fun e he ↦ hsubE (hset ▸ List.mem_toFinset.2 he)
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (cubAF_eu_card_walks_le E Δ hdeg v k))

end Ising3D
