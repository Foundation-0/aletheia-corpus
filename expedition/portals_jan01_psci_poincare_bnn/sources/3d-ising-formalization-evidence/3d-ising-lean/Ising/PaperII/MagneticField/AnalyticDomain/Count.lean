import Ising.PaperII.MagneticField.AnalyticDomain.Definitions
import Ising.PaperII.Cubic.AnalyticPressure.Euler

/-!
# Counting rooted connected edge sets (stage ExAK, tex l.4008)

Paper: `cubic_ising_onsager.tex`, appendix `field:app-locality`, l.4008: on a graph of maximum
degree `Δ` there are at most `Δ^{2m}` connected `m`-edge sets containing a prescribed vertex
(`36^m` for `Δ = 6`): "double the edges and use a deterministically chosen Euler walk of length
`2m` starting at that vertex, which determines the edge set".

* `exAK_ct_exists_cover_walk`: a connected edge set `γ` has, from each of its vertices `u`, a
  walk of length exactly `2|γ|` whose set of traversed edges is `γ`;
* `exAK_ct_card_verts_le`: a nonempty connected edge set has at most `|γ| + 1` vertices
  ("deleting the rest of the polymer uses at most `m` additional vertices", tex l.4011);
* `exAK_ct_card_polymersAt_le`: at most `(Δ²)^m` polymers with `m` edges contain a given vertex.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Covering walks with a vertex count** (tex l.4008-4011). A connected edge set `γ` has, from
each of its vertices `u`, a walk of length exactly `2|γ|` whose set of traversed edges is `γ`,
and `γ` has at most `|γ| + 1` vertices. Among the pairs of an edge set `A ⊆ γ` and a walk from
`u` of length `2|A|` with edge set `A` and at most `|A| + 1` visited vertices, take one with
`|A|` maximal; if `A ≠ γ`, connectedness gives an edge `s(a, b) ∈ γ \ A` with `a` visited, and
inserting the detour `a, b, a` into the walk at a visit of `a` contradicts maximality. -/
theorem exAK_ct_cover_aux (γ : Finset (Sym2 V)) (hconn : cubAA_IsConn γ) {u : V}
    (hu : u ∈ cubAA_verts γ) :
    ∃ l : List V, l.length = 2 * γ.card ∧ (cubAF_walkEdges u l).toFinset = γ ∧
      (cubAA_verts γ).card ≤ γ.card + 1 := by
  classical
  -- a partial covering walk with the largest possible edge set
  obtain ⟨A, l, hAsub, hAcard, hlen, hset, hcard⟩ := Nat.findGreatest_spec (m := 0)
    (n := γ.card)
    (P := fun n ↦ ∃ (A : Finset (Sym2 V)) (l : List V), A ⊆ γ ∧ A.card = n ∧
      l.length = 2 * A.card ∧ (cubAF_walkEdges u l).toFinset = A ∧
      (insert u (cubAA_verts A)).card ≤ A.card + 1)
    (Nat.zero_le _) ⟨∅, [], by simp, by simp, by simp, by simp [cubAF_walkEdges],
      by simp [cubAA_verts]⟩
  have hmax : ∀ (B : Finset (Sym2 V)) (k : List V), B ⊆ γ → k.length = 2 * B.card →
      (cubAF_walkEdges u k).toFinset = B → (insert u (cubAA_verts B)).card ≤ B.card + 1 →
      B.card ≤ A.card := fun B k h1 h2 h3 h4 ↦ by
    rw [hAcard]
    exact Nat.le_findGreatest (Finset.card_le_card h1) ⟨B, k, h1, rfl, h2, h3, h4⟩
  -- an edge of `γ` outside `A` has no visited endpoint: otherwise the walk extends
  have hext : ∀ a b : V, s(a, b) ∈ γ → s(a, b) ∉ A → a ∉ insert u (cubAA_verts A) := by
    intro a b hab hnA ha
    have hsplit : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ a = l₁.getLastD u := by
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨[], l, rfl, rfl⟩
      · obtain ⟨e, he, hae⟩ := cubAA_mem_verts.1 ha
        exact cubAF_eu_exists_split u l e a (List.mem_toFinset.1 (hset ▸ he)) hae
    obtain ⟨l₁, l₂, rfl, rfl⟩ := hsplit
    have hw : (cubAF_walkEdges u (l₁ ++ b :: l₁.getLastD u :: l₂)).toFinset =
        insert s(l₁.getLastD u, b) A := by
      rw [← hset, cubAF_eu_walkEdges_append, cubAF_eu_walkEdges_append]
      ext e
      simp only [cubAF_walkEdges, List.toFinset_append, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert, List.mem_toFinset, Sym2.eq_swap (a := b)]
      tauto
    have hv : insert u (cubAA_verts (insert s(l₁.getLastD u, b) A)) ⊆
        insert b (insert u (cubAA_verts A)) := by
      intro z hz
      simp only [Finset.mem_insert, cubAA_mem_verts, exists_eq_or_imp, Sym2.mem_iff] at hz ⊢
      rcases hz with h | (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (h ▸ (by simpa [cubAA_mem_verts] using ha))
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hlen2 : (l₁ ++ b :: l₁.getLastD u :: l₂).length =
        2 * (insert s(l₁.getLastD u, b) A).card := by
      rw [Finset.card_insert_of_notMem hnA]
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    have hcard2 : (insert u (cubAA_verts (insert s(l₁.getLastD u, b) A))).card ≤
        (insert s(l₁.getLastD u, b) A).card + 1 := by
      rw [Finset.card_insert_of_notMem hnA]
      exact (Finset.card_le_card hv).trans ((Finset.card_insert_le _ _).trans (by omega))
    have := hmax _ _ (Finset.insert_subset hab hAsub) hlen2 hw hcard2
    rw [Finset.card_insert_of_notMem hnA] at this
    omega
  -- the visited vertices are closed along the edges of `γ`
  have hreach : ∀ x z : V, x ∈ insert u (cubAA_verts A) →
      (SimpleGraph.fromEdgeSet (γ : Set (Sym2 V))).Reachable x z →
        z ∈ insert u (cubAA_verts A) := by
    rintro x z hx ⟨p⟩
    induction p with
    | nil => exact hx
    | @cons x y _ hadj _ ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      refine ih ?_
      by_cases hxyA : s(x, y) ∈ A
      · exact Finset.mem_insert_of_mem (cubAA_mem_verts.2 ⟨_, hxyA, Sym2.mem_mk_right _ _⟩)
      · exact absurd hx (hext x y (by exact_mod_cast hadj.1) hxyA)
  -- hence every vertex of the connected set `γ` is visited, and `A = γ`
  have hAγ : A = γ := by
    by_contra hne
    obtain ⟨e, heγ, heA⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hAsub, hne⟩)
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∈ cubAA_verts γ := cubAA_mem_verts.2 ⟨_, heγ, Sym2.mem_mk_left _ _⟩
      exact hext a b heγ heA (hreach u a (Finset.mem_insert_self _ _) (hconn u hu a ha))
  subst hAγ
  refine ⟨l, hlen, hset, ?_⟩
  rwa [Finset.insert_eq_of_mem hu] at hcard

/-- **Covering walks** (tex l.4008). A connected edge set `γ` has, from each of its vertices
`u`, a walk `u, l₁, …, l_{2|γ|}` of length exactly `2|γ|` whose set of traversed edges is `γ`
(every edge is traversed, e.g. once in each direction). -/
theorem exAK_ct_exists_cover_walk (γ : Finset (Sym2 V)) (hconn : cubAA_IsConn γ) {u : V}
    (hu : u ∈ cubAA_verts γ) :
    ∃ l : List V, l.length = 2 * γ.card ∧ (cubAF_walkEdges u l).toFinset = γ := by
  obtain ⟨l, hl, hset, -⟩ := exAK_ct_cover_aux γ hconn hu
  exact ⟨l, hl, hset⟩

/-- A nonempty connected edge set `γ` has at most `|γ| + 1` vertices (tex l.4011). -/
theorem exAK_ct_card_verts_le (γ : Finset (Sym2 V)) (hne : γ.Nonempty)
    (hconn : cubAA_IsConn γ) : (cubAA_verts γ).card ≤ γ.card + 1 := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨-, -, -, h⟩ :=
      exAK_ct_cover_aux γ hconn (cubAA_mem_verts.2 ⟨_, he, Sym2.mem_mk_left a b⟩)
    exact h

/-- **Counting rooted polymers** (tex l.4008). In a graph all of whose degrees are at most `Δ`,
at most `(Δ²)^m` polymers (nonempty connected edge sets) with `m` edges contain the vertex `u`;
for `Δ = 6` this is the bound `36^m` of the paper. -/
theorem exAK_ct_card_polymersAt_le (E : Finset (Sym2 V)) (Δ : ℕ)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ Δ) (u : V) (m : ℕ) :
    ((exAK_polymersAt E u).filter fun γ ↦ γ.card = m).card ≤ (Δ ^ 2) ^ m := by
  have hsub : (exAK_polymersAt E u).filter (fun γ ↦ γ.card = m) ⊆
      (cubAF_eu_walks E u (2 * m)).image fun l ↦ (cubAF_walkEdges u l).toFinset := by
    intro γ hγ
    simp only [exAK_polymersAt, exAK_polymers, exAK_IsPolymer, Finset.mem_filter,
      Finset.mem_powerset] at hγ
    obtain ⟨⟨⟨-, -, hsubE, hconn⟩, hu⟩, hm⟩ := hγ
    obtain ⟨l, hl, hset⟩ := exAK_ct_exists_cover_walk γ hconn hu
    refine Finset.mem_image.2 ⟨l, ?_, hset⟩
    rw [← hm, ← hl]
    exact cubAF_eu_mem_walks E u l fun e he ↦ hsubE (hset ▸ List.mem_toFinset.2 he)
  calc _ ≤ ((cubAF_eu_walks E u (2 * m)).image fun l ↦ (cubAF_walkEdges u l).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (cubAF_eu_walks E u (2 * m)).card := Finset.card_image_le
    _ ≤ Δ ^ (2 * m) := cubAF_eu_card_walks_le E Δ hdeg u (2 * m)
    _ = (Δ ^ 2) ^ m := pow_mul Δ 2 m

end Ising3D
