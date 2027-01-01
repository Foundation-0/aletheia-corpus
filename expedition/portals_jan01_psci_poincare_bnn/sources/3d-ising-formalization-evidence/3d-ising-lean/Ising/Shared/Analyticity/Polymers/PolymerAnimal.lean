import Ising.Shared.Foundations.Prelude

/-!
# Lattice animals: counting connected vertex sets in a graph of bounded degree

In a graph in which every vertex of `Λ` has at most `Δ` neighbours in `Λ`, the number of
connected sets `γ ⊆ Λ` of size `n` containing a given vertex `x` is at most `Δ ^ (2 (n - 1))`
(`ottPolymer_card_animals_le`), in particular at most `(Δ²)ⁿ`.

The proof encodes a connected set by a walk from `x` of length `2 (n - 1)` visiting exactly its
vertices: such a walk is built by splicing a detour `u → v → u` into a walk covering `k` vertices
(`ottPolymer_exists_walk_card`), and a walk from `x` of length `m` is one of at most `Δ ^ m`
lists (`ottPolymer_card_walks_le`). The weighted form `ottPolymer_sum_animals_le` reads
`Σ_γ b ^ |γ| ≤ 2 b` as soon as `Δ² b ≤ 1/2`.
-/

namespace Ising3D

variable {V : Type*}

/-- A proper non-empty subset `S` of a connected vertex set `γ` has an edge leaving it inside
`γ`. -/
theorem ottPolymer_exists_adj_of_connected {G : SimpleGraph V} {γ S : Finset V}
    (hconn : (G.induce (γ : Set V)).Connected) (hS : S ⊆ γ) (hne : S.Nonempty) (hSγ : S ≠ γ) :
    ∃ u ∈ S, ∃ v ∈ γ, v ∉ S ∧ G.Adj u v := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hbγ, hbS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hS, hSγ⟩)
  obtain ⟨p⟩ := hconn.preconnected ⟨a, Finset.mem_coe.2 (hS ha)⟩ ⟨b, Finset.mem_coe.2 hbγ⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {y | (y : V) ∈ S} ha hbS
  exact ⟨d.toProd.1, hd1, d.toProd.2, Finset.mem_coe.1 d.toProd.2.2, hd2,
    SimpleGraph.induce_adj.1 d.adj⟩

/-- The lists `l` of `m` vertices of `Λ` such that `x :: l` is a walk of the graph. -/
def ottPolymer_walks [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Λ : Finset V) :
    ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | m + 1, x => (Λ.filter (G.Adj x)).biUnion fun y ↦ (ottPolymer_walks G Λ m y).image (y :: ·)

/-- There are at most `Δ ^ m` walks of length `m` from a given vertex. -/
theorem ottPolymer_card_walks_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) (m : ℕ) :
    ∀ x ∈ Λ, (ottPolymer_walks G Λ m x).card ≤ Δ ^ m := by
  induction m with
  | zero =>
    intro x _
    simp [ottPolymer_walks]
  | succ m ih =>
    intro x hx
    rw [ottPolymer_walks]
    calc ((Λ.filter (G.Adj x)).biUnion fun y ↦ (ottPolymer_walks G Λ m y).image (y :: ·)).card
        ≤ ∑ y ∈ Λ.filter (G.Adj x), ((ottPolymer_walks G Λ m y).image (y :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Λ.filter (G.Adj x), Δ ^ m := Finset.sum_le_sum fun y hy ↦
          Finset.card_image_le.trans (ih y (Finset.mem_filter.1 hy).1)
      _ = (Λ.filter (G.Adj x)).card * Δ ^ m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ m := Nat.mul_le_mul_right _ (hΔ x hx)
      _ = Δ ^ (m + 1) := (pow_succ' Δ m).symm

/-- Every walk from `x` through vertices of `Λ` is listed in `ottPolymer_walks`. -/
theorem ottPolymer_mem_walks [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} (l : List V) :
    ∀ x : V, List.IsChain G.Adj (x :: l) → (∀ y ∈ l, y ∈ Λ) →
      l ∈ ottPolymer_walks G Λ l.length x := by
  induction l with
  | nil =>
    intro x _ _
    simp [ottPolymer_walks]
  | cons y l ih =>
    intro x hch hl
    rw [List.isChain_cons_cons] at hch
    rw [List.length_cons, ottPolymer_walks, Finset.mem_biUnion]
    exact ⟨y, Finset.mem_filter.2 ⟨hl y List.mem_cons_self, hch.1⟩, Finset.mem_image.2
      ⟨l, ih y hch.2 fun z hz ↦ hl z (List.mem_cons_of_mem _ hz), rfl⟩⟩

/-- In a connected vertex set `γ ∋ x`, for every `k < |γ|` there is a walk from `x` with
`2 k` steps visiting exactly `k + 1` vertices, all in `γ`. -/
theorem ottPolymer_exists_walk_card [DecidableEq V] {G : SimpleGraph V} {γ : Finset V}
    (hconn : (G.induce (γ : Set V)).Connected) {x : V} (hx : x ∈ γ) (k : ℕ) :
    k + 1 ≤ γ.card → ∃ L : List V, L.head? = some x ∧ L.length = 2 * k + 1 ∧
      List.IsChain G.Adj L ∧ L.toFinset ⊆ γ ∧ L.toFinset.card = k + 1 := by
  induction k with
  | zero =>
    intro _
    exact ⟨[x], rfl, rfl, by simp, by simpa using hx, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hhead, hlen, hch, hsub, hcard⟩ := ih (by omega)
    have hne : L.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    have hneq : L.toFinset ≠ γ := fun h ↦ by
      rw [h] at hcard
      omega
    obtain ⟨u, hu, v, hvγ, hvL, huv⟩ := ottPolymer_exists_adj_of_connected hconn hsub hne hneq
    obtain ⟨p, s, rfl⟩ := List.append_of_mem (List.mem_toFinset.1 hu)
    have hT : (p ++ u :: v :: u :: s).toFinset = insert v (p ++ u :: s).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
      tauto
    refine ⟨p ++ u :: v :: u :: s, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append] at hhead ⊢
      exact hhead
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    · rw [List.isChain_append] at hch ⊢
      refine ⟨hch.1, ?_, hch.2.2⟩
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨huv, huv.symm, hch.2.1⟩
    · rw [hT]
      exact Finset.insert_subset hvγ hsub
    · rw [hT, Finset.card_insert_of_notMem hvL, hcard]

/-- **Lattice-animal bound.** If every vertex of `Λ` has at most `Δ` neighbours in `Λ`, then any
collection `A` of connected subsets of `Λ` of size `n` containing the vertex `x` has at most
`Δ ^ (2 (n - 1))` members. -/
theorem ottPolymer_card_animals_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) (x : V) (n : ℕ)
    (A : Finset (Finset V))
    (hA : ∀ γ ∈ A, γ ⊆ Λ ∧ x ∈ γ ∧ γ.card = n ∧ (G.induce (γ : Set V)).Connected) :
    A.card ≤ Δ ^ (2 * (n - 1)) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  · simp
  have hxΛ : x ∈ Λ := (hA γ₀ hγ₀).1 (hA γ₀ hγ₀).2.1
  have hex : ∀ γ ∈ A, ∃ l : List V, l.length = 2 * (n - 1) ∧ List.IsChain G.Adj (x :: l) ∧
      (∀ y ∈ l, y ∈ Λ) ∧ insert x l.toFinset = γ := by
    intro γ hγ
    obtain ⟨hγΛ, hxγ, hcard, hconn⟩ := hA γ hγ
    have hn : 1 ≤ γ.card := Finset.card_pos.2 ⟨x, hxγ⟩
    obtain ⟨L, hhead, hlen, hch, hsub, hc⟩ :=
      ottPolymer_exists_walk_card hconn hxγ (n - 1) (by omega)
    have hLγ : L.toFinset = γ := Finset.eq_of_subset_of_card_le hsub (by omega)
    cases L with
    | nil => simp at hhead
    | cons y l =>
      obtain rfl : y = x := by simpa using hhead
      refine ⟨l, by simpa using hlen, hch, fun z hz ↦ hγΛ (hsub ?_), ?_⟩
      · exact List.mem_toFinset.2 (List.mem_cons_of_mem _ hz)
      · rw [← hLγ, List.toFinset_cons]
  choose! c hc using hex
  calc A.card ≤ (ottPolymer_walks G Λ (2 * (n - 1)) x).card := by
        refine Finset.card_le_card_of_injOn c (fun γ hγ ↦ ?_) fun γ hγ γ' hγ' h ↦ ?_
        · have h := ottPolymer_mem_walks G (c γ) x (hc γ hγ).2.1 (hc γ hγ).2.2.1
          rw [(hc γ hγ).1] at h
          exact Finset.mem_coe.2 h
        · rw [← (hc γ hγ).2.2.2, ← (hc γ' hγ').2.2.2, h]
    _ ≤ Δ ^ (2 * (n - 1)) := ottPolymer_card_walks_le G hΔ _ x hxΛ

open Classical in
/-- **Lattice-animal bound**, literal form: the number of connected subsets of `Λ` of size `n`
containing `x` is at most `Δ ^ (2 (n - 1))`. -/
theorem ottPolymer_card_animals_filter_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ)
    (x : V) (n : ℕ) :
    (Λ.powerset.filter fun γ : Finset V ↦
      x ∈ γ ∧ γ.card = n ∧ (G.induce (γ : Set V)).Connected).card ≤ Δ ^ (2 * (n - 1)) :=
  ottPolymer_card_animals_le G hΔ x n _ fun _ hγ ↦
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hγ).1, (Finset.mem_filter.1 hγ).2⟩

/-- **Lattice-animal bound**, without an ambient region: if no vertex has more than `Δ`
neighbours, then any collection `A` of connected vertex sets of size `n` containing the vertex
`x` has at most `Δ ^ (2 (n - 1))` members. -/
theorem ottPolymer_card_animals_le_of_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ (v : V) (B : Finset V), (∀ u ∈ B, G.Adj v u) → B.card ≤ Δ)
    (x : V) (n : ℕ) (A : Finset (Finset V))
    (hA : ∀ γ ∈ A, x ∈ γ ∧ γ.card = n ∧ (G.induce (γ : Set V)).Connected) :
    A.card ≤ Δ ^ (2 * (n - 1)) :=
  ottPolymer_card_animals_le G (Λ := A.biUnion id)
    (fun v _ ↦ hΔ v _ fun _ hu ↦ (Finset.mem_filter.1 hu).2) x n A
    fun γ hγ ↦ ⟨fun _ hy ↦ Finset.mem_biUnion.2 ⟨γ, hγ, hy⟩, hA γ hγ⟩

/-- **Weighted lattice-animal bound.** If every vertex of `Λ` has at most `Δ` neighbours in `Λ`
and `Δ² b ≤ 1/2`, then `Σ_γ b ^ |γ| ≤ 2 b`, the sum running over any collection `P` of connected
subsets of `Λ` containing the vertex `x`. -/
theorem ottPolymer_sum_animals_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) (x : V)
    (P : Finset (Finset V))
    (hP : ∀ γ ∈ P, γ ⊆ Λ ∧ x ∈ γ ∧ (G.induce (γ : Set V)).Connected) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (Δ : ℝ) ^ 2 * b ≤ 1 / 2) : ∑ γ ∈ P, b ^ γ.card ≤ 2 * b := by
  have hq0 : 0 ≤ (Δ : ℝ) ^ 2 * b := mul_nonneg (by positivity) hb0
  -- sets of size `m + 1`: the lattice-animal bound
  have hfiber : ∀ m : ℕ, ∑ γ ∈ P.filter (fun γ ↦ γ.card = m + 1), b ^ γ.card ≤
      b * ((Δ : ℝ) ^ 2 * b) ^ m := by
    intro m
    have hcard := ottPolymer_card_animals_le G hΔ x (m + 1) (P.filter fun γ ↦ γ.card = m + 1)
      fun γ hγ ↦ ⟨(hP γ (Finset.mem_filter.1 hγ).1).1, (hP γ (Finset.mem_filter.1 hγ).1).2.1,
        (Finset.mem_filter.1 hγ).2, (hP γ (Finset.mem_filter.1 hγ).1).2.2⟩
    rw [Nat.add_sub_cancel] at hcard
    have hcard' : ((P.filter fun γ ↦ γ.card = m + 1).card : ℝ) ≤ ((Δ : ℝ) ^ 2) ^ m := by
      rw [← pow_mul]
      exact_mod_cast hcard
    calc ∑ γ ∈ P.filter (fun γ ↦ γ.card = m + 1), b ^ γ.card
        = ∑ γ ∈ P.filter (fun γ ↦ γ.card = m + 1), b ^ (m + 1) :=
          Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.1 hγ).2]
      _ = (P.filter fun γ ↦ γ.card = m + 1).card * b ^ (m + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Δ : ℝ) ^ 2) ^ m * b ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hcard' (pow_nonneg hb0 _)
      _ = b * ((Δ : ℝ) ^ 2 * b) ^ m := by
          rw [mul_pow]
          ring
  have hzero : ∑ γ ∈ P.filter (fun γ ↦ γ.card = 0), b ^ γ.card = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    obtain ⟨hγP, hc⟩ := Finset.mem_filter.1 hγ
    have hx := (hP γ hγP).2.1
    rw [Finset.card_eq_zero.1 hc] at hx
    exact absurd hx (Finset.notMem_empty x)
  have hgroup : ∑ γ ∈ P, b ^ γ.card = ∑ n ∈ Finset.range (Λ.card + 1),
      ∑ γ ∈ P.filter (fun γ ↦ γ.card = n), b ^ γ.card :=
    (Finset.sum_fiberwise_of_maps_to (fun γ hγ ↦ Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (hP γ hγ).1))) _).symm
  calc ∑ γ ∈ P, b ^ γ.card
      = ∑ m ∈ Finset.range Λ.card, ∑ γ ∈ P.filter (fun γ ↦ γ.card = m + 1), b ^ γ.card := by
        rw [hgroup, Finset.sum_range_succ', hzero, add_zero]
    _ ≤ ∑ m ∈ Finset.range Λ.card, b * ((Δ : ℝ) ^ 2 * b) ^ m :=
        Finset.sum_le_sum fun m _ ↦ hfiber m
    _ = b * ∑ m ∈ Finset.range Λ.card, ((Δ : ℝ) ^ 2 * b) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ b * 2 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ ↦
        pow_le_pow_left₀ hq0 hb m).trans (sum_geometric_two_le _)) hb0
    _ = 2 * b := mul_comm _ _

end Ising3D
