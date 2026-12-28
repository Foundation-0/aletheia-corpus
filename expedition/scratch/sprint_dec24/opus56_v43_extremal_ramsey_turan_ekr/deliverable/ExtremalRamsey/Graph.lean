import ExtremalRamsey.Counting

/-!
# Finite simple graphs

Adjacency is a Boolean function, so it is decidable. Degrees and cliques make sense on every finite
vertex type. Edges are counted on `Fin n` as pairs `i < j`.
-/

namespace ExtremalRamsey

universe u v

/-- A simple graph: symmetric adjacency without loops. -/
structure Graph (V : Type u) where
  /-- Adjacency. -/
  adj : V → V → Bool
  /-- Adjacency is symmetric. -/
  symm : ∀ x y, adj x y = adj y x
  /-- No vertex is adjacent to itself. -/
  irrefl : ∀ x, adj x x = false

namespace Graph

variable {V : Type u}

theorem adj_symm (G : Graph V) {x y : V} (h : G.adj x y = true) : G.adj y x = true := G.symm x y ▸ h

theorem ne_of_adj (G : Graph V) {x y : V} (h : G.adj x y = true) : x ≠ y := by
  rintro rfl
  rw [G.irrefl] at h
  cases h

/-- The complement graph. -/
def compl [DecidableEq V] (G : Graph V) : Graph V where
  adj x y := !decide (x = y) && !G.adj x y
  symm x y := by rw [G.symm x y, decide_eq_decide.2 (eq_comm (a := x) (b := y))]
  irrefl x := by simp

theorem compl_adj [DecidableEq V] {G : Graph V} {x y : V} :
    G.compl.adj x y = true ↔ x ≠ y ∧ G.adj x y = false := by
  simp [compl]

/-- The graph on `W` that a map `W → V` pulls back. -/
def pullback {W : Type v} (G : Graph V) (f : W → V) : Graph W where
  adj x y := G.adj (f x) (f y)
  symm _ _ := G.symm _ _
  irrefl _ := G.irrefl _

/-- The graph with one more edge `u v`. -/
def addEdge [DecidableEq V] (G : Graph V) (u v : V) (h : u ≠ v) : Graph V where
  adj x y := G.adj x y || (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))
  symm x y := by rw [G.symm x y]; cases G.adj y x <;> simp [Bool.or_comm, Bool.and_comm]
  irrefl x := by
    simp only [G.irrefl, Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_iff,
      decide_eq_false_iff_not]
    exact ⟨fun a b => h (a ▸ b), fun a b => h (b ▸ a)⟩

/-- The degree of a vertex. -/
noncomputable def deg [Fintype V] (G : Graph V) (x : V) : Nat := card fun y => G.adj x y = true

/-- The number of edges of a graph on `Fin n`: adjacent pairs `i < j`. -/
noncomputable def edges {n : Nat} (G : Graph (Fin n)) : Nat :=
  card fun p : Fin n × Fin n => p.1 < p.2 ∧ G.adj p.1 p.2 = true

/-- **Handshaking lemma**: the degrees sum to twice the number of edges. -/
theorem handshake {n : Nat} (G : Graph (Fin n)) : sum G.deg = 2 * G.edges := by
  have h1 : sum G.deg = card fun p : Fin n × Fin n => G.adj p.1 p.2 = true :=
    (card_pairs fun x y => G.adj x y = true).symm
  have h2 : (card fun p : Fin n × Fin n => G.adj p.1 p.2 = true ∧ ¬ p.1 < p.2) = G.edges := by
    refine Nat.le_antisymm (card_le_of_inj Prod.swap ?_ ?_) (card_le_of_inj Prod.swap ?_ ?_)
    · rintro ⟨x, y⟩ ⟨h, h'⟩
      refine ⟨?_, G.adj_symm h⟩
      have := G.ne_of_adj h
      exact Nat.lt_of_le_of_ne (Nat.not_lt.1 h') fun e => this (Fin.ext e.symm)
    · rintro ⟨x, y⟩ ⟨x', y'⟩ _ _ e
      cases e; rfl
    · rintro ⟨x, y⟩ ⟨h, h'⟩
      exact ⟨G.adj_symm h', Nat.not_lt.2 (Nat.le_of_lt h)⟩
    · rintro ⟨x, y⟩ ⟨x', y'⟩ _ _ e
      cases e; rfl
  have h3 : (card fun p : Fin n × Fin n => G.adj p.1 p.2 = true ∧ p.1 < p.2) = G.edges :=
    card_congr fun p => And.comm
  rw [h1, card_split _ fun p : Fin n × Fin n => p.1 < p.2, h2, h3]
  omega

/-- The number of vertices of odd degree is even, in the form used for regular graphs: a graph on
`n` vertices whose degrees all equal `d` has `n d` even. -/
theorem even_of_regular {n d : Nat} (G : Graph (Fin n)) (h : ∀ x, G.deg x = d) :
    n * d = 2 * G.edges := by
  rw [← G.handshake, sum_congr h, sum_const, size_fin]

/-! ## Cliques and independent sets -/

/-- Some `k` distinct vertices inside `S` are pairwise adjacent. -/
def CliqueIn (G : Graph V) (S : V → Prop) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ (∀ x, x ∈ l → S x) ∧ l.Pairwise fun x y => G.adj x y = true

/-- Some `k` distinct vertices inside `S` are pairwise not adjacent. -/
def IndepIn (G : Graph V) (S : V → Prop) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ (∀ x, x ∈ l → S x) ∧ l.Pairwise fun x y => x ≠ y ∧ G.adj x y = false

/-- The graph contains `K_k`. -/
def HasClique (G : Graph V) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ l.Pairwise fun x y => G.adj x y = true

/-- The graph contains `k` pairwise nonadjacent vertices. -/
def HasIndep (G : Graph V) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ l.Pairwise fun x y => x ≠ y ∧ G.adj x y = false

theorem cliqueIn_univ {G : Graph V} {k : Nat} : G.CliqueIn (fun _ => True) k ↔ G.HasClique k :=
  ⟨fun ⟨l, h1, _, h2⟩ => ⟨l, h1, h2⟩, fun ⟨l, h1, h2⟩ => ⟨l, h1, fun _ _ => trivial, h2⟩⟩

theorem indepIn_univ {G : Graph V} {k : Nat} : G.IndepIn (fun _ => True) k ↔ G.HasIndep k :=
  ⟨fun ⟨l, h1, _, h2⟩ => ⟨l, h1, h2⟩, fun ⟨l, h1, h2⟩ => ⟨l, h1, fun _ _ => trivial, h2⟩⟩

theorem CliqueIn.toClique {G : Graph V} {S : V → Prop} {k : Nat} (h : G.CliqueIn S k) : G.HasClique k :=
  let ⟨l, h1, _, h2⟩ := h; ⟨l, h1, h2⟩

theorem IndepIn.toIndep {G : Graph V} {S : V → Prop} {k : Nat} (h : G.IndepIn S k) : G.HasIndep k :=
  let ⟨l, h1, _, h2⟩ := h; ⟨l, h1, h2⟩

theorem nodup_of_clique {G : Graph V} {l : List V} (h : l.Pairwise fun x y => G.adj x y = true) :
    l.Nodup := h.imp fun h => G.ne_of_adj h

/-- Pairs of distinct members of a duplicate-free list. -/
theorem pairwise_of_nodup {R : V → V → Prop} {l : List V} (h : l.Nodup)
    (hR : ∀ x y, x ∈ l → y ∈ l → x ≠ y → R x y) : l.Pairwise R :=
  List.Pairwise.imp_of_mem (fun hx hy hne => hR _ _ hx hy hne) h

/-- A symmetric relation holds between any two distinct members of a pairwise related list. -/
theorem rel_of_pairwise {R : V → V → Prop} (hs : ∀ x y, R x y → R y x) {l : List V}
    (h : l.Pairwise R) : ∀ x y, x ∈ l → y ∈ l → x ≠ y → R x y := by
  induction h with
  | nil => intro x y hx; cases hx
  | cons ha _ ih =>
    intro x y hx hy hne
    cases hx with
    | head => cases hy with
      | head => exact absurd rfl hne
      | tail _ hy => exact ha _ hy
    | tail _ hx => cases hy with
      | head => exact hs _ _ (ha _ hx)
      | tail _ hy => exact ih x y hx hy hne

/-- The same notion with subsets: `K_k` is a set of `k` pairwise adjacent vertices. -/
theorem hasClique_iff_set [Fintype V] {G : Graph V} {k : Nat} :
    G.HasClique k ↔ ∃ s : V → Prop, card s = k ∧ ∀ x y, s x → s y → x ≠ y → G.adj x y = true := by
  constructor
  · rintro ⟨l, h1, h2⟩
    exact ⟨fun x => x ∈ l, (card_eq_length (nodup_of_clique h2) fun _ => Iff.rfl).trans h1,
      rel_of_pairwise (fun _ _ h => G.adj_symm h) h2⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨l, hn, hl, hs⟩ := exists_list s
    exact ⟨l, hl.trans h1, pairwise_of_nodup hn fun x y hx hy => h2 x y ((hs x).1 hx) ((hs y).1 hy)⟩

/-- An independent set is a clique of the complement. -/
theorem hasIndep_iff_compl [DecidableEq V] {G : Graph V} {k : Nat} :
    G.HasIndep k ↔ G.compl.HasClique k := by
  simp only [HasIndep, HasClique, compl_adj]

theorem hasClique_iff_compl [DecidableEq V] {G : Graph V} {k : Nat} :
    G.HasClique k ↔ G.compl.HasIndep k := by
  have : ∀ x y, (x ≠ y ∧ G.compl.adj x y = false) ↔ G.adj x y = true := by
    intro x y
    constructor
    · rintro ⟨h1, h2⟩
      simpa [compl, h1] using h2
    · intro h
      exact ⟨G.ne_of_adj h, by simp [compl, h]⟩
  simp only [HasIndep, HasClique, this]

theorem hasIndep_iff_set [Fintype V] {G : Graph V} {k : Nat} :
    G.HasIndep k ↔ ∃ s : V → Prop, card s = k ∧ ∀ x y, s x → s y → x ≠ y → G.adj x y = false := by
  classical
  rw [hasIndep_iff_compl, hasClique_iff_set]
  constructor <;> rintro ⟨s, h1, h2⟩ <;> refine ⟨s, h1, fun x y hx hy hne => ?_⟩
  · exact (compl_adj.1 (h2 x y hx hy hne)).2
  · exact compl_adj.2 ⟨hne, h2 x y hx hy hne⟩

/-- A clique has at most as many vertices as the graph. -/
theorem clique_le_size [Fintype V] {G : Graph V} {k : Nat} (h : G.HasClique k) : k ≤ size V := by
  obtain ⟨l, h1, h2⟩ := h
  exact h1 ▸ Nat.le_trans (length_le_card (nodup_of_clique h2) fun _ _ => trivial) (card_le_size _)

theorem CliqueIn.mono {G : Graph V} {S : V → Prop} {j k : Nat} (h : G.CliqueIn S k) (hj : j ≤ k) :
    G.CliqueIn S j := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l.take j, by simp; omega, fun x hx => h2 x (List.mem_of_mem_take hx),
    h3.sublist (List.take_sublist _ _)⟩

/-- A clique inside the neighbourhood of `x`, together with `x`. -/
theorem CliqueIn.cons {G : Graph V} {S : V → Prop} {k : Nat} {x : V} (hx : S x)
    (h : G.CliqueIn (fun y => S y ∧ G.adj x y = true) k) : G.CliqueIn S (k + 1) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨x :: l, by simp [h1], fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => (h2 y hy).2, h3⟩⟩
  cases hy with
  | head => exact hx
  | tail _ hy => exact (h2 y hy).1

/-- An independent set inside the non-neighbours of `x`, together with `x`. -/
theorem IndepIn.cons {G : Graph V} {S : V → Prop} {k : Nat} {x : V} (hx : S x)
    (h : G.IndepIn (fun y => S y ∧ x ≠ y ∧ G.adj x y = false) k) : G.IndepIn S (k + 1) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨x :: l, by simp [h1], fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => (h2 y hy).2, h3⟩⟩
  cases hy with
  | head => exact hx
  | tail _ hy => exact (h2 y hy).1

/-- Cliques of a pullback along a map are cliques of the graph. -/
theorem cliqueIn_of_pullback {W : Type v} {G : Graph V} {f : W → V} {S : V → Prop} {k : Nat}
    (hf : ∀ x, S (f x)) (h : (G.pullback f).HasClique k) : G.CliqueIn S k := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map f, by simp [h1], fun y hy => ?_, List.pairwise_map.2 h2⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
  exact hf x

/-- Independent sets of a pullback along an injective map are independent in the graph. -/
theorem indepIn_of_pullback {W : Type v} {G : Graph V} {f : W → V} {S : V → Prop} {k : Nat}
    (hi : ∀ x y, f x = f y → x = y) (hf : ∀ x, S (f x)) (h : (G.pullback f).HasIndep k) :
    G.IndepIn S k := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map f, by simp [h1], fun y hy => ?_, List.pairwise_map.2 (h2.imp fun h =>
    ⟨fun e => h.1 (hi _ _ e), h.2⟩)⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
  exact hf x

end Graph

end ExtremalRamsey
