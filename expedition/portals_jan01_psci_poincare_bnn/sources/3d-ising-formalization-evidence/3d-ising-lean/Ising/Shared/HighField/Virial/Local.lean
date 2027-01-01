import Ising.Shared.HighField.Virial.Definitions

/-!
# The scalar block equation: finiteness and locality of the rooted graph sums (stage K1)

A nonzero weight `Π_{ij ∈ E(H)} f_G(x_i, x_j)` forces `x_i = x_j` or `x_i ~ x_j` along every
edge of `H`; for a connected `H` all positions therefore lie within graph distance `n - 1` of
each other.  Consequences: the defining `tsum`s of `S_{m+1,G}` and `c_{m+1,G}` are finite sums
(for the cubic lattice over the box `[-m, m]³`), they do not depend on the root (translation
invariance of `ℤ³`, left-multiplication invariance of the free group), and `c_{1,G} = 1`.

Stage 1 of the catalog skeleton is `blockRed_blockSum_cubic_eq_finset`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-! ## Symmetries of the Mayer bond -/

/-- The Mayer bond is symmetric: `f_G(x, y) = f_G(y, x)`. -/
theorem blockEq_local_mayerF_comm {V : Type*} (G : SimpleGraph V) (β : ℝ) (x y : V) :
    blockRed_mayerF G β x y = blockRed_mayerF G β y x := by
  unfold blockRed_mayerF
  by_cases h : x = y
  · subst h
    rfl
  · have h' : ¬y = x := fun e ↦ h e.symm
    by_cases ha : G.Adj x y
    · have ha' : G.Adj y x := ha.symm
      simp only [h, h', ha, ha', ↓reduceIte]
    · have ha' : ¬G.Adj y x := fun e ↦ ha e.symm
      simp only [h, h', ha, ha', ↓reduceIte]

/-- A nonzero Mayer bond joins equal or adjacent points. -/
theorem blockEq_local_mayerF_supp {V : Type*} (G : SimpleGraph V) (β : ℝ) {x y : V}
    (h : blockRed_mayerF G β x y ≠ 0) : x = y ∨ G.Adj x y := by
  by_contra hc
  rw [not_or] at hc
  apply h
  unfold blockRed_mayerF
  simp only [hc.1, hc.2, ↓reduceIte]

/-- Adjacency in the cubic lattice, spelled out: the two sites are distinct and differ by a
unit vector in one of the two directions. -/
theorem blockEq_local_cubic_adj (x y : Site) :
    blockRed_cubicGraph.Adj x y ↔
      x ≠ y ∧ ((∃ d : Fin 3, y = x + unitVec d) ∨ ∃ d : Fin 3, x = y + unitVec d) := by
  unfold blockRed_cubicGraph
  rw [SimpleGraph.fromRel_adj]

/-- Adjacency in the tree `T₆`, spelled out: the two group elements are distinct and differ by
right multiplication with a generator in one of the two directions. -/
theorem blockEq_local_tree_adj (x y : FreeGroup (Fin 3)) :
    blockRed_treeGraph.Adj x y ↔
      x ≠ y ∧ ((∃ i : Fin 3, y = x * FreeGroup.of i) ∨ ∃ i : Fin 3, x = y * FreeGroup.of i) := by
  unfold blockRed_treeGraph
  rw [SimpleGraph.fromRel_adj]

/-- Translations are automorphisms of the cubic lattice. -/
theorem blockEq_local_cubic_adj_add (x y t : Site) :
    blockRed_cubicGraph.Adj (x + t) (y + t) ↔ blockRed_cubicGraph.Adj x y := by
  simp only [blockEq_local_cubic_adj, ne_eq, add_left_inj, add_right_comm _ t]

/-- Left multiplications are automorphisms of the tree `T₆`. -/
theorem blockEq_local_tree_adj_mul (x y t : FreeGroup (Fin 3)) :
    blockRed_treeGraph.Adj (t * x) (t * y) ↔ blockRed_treeGraph.Adj x y := by
  simp only [blockEq_local_tree_adj, ne_eq, mul_right_inj, mul_assoc]

/-- The Mayer bond of the cubic lattice is translation invariant. -/
theorem blockEq_local_mayerF_cubic_add (β : ℝ) (x y t : Site) :
    blockRed_mayerF blockRed_cubicGraph β (x + t) (y + t) =
      blockRed_mayerF blockRed_cubicGraph β x y := by
  unfold blockRed_mayerF
  simp only [add_left_inj, blockEq_local_cubic_adj_add]
  congr

/-- The Mayer bond of the tree `T₆` is invariant under left multiplication. -/
theorem blockEq_local_mayerF_tree_mul (β : ℝ) (x y t : FreeGroup (Fin 3)) :
    blockRed_mayerF blockRed_treeGraph β (t * x) (t * y) =
      blockRed_mayerF blockRed_treeGraph β x y := by
  unfold blockRed_mayerF
  simp only [mul_right_inj, blockEq_local_tree_adj_mul]
  congr

/-- Translating all positions by `t` does not change a cubic-lattice weight. -/
theorem blockEq_weight_cubic_add (β : ℝ) {n : ℕ} (H : SimpleGraph (Fin n)) (x : Fin n → Site)
    (t : Site) :
    blockRed_weight blockRed_cubicGraph β H (fun i ↦ x i + t) =
      blockRed_weight blockRed_cubicGraph β H x := by
  unfold blockRed_weight
  simp only [blockEq_local_mayerF_cubic_add]

/-- Left multiplication of all positions by `t` does not change a tree weight. -/
theorem blockEq_weight_tree_mul (β : ℝ) {n : ℕ} (H : SimpleGraph (Fin n))
    (x : Fin n → FreeGroup (Fin 3)) (t : FreeGroup (Fin 3)) :
    blockRed_weight blockRed_treeGraph β H (fun i ↦ t * x i) =
      blockRed_weight blockRed_treeGraph β H x := by
  unfold blockRed_weight
  simp only [blockEq_local_mayerF_tree_mul]

/-! ## Locality -/

/-- Along every edge of `H`, a nonzero weight has a nonzero Mayer bond. -/
theorem blockEq_local_mayerF_ne_zero {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {H : SimpleGraph (Fin n)} {x : Fin n → V} (hw : blockRed_weight G β H x ≠ 0)
    {i j : Fin n} (hij : H.Adj i j) : blockRed_mayerF G β (x i) (x j) ≠ 0 := by
  have key : ∀ a b : Fin n, a < b → H.Adj a b → blockRed_mayerF G β (x a) (x b) ≠ 0 := by
    intro a b hab hadj
    unfold blockRed_weight at hw
    have h1 := (Finset.prod_ne_zero_iff.1 hw) a (Finset.mem_univ a)
    have h2 := (Finset.prod_ne_zero_iff.1 h1) b (Finset.mem_univ b)
    simpa only [hab, hadj, and_self, ↓reduceIte] using h2
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact key i j h hij
  · rw [blockEq_local_mayerF_comm]
    exact key j i h hij.symm

/-- Along every edge of `H`, a nonzero weight has equal or adjacent positions. -/
theorem blockEq_local_step {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {H : SimpleGraph (Fin n)} {x : Fin n → V} (hw : blockRed_weight G β H x ≠ 0)
    {i j : Fin n} (hij : H.Adj i j) : x i = x j ∨ G.Adj (x i) (x j) :=
  blockEq_local_mayerF_supp G β (blockEq_local_mayerF_ne_zero G β hw hij)

/-- A walk in `H` from `i` to `j` pushes forward, under positions of nonzero weight, to a
connection of `x i` and `x j` in the host graph of distance at most the length of the walk. -/
theorem blockEq_local_walk {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {H : SimpleGraph (Fin n)} {x : Fin n → V} (hw : blockRed_weight G β H x ≠ 0)
    {i j : Fin n} (p : H.Walk i j) :
    G.Reachable (x i) (x j) ∧ G.dist (x i) (x j) ≤ p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨hr, hd⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    rcases blockEq_local_step G β hw h with he | ha
    · rw [he]
      exact ⟨hr, hd.trans (Nat.le_succ _)⟩
    · refine ⟨ha.reachable.trans hr, ?_⟩
      have h1 := ha.reachable.dist_triangle_left (x w)
      have h2 : G.dist (x u) (x v) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ha
      omega

/-- **Locality.** If the weight of a connected labelled graph `H` with positions `x` in a host
graph `G` is nonzero, then any two positions are joined in `G` and their graph distance is at
most the distance of the labels in `H` (in particular less than the number of labels). -/
theorem blockEq_weight_dist {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {H : SimpleGraph (Fin n)} (hH : H.Connected) {x : Fin n → V}
    (hw : blockRed_weight G β H x ≠ 0) (i j : Fin n) :
    G.Reachable (x i) (x j) ∧ G.dist (x i) (x j) ≤ H.dist i j ∧ H.dist i j < n := by
  obtain ⟨p, hp, hlen⟩ := hH.exists_path_of_dist i j
  obtain ⟨hr, hd⟩ := blockEq_local_walk G β hw p
  have hlt := hp.length_lt
  rw [Fintype.card_fin] at hlt
  exact ⟨hr, hlen ▸ hd, hlen ▸ hlt⟩

/-- Adjacent sites of the cubic lattice are at `ℓ¹` distance `1`. -/
theorem blockEq_local_cubic_l1_adj {x y : Site} (h : blockRed_cubicGraph.Adj x y) :
    ∑ d : Fin 3, |x d - y d| = 1 := by
  obtain ⟨-, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩ := (blockEq_local_cubic_adj x y).1 h
  · fin_cases d <;> simp [unitVec, Fin.sum_univ_three]
  · fin_cases d <;> simp [unitVec, Fin.sum_univ_three]

/-- The `ℓ¹` distance of two sites is at most the length of any lattice walk joining them. -/
theorem blockEq_local_cubic_l1_walk {x y : Site} (p : blockRed_cubicGraph.Walk x y) :
    ∑ d : Fin 3, |x d - y d| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 : ∑ d : Fin 3, |u d - w d| ≤ ∑ d : Fin 3, (|u d - v d| + |v d - w d|) :=
      Finset.sum_le_sum fun d _ ↦ abs_sub_le (u d) (v d) (w d)
    rw [Finset.sum_add_distrib, blockEq_local_cubic_l1_adj h] at h1
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- **Locality on the cubic lattice.** A nonzero weight of a connected graph on `n` labels keeps
all positions within `ℓ¹` distance less than `n` of each other. -/
theorem blockEq_weight_cubic_extent (β : ℝ) {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) {x : Fin n → Site}
    (hw : blockRed_weight blockRed_cubicGraph β H x ≠ 0) (i j : Fin n) :
    ∑ d : Fin 3, |x i d - x j d| < (n : ℤ) := by
  obtain ⟨hr, hd, hlt⟩ := blockEq_weight_dist blockRed_cubicGraph β hH hw i j
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h1 := blockEq_local_cubic_l1_walk p
  have h2 : (p.length : ℤ) < n := by exact_mod_cast (hp ▸ hd).trans_lt hlt
  linarith

/-! ## Finite support -/

/-- In a locally finite graph, the vertices joined to `o` by a walk of length at most `k` form
a finite set. -/
theorem blockEq_local_ball_finite {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (k : ℕ) :
    {v : V | ∃ p : G.Walk v o, p.length ≤ k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton o).subset ?_
    rintro v ⟨p, hp⟩
    exact SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
  | succ k ih =>
    refine (ih.union (ih.biUnion fun w _ ↦ hG w)).subset ?_
    rintro v ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    | @cons _ w _ h q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      exact Or.inr (Set.mem_biUnion (x := w) ⟨q, by omega⟩ h.symm)

/-- **Finite support.** In a locally finite host graph, only finitely many position vectors
carry a connected labelled graph of nonzero weight. -/
theorem blockEq_finite_support {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (β : ℝ) (m : ℕ) :
    {y : Fin m → V | ∃ H : SimpleGraph (Fin (m + 1)), H.Connected ∧
      blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V) ≠ 0}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin m ↦ blockEq_local_ball_finite G hG o m).subset ?_
  rintro y ⟨H, hH, hw⟩ i
  obtain ⟨hr, hd, hlt⟩ := blockEq_weight_dist G β hH hw i.succ 0
  simp only [Fin.cons_succ, Fin.cons_zero] at hr hd
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, by omega⟩

/-- The cubic lattice is locally finite. -/
theorem blockEq_cubic_locallyFinite (v : Site) : (blockRed_cubicGraph.neighborSet v).Finite := by
  refine ((Set.finite_range fun d : Fin 3 ↦ v + unitVec d).union
    (Set.finite_range fun d : Fin 3 ↦ v - unitVec d)).subset ?_
  intro y hy
  obtain ⟨-, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩ := (blockEq_local_cubic_adj v y).1 hy
  · exact Or.inl ⟨d, rfl⟩
  · exact Or.inr ⟨d, by simp⟩

/-- The tree `T₆` is locally finite. -/
theorem blockEq_tree_locallyFinite (v : FreeGroup (Fin 3)) :
    (blockRed_treeGraph.neighborSet v).Finite := by
  refine ((Set.finite_range fun i : Fin 3 ↦ v * FreeGroup.of i).union
    (Set.finite_range fun i : Fin 3 ↦ v * (FreeGroup.of i)⁻¹)).subset ?_
  intro y hy
  obtain ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := (blockEq_local_tree_adj v y).1 hy
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, by simp⟩

/-- The chain is locally finite. -/
theorem blockEq_chain_locallyFinite (v : ℤ) : (blockRed_chainGraph.neighborSet v).Finite := by
  refine (Set.toFinite ({v + 1, v - 1} : Set ℤ)).subset ?_
  intro y hy
  have h : blockRed_chainGraph.Adj v y := hy
  unfold blockRed_chainGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Set.mem_singleton_iff]; omega)

/-! ## The cubic lattice: finite sums over a box -/

/-- Outside the box `[-m, m]³` every connected labelled graph rooted at the origin has weight
zero. -/
theorem blockEq_local_cubic_weight_eq_zero (β : ℝ) (m : ℕ) {y : Fin m → Site}
    (hy : y ∉ Fintype.piFinset (fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin 3 ↦
      Finset.Icc (-(m : ℤ)) m))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.Connected) :
    blockRed_weight blockRed_cubicGraph β H (Fin.cons 0 y : Fin (m + 1) → Site) = 0 := by
  by_contra hw
  apply hy
  rw [Fintype.mem_piFinset]
  intro i
  rw [Fintype.mem_piFinset]
  intro d
  have h := blockEq_weight_cubic_extent β hH hw i.succ 0
  simp only [Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_zero] at h
  have h2 : |y i d| ≤ ∑ d : Fin 3, |y i d| :=
    Finset.single_le_sum (f := fun d ↦ |y i d|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)
  have h3 : |y i d| ≤ (m : ℤ) := by
    push_cast at h
    omega
  rw [Finset.mem_Icc]
  exact abs_le.1 h3

/-- **Stage 1 (finiteness).** Every term of the defining `tsum` of `S_{m+1,G}` vanishes unless
all positions lie within graph distance `m` of the root; for `ℤ³` the sum is therefore a finite
sum over the box `[-m, m]³`. -/
theorem blockRed_blockSum_cubic_eq_finset (β : ℝ) (m : ℕ) :
    blockRed_blockSum blockRed_cubicGraph 0 β m =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin 3 ↦
          Finset.Icc (-(m : ℤ)) m),
        ∑ H ∈ blockRed_blocks (m + 1),
          blockRed_weight blockRed_cubicGraph β H (Fin.cons 0 y : Fin (m + 1) → Site) := by
  unfold blockRed_blockSum
  refine tsum_eq_sum fun y hy ↦ Finset.sum_eq_zero fun H hH ↦ ?_
  exact blockEq_local_cubic_weight_eq_zero β m hy (Finset.mem_filter.1 hH).2.1

/-- The rooted connected sum of the cubic lattice is a finite sum over the box `[-m, m]³`. -/
theorem blockEq_connSum_cubic_eq_finset (β : ℝ) (m : ℕ) :
    blockRed_connSum blockRed_cubicGraph 0 β m =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin 3 ↦
          Finset.Icc (-(m : ℤ)) m),
        ∑ H ∈ blockRed_connGraphs (m + 1),
          blockRed_weight blockRed_cubicGraph β H (Fin.cons 0 y : Fin (m + 1) → Site) := by
  unfold blockRed_connSum
  refine tsum_eq_sum fun y hy ↦ Finset.sum_eq_zero fun H hH ↦ ?_
  exact blockEq_local_cubic_weight_eq_zero β m hy (Finset.mem_filter.1 hH).2

/-! ## Root independence -/

/-- Translating a rooted position vector of the cubic lattice translates the root. -/
theorem blockEq_local_cons_add {m : ℕ} (x : Site) (y : Fin m → Site) :
    (Fin.cons x (y + fun _ ↦ x) : Fin (m + 1) → Site) =
      fun i ↦ (Fin.cons 0 y : Fin (m + 1) → Site) i + x := by
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp
  · simp

/-- Left multiplication of a rooted position vector of the tree moves the root. -/
theorem blockEq_local_cons_mul {m : ℕ} (x : FreeGroup (Fin 3))
    (y : Fin m → FreeGroup (Fin 3)) :
    (Fin.cons x ((fun _ ↦ x) * y) : Fin (m + 1) → FreeGroup (Fin 3)) =
      fun i ↦ x * (Fin.cons 1 y : Fin (m + 1) → FreeGroup (Fin 3)) i := by
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp
  · simp

/-- The rooted block sums of the cubic lattice do not depend on the root. -/
theorem blockEq_blockSum_cubic_root (x : Site) (β : ℝ) (m : ℕ) :
    blockRed_blockSum blockRed_cubicGraph x β m = blockRed_blockSum blockRed_cubicGraph 0 β m := by
  unfold blockRed_blockSum
  rw [← (Equiv.addRight (fun _ : Fin m ↦ x)).tsum_eq]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Equiv.coe_addRight, blockEq_local_cons_add, blockEq_weight_cubic_add]

/-- The rooted connected sums of the cubic lattice do not depend on the root. -/
theorem blockEq_connSum_cubic_root (x : Site) (β : ℝ) (m : ℕ) :
    blockRed_connSum blockRed_cubicGraph x β m = blockRed_connSum blockRed_cubicGraph 0 β m := by
  unfold blockRed_connSum
  rw [← (Equiv.addRight (fun _ : Fin m ↦ x)).tsum_eq]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Equiv.coe_addRight, blockEq_local_cons_add, blockEq_weight_cubic_add]

/-- The rooted block sums of the tree `T₆` do not depend on the root. -/
theorem blockEq_blockSum_tree_root (x : FreeGroup (Fin 3)) (β : ℝ) (m : ℕ) :
    blockRed_blockSum blockRed_treeGraph x β m = blockRed_blockSum blockRed_treeGraph 1 β m := by
  unfold blockRed_blockSum
  rw [← (Equiv.mulLeft (fun _ : Fin m ↦ x)).tsum_eq]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Equiv.coe_mulLeft, blockEq_local_cons_mul, blockEq_weight_tree_mul]

/-- The rooted connected sums of the tree `T₆` do not depend on the root. -/
theorem blockEq_connSum_tree_root (x : FreeGroup (Fin 3)) (β : ℝ) (m : ℕ) :
    blockRed_connSum blockRed_treeGraph x β m = blockRed_connSum blockRed_treeGraph 1 β m := by
  unfold blockRed_connSum
  rw [← (Equiv.mulLeft (fun _ : Fin m ↦ x)).tsum_eq]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Equiv.coe_mulLeft, blockEq_local_cons_mul, blockEq_weight_tree_mul]

/-! ## Order zero of the connected sums -/

/-- Every labelled graph on one label has weight `1` (there is no pair `i < j`). -/
theorem blockEq_local_weight_one {V : Type*} (G : SimpleGraph V) (β : ℝ)
    (H : SimpleGraph (Fin 1)) (x : Fin 1 → V) : blockRed_weight G β H x = 1 := by
  unfold blockRed_weight
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  have hij : ¬i < j := by
    rw [Subsingleton.elim i j]
    exact lt_irrefl j
  simp only [hij, false_and, ↓reduceIte]

/-- `C_1` consists of the edgeless graph only. -/
theorem blockEq_local_connGraphs_one : blockRed_connGraphs 1 = {⊥} := by
  ext H
  simp only [blockRed_connGraphs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ SimpleGraph.Connected.of_subsingleton⟩

/-- `c_{1,G} = 1`: the only connected graph on one label is the edgeless one, of weight `1`. -/
theorem blockEq_connSum_zero {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) :
    blockRed_connSum G o β 0 = 1 := by
  unfold blockRed_connSum
  rw [tsum_eq_single (default : Fin 0 → V) fun y hy ↦ absurd (Subsingleton.elim y _) hy]
  change ∑ H ∈ blockRed_connGraphs 1, blockRed_weight G β H (Fin.cons o default) = 1
  simp only [blockEq_local_weight_one, blockEq_local_connGraphs_one, Finset.sum_const,
    Finset.card_singleton, one_smul]

end

end Ising3D
