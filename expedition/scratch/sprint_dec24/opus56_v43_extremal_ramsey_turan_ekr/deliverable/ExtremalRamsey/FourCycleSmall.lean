import ExtremalRamsey.RowSearch6
import ExtremalRamsey.RowSearch8

/-!
# Extremal graphs without a four-cycle on few vertices

Exact extremal numbers for four to eight vertices, the Fano plane, the Heawood graph and the Petersen
graph.
-/

namespace ExtremalRamsey

namespace Graph

/-! ## Exact extremal numbers -/

/-- The statement that `b` is the largest number of edges of a graph on `n` vertices without `C_4`. -/
def IsExC4 (n b : Nat) : Prop := IsGreatest (fun e => ∃ G : Graph (Fin n), ¬ G.HasC4 ∧ G.edges = e) b

/-- The graph with the listed edges. -/
def ofEdges (n : Nat) (es : List (Nat × Nat)) : Graph (Fin n) := ofFn n fun i j => es.contains (i, j)

theorem describes_ofFn (n : Nat) (a : Nat → Nat → Bool) :
    Describes (fun i j => i != j && (a i j || a j i)) (ofFn n a) := fun _ _ => rfl

/-- An evaluated test for the number of edges and the absence of `C_4`. -/
theorem free_with_edges {n e : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G)
    (hc : (c4Free n a && degSum n a == 2 * e) = true) : ¬ G.HasC4 ∧ G.edges = e := by
  rw [Bool.and_eq_true, beq_iff_eq, ← edges_eq h] at hc
  exact ⟨(hasC4_iff h).1 hc.1, by omega⟩

theorem ex_upper4 (G : Graph (Fin 4)) (h : ¬ G.HasC4) : G.edges ≤ 4 :=
  Nat.le_of_lt_succ (G.edges_lt_of_kst h (b := 5) (by omega) (by omega))

theorem ex_upper5 (G : Graph (Fin 5)) (h : ¬ G.HasC4) : G.edges ≤ 6 :=
  Nat.le_of_lt_succ (G.edges_lt_of_kst h (b := 7) (by omega) (by omega))

theorem deg_lt {n : Nat} (G : Graph (Fin n)) (v : Fin n) : G.deg v < n := by
  have := card_lt (s := fun w => G.adj v w = true) (t := fun _ => True) (fun _ _ => trivial) (a := v) trivial
    (by simp [G.irrefl])
  rwa [card_univ, size_fin] at this

theorem ex_upper6 (G : Graph (Fin 6)) (h : ¬ G.HasC4) : G.edges ≤ 7 := by
  apply Classical.byContradiction
  intro hc
  have := noC4Table_sound (k := 0) G (by omega) search6 h fun v => by
    have h1 := G.edges_le_delete v
    have h2 := ex_upper5 _ (delete_free h v)
    have h3 := G.deg_lt v
    omega
  omega

theorem ex_upper7 (G : Graph (Fin 7)) (h : ¬ G.HasC4) : G.edges ≤ 9 := by
  have h0 := G.edges_lt_of_kst h (b := 11) (by omega) (by omega)
  apply Classical.byContradiction
  intro hc
  have h1 : ∀ v, 3 ≤ G.deg v := fun v => by
    have h1 := G.edges_le_delete v
    have h2 := ex_upper6 _ (delete_free h v)
    omega
  have h2 := sum_mono h1
  rw [sum_const, size_fin, G.handshake] at h2
  omega

theorem ex_upper8 (G : Graph (Fin 8)) (h : ¬ G.HasC4) : G.edges ≤ 11 := by
  have h0 := G.edges_lt_of_kst h (b := 13) (by omega) (by omega)
  apply Classical.byContradiction
  intro hc
  have h1 : ∀ v, 3 ≤ G.deg v := fun v => by
    have h1 := G.edges_le_delete v
    have h2 := ex_upper7 _ (delete_free h v)
    omega
  have h2 : ∀ v, G.deg v ≤ 3 := fun v => by
    have h3 := le_sum v fun v => G.deg v - 3
    have h4 : (sum fun v => (G.deg v - 3) + 3) = sum G.deg := sum_congr fun v => by have := h1 v; omega
    rw [sum_add, sum_const, size_fin, G.handshake] at h4
    omega
  have h3 : ∀ v, G.deg v = 3 := fun v => Nat.le_antisymm (h2 v) (h1 v)
  obtain ⟨f, hi, hs, hf⟩ := G.exists_relabelling 0
  have hd : ∀ v, (G.pullback f).deg v = 3 := fun v => (G.deg_pullback hi hs v).trans (h3 _)
  have hrow : rowMask (G.pullback f) 0 = 14 := by
    have e : ∀ j, j < 8 → adjFn (G.pullback f) 0 j = (decide (0 < j) && decide (j ≤ 3)) := fun j hj => by
      have h4 := (hf ⟨j, hj⟩ hj).1
      rw [h3] at h4
      rw [← h4]
      have : adjFn (G.pullback f) 0 j = G.adj (f 0) (f ⟨j, hj⟩) := by simp [adjFn, hj]; rfl
      rw [this, (hf 0 (by omega)).2 rfl]
    rw [rowMask, maskOf_congr e]
    decide
  have h4 := noC4Table_sound (k := 1) (G.pullback f) (by omega) (by
    show noC4Table 8 3 3 24 [rowMask (G.pullback f) 0] = true
    rw [hrow]; exact search8) (pullback_free hi h) fun v => by rw [hd]; omega
  have h5 := (G.pullback f).even_of_regular hd
  omega

/-- The largest number of edges without `C_4` on 4, 5, 6, 7 and 8 vertices is 4, 6, 7, 9 and 11. The
counting bound alone gives 4, 6, 8, 10 and 12. -/
theorem ex_c4_small : IsExC4 4 4 ∧ IsExC4 5 6 ∧ IsExC4 6 7 ∧ IsExC4 7 9 ∧ IsExC4 8 11 := by
  refine ⟨⟨⟨ofEdges 4 [(0, 1), (0, 2), (1, 2), (0, 3)], free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩,
      fun _ ⟨G, h, e⟩ => e ▸ ex_upper4 G h⟩,
    ⟨⟨ofEdges 5 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)],
      free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩, fun _ ⟨G, h, e⟩ => e ▸ ex_upper5 G h⟩,
    ⟨⟨ofEdges 6 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (0, 5)],
      free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩, fun _ ⟨G, h, e⟩ => e ▸ ex_upper6 G h⟩,
    ⟨⟨ofFn 7 fun i j => [0, 1, 3].contains ((i + j) % 7),
      free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩, fun _ ⟨G, h, e⟩ => e ▸ ex_upper7 G h⟩,
    ⟨⟨ofEdges 8 [(0, 2), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (3, 5), (3, 7), (4, 6), (5, 7)],
      free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩, fun _ ⟨G, h, e⟩ => e ▸ ex_upper8 G h⟩⟩

/-! ## Named graphs -/

/-- The cycle on `n` vertices. -/
def cycle (n : Nat) : Graph (Fin n) := ofFn n fun i j => (i + 1) % n == j

/-- The five-cycle has no `C_4` and five edges, one below the extremal number 6. -/
theorem c5_free : ¬ (cycle 5).HasC4 ∧ (cycle 5).edges = 5 :=
  free_with_edges (describes_ofFn _ _) (by decide +kernel)

/-- The Petersen graph: an outer five-cycle, spokes, and an inner pentagram. -/
def petersen : Graph (Fin 10) := ofFn 10 fun i j =>
  (decide (i < 5) && decide (j < 5) && (i + 1) % 5 == j) || (decide (i < 5) && j == i + 5) ||
    (decide (5 ≤ i) && decide (5 ≤ j) && (i + 2) % 5 == j % 5)

/-- The Petersen graph has no `C_4` and 15 edges. -/
theorem petersen_free : ¬ petersen.HasC4 ∧ petersen.edges = 15 :=
  free_with_edges (describes_ofFn _ _) (by decide +kernel)

/-- The Petersen graph is not extremal: ten vertices allow 16 edges without `C_4`. -/
theorem ten_vertices_sixteen_edges : ∃ G : Graph (Fin 10), ¬ G.HasC4 ∧ G.edges = 16 :=
  ⟨ofEdges 10 [(0, 1), (0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 5),
      (4, 6), (5, 6), (6, 7), (8, 9)],
    free_with_edges (describes_ofFn _ _) (by decide +kernel)⟩

/-- The integer bound is an equality for the triangle: `4 · 9 - 2 · 3 · 3 = 9 · 2`. -/
theorem kst_int_triangle : ¬ (cycle 3).HasC4 ∧ (cycle 3).edges = 3 ∧
    4 * (3 : Int) ^ 2 - 2 * 3 * 3 = 3 ^ 2 * (3 - 1) :=
  ⟨(free_with_edges (e := 3) (describes_ofFn _ _) (by decide +kernel)).1,
    (free_with_edges (describes_ofFn _ _) (by decide +kernel)).2, by decide⟩

end Graph

/-! ## The Fano plane -/

/-- Point `j` lies on line `i` of the Fano plane when `j - i` is `0`, `1` or `3` modulo 7. -/
def fano (i j : Fin 7) : Bool := [0, 1, 3].contains ((j.1 + 7 - i.1) % 7)

theorem fano_free : ¬ HasK22 fano := by
  unfold HasK22
  decide +kernel

theorem fano_line (i : Fin 7) : rowDeg fano i = 3 := by
  have key : ∀ i : Fin 7, countB 7 (fun j => [0, 1, 3].contains ((j + 7 - i.1) % 7)) = 3 := by
    decide +kernel
  exact (card_fin 7 fun j => [0, 1, 3].contains ((j + 7 - i.1) % 7)).trans (key i)

/-- Any two points of the Fano plane lie on a common line. -/
theorem fano_pair : ∀ b b' : Fin 7, b ≠ b' → ∃ a, fano a b = true ∧ fano a b' = true := by
  decide +kernel

theorem fano_edges : relEdges fano = 21 := by
  rw [← sum_rowDeg, sum_congr fano_line, sum_const, size_fin]

/-- **The Fano plane attains the bipartite counting bound**: `7 C(3, 2) = 21 = C(7, 2)`. -/
theorem fano_sharp : (sum fun a => choose (rowDeg fano a) 2) = choose 7 2 ∧
    7 * choose 3 2 = 21 ∧ choose 7 2 = 21 :=
  ⟨by rw [kst_bipartite_count_eq fano fano_free fano_pair, size_fin], by decide, by decide⟩

/-- The bound on the number of edges is also an equality: `21 · (21 - 7) = 7 · 7 · 6`. -/
theorem fano_sharp_edges : (relEdges fano : Int) * (relEdges fano - 7) = 7 * 7 * (7 - 1) := by
  rw [fano_edges]; decide

/-- **`21` is the largest number of edges of a `K_{2,2}`-free relation between `7` and `7` points.** -/
theorem fano_extremal : IsGreatest (fun e => ∃ R : Fin 7 → Fin 7 → Bool, ¬ HasK22 R ∧ relEdges R = e) 21 := by
  refine ⟨⟨fano, fano_free, fano_edges⟩, ?_⟩
  rintro _ ⟨R, h, rfl⟩
  have h1 := kst_bipartite R h
  rw [size_fin] at h1
  apply Classical.byContradiction
  intro hc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.not_le.1 hc)
  rw [hd] at h1
  have : (21 + d + 1) * (21 + d + 1) = 484 + 44 * d + d * d := by grind
  omega

/-- The Heawood graph: the seven lines `0, …, 6` and the seven points `7, …, 13` of the Fano plane. -/
def heawood : Graph (Fin 14) := ofFn 14 fun i j =>
  decide (i < 7) && decide (7 ≤ j) && [0, 1, 3].contains ((j - i) % 7)

/-- The Heawood graph has 21 edges, all degrees equal to 3, no triangle and no `C_4`. -/
theorem heawood_free : ¬ heawood.HasC4 ∧ heawood.edges = 21 ∧ ¬ heawood.HasClique 3 ∧
    ∀ v, heawood.deg v = 3 := by
  have h := Graph.free_with_edges (e := 21) (Graph.describes_ofFn 14 _) (G := heawood) (by decide +kernel)
  refine ⟨h.1, h.2, not_hasClique (Graph.describes_ofFn 14 _) (by decide +kernel), fun v => ?_⟩
  have key : ∀ v : Fin 14, countB 14 (fun j => v.1 != j &&
      ((decide (v.1 < 7) && decide (7 ≤ j) && [0, 1, 3].contains ((j - v.1) % 7)) ||
        (decide (j < 7) && decide (7 ≤ v.1) && [0, 1, 3].contains ((v.1 - j) % 7)))) = 3 := by
    decide +kernel
  exact (deg_eq (G := heawood) (Graph.describes_ofFn 14 _) v).trans (key v)

end ExtremalRamsey
