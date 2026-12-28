import ExtremalRamsey.Search
import ExtremalRamsey.Turan

/-!
# Graphs without a four-cycle

Counting paths of length two. The bipartite statement about a relation between two finite types comes
first; the statement about graphs is the case of a symmetric relation. The last part finds the exact
extremal numbers for four to eight vertices.
-/

namespace ExtremalRamsey

universe u v

/-! ## The bipartite bound -/

section Bipartite
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- The relation contains `K_{2,2}`: two members of `α` share two members of `β`. -/
def HasK22 (R : α → β → Bool) : Prop :=
  ∃ a a' b b', a ≠ a' ∧ b ≠ b' ∧ R a b = true ∧ R a b' = true ∧ R a' b = true ∧ R a' b' = true

/-- The number of partners of `a`. -/
noncomputable def rowDeg (R : α → β → Bool) (a : α) : Nat := card fun b => R a b = true

/-- The number of related pairs. -/
noncomputable def relEdges (R : α → β → Bool) : Nat := card fun p : α × β => R p.1 p.2 = true

theorem sum_rowDeg (R : α → β → Bool) : sum (rowDeg R) = relEdges R :=
  (card_pairs fun a b => R a b = true).symm

/-- The squares of the row degrees count, for every ordered pair in `β`, the common partners. -/
theorem sum_rowDeg_sq (R : α → β → Bool) : (sum fun a => rowDeg R a * rowDeg R a) =
    sum fun b => sum fun b' => card fun a => R a b = true ∧ R a b' = true := by
  have h : ∀ a, rowDeg R a * rowDeg R a = sum fun b => card fun b' => R a b = true ∧ R a b' = true := by
    intro a
    exact (card_prod _ _).symm.trans (card_pairs fun b b' => R a b = true ∧ R a b' = true)
  rw [sum_congr h, sum_comm]
  exact sum_congr fun b => double_count fun a b' => R a b = true ∧ R a b' = true

/-- Without `K_{2,2}` the sum of `d²` is at most `e + n (n - 1)`. -/
theorem sum_rowDeg_sq_le (R : α → β → Bool) (h : ¬ HasK22 R) :
    (sum fun a => rowDeg R a * rowDeg R a) + size β ≤ relEdges R + size β * size β := by
  classical
  have hb : ∀ b, (sum fun b' => card fun a => R a b = true ∧ R a b' = true) + 1 ≤
      card (fun a => R a b = true) + size β := by
    intro b
    have h1 : ∀ b', card (fun a => R a b = true ∧ R a b' = true) + (if b' = b then 1 else 0) ≤
        (if b' = b then card fun a => R a b = true else 0) + 1 := by
      intro b'
      by_cases e : b' = b
      · subst e; simp
      · simp only [e, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        exact card_le_one fun a a' ha ha' => Classical.byContradiction fun hne =>
          h ⟨a, a', b, b', hne, fun e' => e e'.symm, ha.1, ha.2, ha'.1, ha'.2⟩
    have h2 := sum_mono h1
    rw [sum_add, sum_add, sum_ite_const, sum_ite_const, card_eq_one, sum_const] at h2
    omega
  have h3 := sum_mono hb
  rw [sum_add, sum_add, sum_const, sum_const, ← sum_rowDeg_sq,
    ← double_count fun a b => R a b = true] at h3
  have h4 : (sum fun a => card fun b => R a b = true) = relEdges R := sum_rowDeg R
  omega

/-- If any two members of `β` have a common partner, the sum of `d²` is at least `e + n (n - 1)`. -/
theorem sum_rowDeg_sq_ge (R : α → β → Bool)
    (h : ∀ b b', b ≠ b' → ∃ a, R a b = true ∧ R a b' = true) :
    relEdges R + size β * size β ≤ (sum fun a => rowDeg R a * rowDeg R a) + size β := by
  classical
  have hb : ∀ b, card (fun a => R a b = true) + size β ≤
      (sum fun b' => card fun a => R a b = true ∧ R a b' = true) + 1 := by
    intro b
    have h1 : ∀ b', (if b' = b then card fun a => R a b = true else 0) + 1 ≤
        card (fun a => R a b = true ∧ R a b' = true) + (if b' = b then 1 else 0) := by
      intro b'
      by_cases e : b' = b
      · subst e; simp
      · simp only [e, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        exact card_pos.2 (h b b' fun e' => e e'.symm)
    have h2 := sum_mono h1
    rw [sum_add, sum_add, sum_ite_const, sum_ite_const, card_eq_one, sum_const] at h2
    omega
  have h3 := sum_mono hb
  rw [sum_add, sum_add, sum_const, sum_const, ← sum_rowDeg_sq,
    ← double_count fun a b => R a b = true] at h3
  have h4 : (sum fun a => card fun b => R a b = true) = relEdges R := sum_rowDeg R
  omega

theorem two_mul_sum_choose (R : α → β → Bool) :
    2 * (sum fun a => choose (rowDeg R a) 2) + relEdges R = sum fun a => rowDeg R a * rowDeg R a := by
  rw [← sum_mul, ← sum_rowDeg, ← sum_add]
  exact sum_congr fun a => two_mul_choose_two _

/-- **Bipartite Kővári-Sós-Turán bound, counting form**: without `K_{2,2}` the pairs of partners of
the members of `α` are all different, so `∑ C(d(a), 2) ≤ C(n, 2)` with `n = |β|`. -/
theorem kst_bipartite_count (R : α → β → Bool) (h : ¬ HasK22 R) :
    (sum fun a => choose (rowDeg R a) 2) ≤ choose (size β) 2 := by
  have h1 := two_mul_sum_choose R
  have h2 := sum_rowDeg_sq_le R h
  have h3 := two_mul_choose_two (size β)
  omega

/-- The counting form is an equality when every two members of `β` have exactly one common partner. -/
theorem kst_bipartite_count_eq (R : α → β → Bool) (h : ¬ HasK22 R)
    (h' : ∀ b b', b ≠ b' → ∃ a, R a b = true ∧ R a b' = true) :
    (sum fun a => choose (rowDeg R a) 2) = choose (size β) 2 := by
  have h1 := two_mul_sum_choose R
  have h2 := sum_rowDeg_sq_le R h
  have h3 := two_mul_choose_two (size β)
  have h4 := sum_rowDeg_sq_ge R h'
  omega

/-- **Bipartite Kővári-Sós-Turán bound**: `e² ≤ m e + m n (n - 1)` for a `K_{2,2}`-free relation
between `m` and `n` points. It is written without subtraction. -/
theorem kst_bipartite (R : α → β → Bool) (h : ¬ HasK22 R) :
    relEdges R * relEdges R + size α * size β ≤
      size α * relEdges R + size α * (size β * size β) := by
  have h1 := sum_sq_le (rowDeg R)
  rw [sum_rowDeg] at h1
  have h2 := Nat.mul_le_mul_left (size α) (sum_rowDeg_sq_le R h)
  rw [Nat.mul_add, Nat.mul_add] at h2
  omega

/-- The integer form `e (e - m) ≤ m n (n - 1)`. -/
theorem kst_bipartite_int (R : α → β → Bool) (h : ¬ HasK22 R) :
    (relEdges R : Int) * (relEdges R - size α) ≤ size α * size β * (size β - 1) := by
  have h1 : ((relEdges R * relEdges R + size α * size β : Nat) : Int) ≤
      ((size α * relEdges R + size α * (size β * size β) : Nat) : Int) := Int.ofNat_le.2 (kst_bipartite R h)
  simp only [Int.natCast_add, Int.natCast_mul] at h1
  grind

end Bipartite

/-! ## Graphs -/

namespace Graph

/-- The graph contains a cycle of length four. The four vertices are distinct: neighbours differ
because there are no loops. -/
def HasC4 {V : Type u} (G : Graph V) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.adj a b = true ∧ G.adj b c = true ∧ G.adj c d = true ∧ G.adj d a = true

theorem hasK22_iff_hasC4 {V : Type u} [Fintype V] {G : Graph V} : HasK22 G.adj ↔ G.HasC4 := by
  constructor
  · rintro ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩
    exact ⟨a, b, a', b', h1, h2, h3, G.adj_symm h5, h6, G.adj_symm h4⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
    exact ⟨a, c, b, d, h1, h2, h3, G.adj_symm h6, G.adj_symm h4, h5⟩

/-- **Counting form**: `∑ C(deg v, 2) ≤ C(n, 2)` for every graph without `C_4`. -/
theorem kst_count {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4) :
    (sum fun v => choose (G.deg v) 2) ≤ choose n 2 := by
  have := kst_bipartite_count G.adj fun hk => h (hasK22_iff_hasC4.1 hk)
  rwa [size_fin] at this

/-- The counting form is an equality when every two vertices have exactly one common neighbour. -/
theorem kst_count_eq {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4)
    (h' : ∀ x y, x ≠ y → ∃ z, G.adj z x = true ∧ G.adj z y = true) :
    (sum fun v => choose (G.deg v) 2) = choose n 2 := by
  have := kst_bipartite_count_eq G.adj (fun hk => h (hasK22_iff_hasC4.1 hk)) h'
  rwa [size_fin] at this

/-- The windmill graph with `k` triangles that share the vertex `0`. -/
def windmill (k : Nat) : Graph (Fin (2 * k + 1)) where
  adj x y := x.1 != y.1 && (x.1 == 0 || y.1 == 0 || (x.1 + 1) / 2 == (y.1 + 1) / 2)
  symm x y := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
    omega
  irrefl x := by simp

theorem windmill_adj {k : Nat} {x y : Fin (2 * k + 1)} : (windmill k).adj x y = true ↔
    x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0 ∨ (x.1 + 1) / 2 = (y.1 + 1) / 2) := by
  simp [windmill, or_assoc]

theorem windmill_free (k : Nat) : ¬ (windmill k).HasC4 := by
  rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
  rw [windmill_adj] at h3 h4 h5 h6
  have h1 : a.1 ≠ c.1 := fun e => h1 (Fin.ext e)
  have h2 : b.1 ≠ d.1 := fun e => h2 (Fin.ext e)
  omega

/-- **The counting form is sharp for every odd `n`**: windmill graphs attain it. -/
theorem windmill_sharp (k : Nat) :
    (sum fun v => choose ((windmill k).deg v) 2) = choose (2 * k + 1) 2 := by
  refine kst_count_eq _ (windmill_free k) fun x y hne => ?_
  have hne : x.1 ≠ y.1 := fun e => hne (Fin.ext e)
  have hx := x.2
  have hy := y.2
  have other : ∀ x : Fin (2 * k + 1), x.1 ≠ 0 → ∃ z : Fin (2 * k + 1), z.1 ≠ 0 ∧ z.1 ≠ x.1 ∧
      (z.1 + 1) / 2 = (x.1 + 1) / 2 := by
    intro x h
    have := x.2
    rcases Nat.mod_two_eq_zero_or_one x.1 with e | e
    · exact ⟨⟨x.1 - 1, by omega⟩, by show x.1 - 1 ≠ 0; omega, by show x.1 - 1 ≠ _; omega,
        by show (x.1 - 1 + 1) / 2 = _; omega⟩
    · exact ⟨⟨x.1 + 1, by omega⟩, by show x.1 + 1 ≠ 0; omega, by show x.1 + 1 ≠ _; omega,
        by show (x.1 + 1 + 1) / 2 = _; omega⟩
  simp only [windmill_adj]
  by_cases h0 : x.1 = 0
  · obtain ⟨z, h1, h2, h3⟩ := other y (by omega)
    exact ⟨z, by omega, by omega⟩
  · by_cases h0' : y.1 = 0
    · obtain ⟨z, h1, h2, h3⟩ := other x h0
      exact ⟨z, by omega, by omega⟩
    · have : ((⟨0, by omega⟩ : Fin (2 * k + 1))).1 = 0 := rfl
      exact ⟨⟨0, by omega⟩, by omega, by omega⟩

/-- **Kővári-Sós-Turán bound for `C_4`**, without subtraction: `4 e² + n² ≤ 2 n e + n³`. -/
theorem kst {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4) :
    4 * (G.edges * G.edges) + n * n ≤ 2 * n * G.edges + n * (n * n) := by
  have h1 := kst_bipartite G.adj fun hk => h (hasK22_iff_hasC4.1 hk)
  have h2 : relEdges G.adj = 2 * G.edges := (sum_rowDeg G.adj).symm.trans G.handshake
  rw [h2, size_fin] at h1
  have h3 : 2 * G.edges * (2 * G.edges) = 4 * (G.edges * G.edges) := by grind
  have h4 : n * (2 * G.edges) = 2 * n * G.edges := by grind
  omega

/-- **Integer form**: `4 e² - 2 n e ≤ n² (n - 1)`. The left side is negative when `0 < 2 e < n`. -/
theorem kst_int {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4) :
    4 * (G.edges : Int) ^ 2 - 2 * n * G.edges ≤ (n : Int) ^ 2 * (n - 1) := by
  have h1 : ((4 * (G.edges * G.edges) + n * n : Nat) : Int) ≤
      ((2 * n * G.edges + n * (n * n) : Nat) : Int) := Int.ofNat_le.2 (kst G h)
  simp only [Int.natCast_add, Int.natCast_mul] at h1
  grind

/-- **Halved form**: `e (2 e - n) ≤ n C(n, 2)`. -/
theorem kst_int_half {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4) :
    (G.edges : Int) * (2 * G.edges - n) ≤ n * choose n 2 := by
  have h1 := kst_int G h
  have h2 : ((2 * choose n 2 + n : Nat) : Int) = ((n * n : Nat) : Int) := congrArg _ (two_mul_choose_two n)
  simp only [Int.natCast_add, Int.natCast_mul] at h2
  have h3 : (n : Int) ^ 2 * (n - 1) = 2 * (n * choose n 2) := by
    have : (n : Int) ^ 2 * (n - 1) = n * (n * n - n) := by grind
    rw [this, ← h2]
    grind
  have h4 : 4 * (G.edges : Int) ^ 2 - 2 * n * G.edges = 2 * (G.edges * (2 * G.edges - n)) := by grind
  omega

/-- Without subtraction the bound gives an explicit test that excludes too many edges. -/
theorem edges_lt_of_kst {n b : Nat} (G : Graph (Fin n)) (h : ¬ G.HasC4)
    (hb : 2 * n * b + n * (n * n) < 4 * (b * b) + n * n) (hn : n ≤ 4 * b) : G.edges < b := by
  apply Classical.byContradiction
  intro hc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hc)
  have h1 := G.kst h
  rw [hd] at h1
  have h2 : 4 * ((b + d) * (b + d)) = 4 * (b * b) + 2 * (4 * b * d) + 4 * (d * d) := by grind
  have h3 : 2 * n * (b + d) = 2 * n * b + 2 * (n * d) := by grind
  have h4 : n * d ≤ 4 * b * d := Nat.mul_le_mul_right d hn
  omega

/-! ## A test for four-cycles that can be evaluated -/

/-- Any two of the vertices below `n` have at most one common neighbour. -/
def c4Free (n : Nat) (a : Nat → Nat → Bool) : Bool :=
  allB n fun i => allB i fun j => decide (countB n (fun x => a i x && a j x) ≤ 1)

/-- Two distinct vertices of a graph without `C_4` have at most one common neighbour. -/
theorem codeg_le_one {n : Nat} {G : Graph (Fin n)} (h : ¬ G.HasC4) {x y : Fin n} (hne : x ≠ y) :
    card (fun z => G.adj x z = true ∧ G.adj y z = true) ≤ 1 :=
  card_le_one fun z w hz hw => Classical.byContradiction fun hzw =>
    h ⟨x, z, y, w, hne, hzw, hz.1, G.adj_symm hz.2, hw.2, G.adj_symm hw.1⟩

theorem hasC4_iff {n : Nat} {G : Graph (Fin n)} {a : Nat → Nat → Bool} (h : Describes a G) :
    c4Free n a = true ↔ ¬ G.HasC4 := by
  have hc : ∀ i j : Fin n, countB n (fun x => a i.1 x && a j.1 x) =
      card fun z => G.adj i z = true ∧ G.adj j z = true := fun i j => by
    rw [← card_fin]
    exact card_congr fun z => by rw [Bool.and_eq_true, h, h]
  constructor
  · rintro h1 ⟨x, y, z, w, h2, h3, h4, h5, h6, h7⟩
    have h8 : ∀ i j : Fin n, j.1 < i.1 → card (fun z => G.adj i z = true ∧ G.adj j z = true) ≤ 1 := by
      intro i j hij
      have := allB_iff.1 (allB_iff.1 h1 i.1 i.2) j.1 hij
      rwa [decide_eq_true_iff, hc] at this
    have h9 : ∀ i j : Fin n, j.1 < i.1 → G.adj i y = true → G.adj i w = true → G.adj j y = true →
        G.adj j w = true → False := by
      intro i j hij g1 g2 g3 g4
      have := length_le_card (s := fun z => G.adj i z = true ∧ G.adj j z = true) (l := [y, w])
        (by simpa using h3) (by simp [g1, g2, g3, g4])
      have := h8 i j hij
      simp only [List.length_cons, List.length_nil] at *
      omega
    rcases Nat.lt_or_gt_of_ne fun e => h2 (Fin.ext e) with g | g
    · exact h9 z x g (G.adj_symm h5) h6 h4 (G.adj_symm h7)
    · exact h9 x z g h4 (G.adj_symm h7) (G.adj_symm h5) h6
  · intro h1
    refine allB_iff.2 fun i hi => allB_iff.2 fun j hj => decide_eq_true ?_
    have := hc ⟨i, hi⟩ ⟨j, by omega⟩
    rw [this]
    exact codeg_le_one h1 fun e => by have := Fin.mk.inj e; omega

end Graph

end ExtremalRamsey
