import ExtremalRamsey.FourCycle

/-!
# Tables without a four-cycle

Deleting a vertex, and a search that builds the adjacency table of a graph row by row.
-/

namespace ExtremalRamsey

namespace Graph

/-! ## Deleting a vertex -/

/-- The numbers below `n + 1` without `v`, in order. -/
def skip {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.1 < v.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem skip_val {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    (skip v i).1 = if i.1 < v.1 then i.1 else i.1 + 1 := by
  unfold skip; split <;> rfl

theorem exists_skip {n : Nat} {v x : Fin (n + 1)} (h : x ≠ v) : ∃ i, skip v i = x := by
  have h : x.1 ≠ v.1 := fun e => h (Fin.ext e)
  by_cases hx : x.1 < v.1
  · exact ⟨⟨x.1, by omega⟩, Fin.ext (by rw [skip_val]; simp [hx])⟩
  · refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
    rw [skip_val]
    simp only
    split <;> omega

theorem skip_lt {n : Nat} {v : Fin (n + 1)} {i j : Fin n} : (skip v i).1 < (skip v j).1 ↔ i.1 < j.1 := by
  rw [skip_val, skip_val]
  split <;> split <;> omega

/-- The graph without the vertex `v`. -/
def delete {n : Nat} (G : Graph (Fin (n + 1))) (v : Fin (n + 1)) : Graph (Fin n) := G.pullback (skip v)

/-- Deleting `v` removes at most `deg v` edges. -/
theorem edges_le_delete {n : Nat} (G : Graph (Fin (n + 1))) (v : Fin (n + 1)) :
    G.edges ≤ (G.delete v).edges + G.deg v := by
  unfold edges
  rw [card_split _ fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ v ∧ p.2 ≠ v]
  refine Nat.add_le_add ?_ ?_
  · refine card_le_of_rel (fun p q => skip v q.1 = p.1 ∧ skip v q.2 = p.2) ?_ ?_
    · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨i, rfl⟩ := exists_skip h3
      obtain ⟨j, rfl⟩ := exists_skip h4
      exact ⟨(i, j), ⟨skip_lt.1 h1, h2⟩, rfl, rfl⟩
    · rintro ⟨x, y⟩ ⟨x', y'⟩ q _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  · refine card_le_of_rel (fun p z => (p.1 = v ∧ p.2 = z) ∨ (p.2 = v ∧ p.1 = z)) ?_ ?_
    · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x = v
      · subst hx; exact ⟨y, h2, .inl ⟨rfl, rfl⟩⟩
      · have hy : y = v := Classical.byContradiction fun hy => h3 ⟨hx, hy⟩
        subst hy; exact ⟨x, G.adj_symm h2, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y⟩ ⟨x', y'⟩ z ⟨⟨h1, _⟩, _⟩ ⟨⟨h2, _⟩, _⟩ h3 h4
      simp only [Fin.lt_def] at h1 h2
      simp only [Prod.mk.injEq, Fin.ext_iff] at *
      omega

theorem pullback_free {n m : Nat} {G : Graph (Fin n)} {f : Fin m → Fin n}
    (hi : ∀ i j, f i = f j → i = j) (h : ¬ G.HasC4) : ¬ (G.pullback f).HasC4 := by
  rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
  exact h ⟨_, _, _, _, fun e => h1 (hi _ _ e), fun e => h2 (hi _ _ e), h3, h4, h5, h6⟩

theorem delete_free {n : Nat} {G : Graph (Fin (n + 1))} (h : ¬ G.HasC4) (v : Fin (n + 1)) :
    ¬ (G.delete v).HasC4 := by
  have hi : ∀ i j, skip v i = skip v j → i = j := fun i j e => by
    have h1 := skip_lt (v := v) (i := i) (j := j)
    have h2 := skip_lt (v := v) (i := j) (j := i)
    rw [e] at h1 h2
    exact Fin.ext (by omega)
  exact pullback_free hi h

/-! ## A search row by row -/

/-- The adjacency function of a graph on all numbers. -/
def adjFn {n : Nat} (G : Graph (Fin n)) (i j : Nat) : Bool :=
  if h : i < n ∧ j < n then G.adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false

theorem describes_adjFn {n : Nat} (G : Graph (Fin n)) : Describes (adjFn G) G := fun i j => by
  simp [adjFn]

/-- The rows of the adjacency table as bit masks. -/
def rowMask {n : Nat} (G : Graph (Fin n)) (i : Nat) : Nat := maskOf (adjFn G i) n

theorem bit_rowMask {n : Nat} (G : Graph (Fin n)) {i j : Nat} (hj : j < n) :
    bit (rowMask G i) j = adjFn G i j := by
  rw [rowMask, bit_maskOf]; simp [hj]

/-- At most one bit is set. -/
def small (x : Nat) : Bool := force x fun x => Nat.beq (Nat.land x (Nat.pred x)) 0

/-- The entries of column `k` in the earlier rows, as a mask. By symmetry they start row `k`. -/
def column (k : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => column k rs + bif bit r k then 2 ^ rs.length else 0

/-- The possible next rows of a symmetric table without loops. -/
def nextRows (n : Nat) (prev : List Nat) : List Nat :=
  force (column prev.length prev) fun c => force (2 ^ (prev.length + 1)) fun w =>
    (List.range (2 ^ (n - 1 - prev.length))).map fun h => c + w * h

/-- The new row has at most one common neighbour with each earlier row, and an allowed degree. -/
def rowFits (n lo hi : Nat) (prev : List Nat) (m : Nat) : Bool :=
  (prev.all fun r => small (Nat.land m r)) && decide (lo ≤ countB n (bit m)) && decide (countB n (bit m) ≤ hi)

/-- No table without `C_4`, with degrees between `lo` and `hi`, has degree sum at least `need`. The
list `start` holds the first rows, latest first. The first part tests that `small` works for numbers
with `n` bits. -/
def noC4Table (n lo hi need : Nat) (start : List Nat) : Bool :=
  (allB (2 ^ n) fun x => decide (1 < countB n (bit x)) || small x) &&
    noPath (nextRows n) (rowFits n lo hi)
      (fun rows => decide (need ≤ (rows.map fun m => countB n (bit m)).sum)) (n - start.length) start

theorem sum_history (ρ : Nat → Nat) (f : Nat → Nat) (n : Nat) :
    ((history ρ n).map f).sum = ((List.range n).map fun i => f (ρ i)).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history, List.map_cons, List.sum_cons, ih, List.range_succ]; simp [Nat.add_comm]

theorem noC4Table_sound {n lo hi need k : Nat} (G : Graph (Fin n)) (hk : k ≤ n)
    (h : noC4Table n lo hi need (history (rowMask G) k) = true) (hG : ¬ G.HasC4) (hd : ∀ v, lo ≤ G.deg v ∧ G.deg v ≤ hi) : 2 * G.edges < need := by
  have hdeg : ∀ i (hi : i < n), countB n (bit (rowMask G i)) = G.deg ⟨i, hi⟩ := fun i hi => by
    rw [deg_eq (describes_adjFn G)]
    exact countB_congr fun j hj => bit_rowMask G hj
  rw [noC4Table, Bool.and_eq_true, allB_iff, length_history] at h
  have hcol : ∀ i k, k ≤ n → i < n → column i (history (rowMask G) k) = maskOf (adjFn G i) k := by
    intro i k hk hi
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkn : k < n := hk
      have e : adjFn G k i = adjFn G i k := by simp [adjFn, hi, hkn, G.symm ⟨k, hkn⟩ ⟨i, hi⟩]
      rw [history, column, length_history, ih (by omega), bit_rowMask G hi, e, maskOf]
  have h1 := noPath_sound (n := n) (rowMask G) (fun i hi => ?_) (fun i hi => ?_) (n - k) k (by omega) h.2
  · rw [sum_history, decide_eq_false_iff_not] at h1
    rw [← G.handshake]
    have h2 : sum G.deg = ((List.range n).map fun i => countB n (bit (rowMask G i))).sum := by
      rw [← sum_fin]
      exact sum_congr fun v => (hdeg v.1 v.2).symm
    omega
  · rw [nextRows, force_eq, force_eq, length_history, hcol i i (by omega) hi]
    have h2 : maskOf (adjFn G i) (i + 1) = maskOf (adjFn G i) i := by
      have : adjFn G i i = false := by simp [adjFn, hi, G.irrefl]
      rw [maskOf, this]; rfl
    refine List.mem_map.2 ⟨rowMask G i / 2 ^ (i + 1), List.mem_range.2 ?_, ?_⟩
    · refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, show i + 1 + (n - 1 - i) = n by omega]
      exact maskOf_lt _ _
    · rw [← h2, ← maskOf_mod (adjFn G i) (show i + 1 ≤ n by omega)]
      exact Nat.mod_add_div _ _
  · have h2 := hd ⟨i, hi⟩
    have h3 : (history (rowMask G) i).all (fun r => small (Nat.land (rowMask G i) r)) = true := by
      have key : ∀ k, k ≤ i → (history (rowMask G) k).all (fun r => small (Nat.land (rowMask G i) r)) = true := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hkn : k < n := by omega
          have e : countB n (bit (rowMask G i &&& rowMask G k)) =
              card fun z => G.adj ⟨i, hi⟩ z = true ∧ G.adj ⟨k, hkn⟩ z = true := by
            rw [countB_congr (q := fun x => adjFn G i x && adjFn G k x) fun x hx => by
              rw [bit_and, bit_rowMask G hx, bit_rowMask G hx], ← card_fin]
            exact card_congr fun z => by simp [adjFn, hi, hkn]
          have h4 := h.1 (rowMask G i &&& rowMask G k)
            (Nat.lt_of_le_of_lt Nat.and_le_left (maskOf_lt _ _))
          have h5 := codeg_le_one hG (x := ⟨i, hi⟩) (y := ⟨k, hkn⟩) fun e => by
            have := Fin.mk.inj e; omega
          rw [Bool.or_eq_true, decide_eq_true_iff, e] at h4
          rw [history, List.all_cons, ih (by omega), Bool.and_true]
          exact h4.resolve_left (by omega)
      exact key i (Nat.le_refl _)
    rw [rowFits, h3, hdeg i hi]
    simp [h2]

/-! ## Relabelling a regular graph -/

/-- The vertices can be listed so that a given vertex comes first and its neighbours follow. -/
theorem exists_relabelling {n : Nat} (G : Graph (Fin n)) (v : Fin n) :
    ∃ f : Fin n → Fin n, (∀ i j, f i = f j → i = j) ∧ (∀ y, ∃ i, f i = y) ∧
      ∀ i, i.1 < n → G.adj v (f i) = (decide (0 < i.1) && decide (i.1 ≤ G.deg v)) ∧ (i.1 = 0 → f i = v) := by
  obtain ⟨l, h1, h2, h3⟩ := exists_list fun y => G.adj v y = true
  obtain ⟨m, h4, _, h6⟩ := exists_list fun y => y ≠ v ∧ ¬ G.adj v y = true
  have hv : v ∉ l := fun h => by have := (h3 v).1 h; rw [G.irrefl] at this; cases this
  have hn : (v :: (l ++ m)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append.2 ⟨h1, h4, ?_⟩⟩
    · rcases List.mem_append.1 h with h | h
      · exact hv h
      · exact ((h6 v).1 h).1 rfl
    · rintro x hx y hy rfl
      exact ((h6 x).1 hy).2 ((h3 x).1 hx)
  have hall : ∀ y, y ∈ v :: (l ++ m) := fun y => by
    rw [List.mem_cons, List.mem_append, h3, h6]
    by_cases e : y = v
    · exact .inl e
    · exact .inr ((Classical.em (G.adj v y = true)).imp id fun h => ⟨e, h⟩)
  have hlen : (v :: (l ++ m)).length = n := by
    have := card_eq_length (s := fun _ : Fin n => True) hn fun y => ⟨fun _ => trivial, fun _ => hall y⟩
    rw [← this, card_univ, size_fin]
  refine ⟨fun i => (v :: (l ++ m))[i.1]'(by rw [hlen]; exact i.2), fun i j e => ?_, fun y => ?_, fun i _ => ⟨?_, ?_⟩⟩
  · exact Fin.ext ((getElem_inj hn).1 e)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hall y)
    exact ⟨⟨i, by rw [← hlen]; exact hi⟩, e⟩
  · obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp [G.irrefl]
    | succ i =>
      have hl : l.length = G.deg v := h2
      simp only [List.getElem_cons_succ]
      by_cases h : i < l.length
      · rw [List.getElem_append_left h, (h3 _).1 (List.getElem_mem h)]
        simp; omega
      · rw [List.getElem_append_right (by omega)]
        have h8 : i - l.length < m.length := by
          simp only [List.length_cons, List.length_append] at hlen; omega
        have h7 := ((h6 _).1 (List.getElem_mem h8)).2
        rw [Bool.not_eq_true] at h7
        rw [h7]
        simp; omega
  · intro e
    obtain ⟨i, hi⟩ := i
    subst e
    rfl

/-- Relabelling keeps the degrees. -/
theorem deg_pullback {n : Nat} (G : Graph (Fin n)) {f : Fin n → Fin n} (hi : ∀ i j, f i = f j → i = j)
    (hs : ∀ y, ∃ i, f i = y) (i : Fin n) : (G.pullback f).deg i = G.deg (f i) := by
  refine Nat.le_antisymm (card_le_of_inj f (fun _ h => h) fun x y _ _ e => hi x y e) ?_
  refine card_le_of_rel (fun y j => f j = y) (fun y hy => ?_) fun y y' j _ _ e e' => e.symm.trans e'
  obtain ⟨j, rfl⟩ := hs y
  exact ⟨j, hy, rfl⟩

end Graph

end ExtremalRamsey
