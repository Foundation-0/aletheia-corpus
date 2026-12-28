import CodingHomology.Matroid
/-
Which fields represent a uniform matroid. The binary case is the statement about codes that meet the Singleton bound.
-/
namespace CodingHomology

/-! ### Uniform matroids -/

/-- The uniform matroid `U(r, n)`: the sets with at most `r` members are independent. -/
def uniform (r n : Nat) : Matroid n where
  Indep := fun s => card s ≤ r
  empty := by show sum _ ≤ r; exact Nat.le_trans (Nat.le_of_eq sum_zero) (Nat.zero_le _)
  subset := fun h ht => Nat.le_trans (card_mono h) ht
  exchange := fun {s t} _ ht hc => by
    obtain ⟨e, h1, h2⟩ := exists_missing hc
    exact ⟨e, h1, h2, by show card (add s e) ≤ r; rw [card_add h2]; exact Nat.le_trans hc ht⟩

/-- The first `r` places. -/
theorem card_first (n : Nat) {r : Nat} (h : r ≤ n) : card (fun i : Fin n => decide (i.val < r)) = r := by
  refine Eq.trans (sum_congr fun i => ?_) (count_first n h)
  simp only [decide_eq_true_eq]

section Uniform
variable {K : Type} [Field K] [DecidableEq K] {m n r : Nat}

/-- The places where a vector is not 0. -/
def support (x : Vec K n) : Places n := fun i => !decide (x i = 0)

theorem support_iff {x : Vec K n} {i : Fin n} : support x i = true ↔ x i ≠ 0 := by
  unfold support; rw [Bool.not_eq_true', decide_eq_false_iff_not]

theorem card_support (x : Vec K n) : card (support x) = wt x := sum_congr fun i => by
  by_cases h : x i = 0
  · rw [ite_eq_left h, ite_eq_right fun e => support_iff.1 e h]
  · rw [ite_eq_right h, ite_eq_left (support_iff.2 h)]

/-- **Uniform matroids are codes that meet the Singleton bound.** If the columns of `A` represent `U(r, n)` with
`r < n`, the kernel of `A` is an `[n, n - r, r + 1]` code. -/
theorem uniform_code {A : Mat K m n} (h : Represents A (uniform r n)) (hr : r < n) : IsCode (Ker A) (n - r) (r + 1) := by
  let s : Places n := fun i => decide (i.val < r)
  have hs : card s = r := card_first n (by omega)
  have hI : IndepCols A s := (h s).1 (Nat.le_of_eq hs)
  obtain ⟨p, hp, h1⟩ := exists_list s
  -- every column is a combination of the first r
  have h2 : ∀ j, Im (pick A p) fun i => A i j := by
    intro j
    by_cases h4 : s j = true
    · obtain ⟨l, rfl⟩ := (h1 _).1 h4
      exact ⟨unit l, mv_unit _ _⟩
    · refine column_in_span h1 hI fun h5 => ?_
      have h6 : card (add s j) ≤ r := (h _).2 h5
      rw [card_add (Bool.eq_false_iff.2 h4)] at h6; omega
  obtain ⟨X, hX⟩ := lift _ _ h2
  have hR : Rank A r := by
    have h3 : Rank (pick A p) (card s) := ((indepCols_iff A hp h1).1 hI).rank
    refine hs ▸ (HasDim.congr fun v => ⟨?_, ?_⟩).2 h3
    · rintro ⟨x, rfl⟩; exact ⟨mv X x, by rw [← mm_mv, hX]⟩
    · rintro ⟨y, rfl⟩; exact ⟨spread p y, (pick_mv A p y).symm⟩
  have hge : DistGe (Ker A) (r + 1) := fun c hc h0 => Nat.lt_of_not_le fun hle => by
    have h3 : IndepCols A (support c) := (h _).1 (by show card _ ≤ r; rw [card_support]; exact hle)
    exact h0 (h3 c (fun i hi => Classical.byContradiction fun hn => by rw [support_iff.2 hn] at hi; cases hi) hc)
  refine ⟨ker_subspace A, ker_dim hR, hge, ?_⟩
  -- the first r + 1 columns are dependent
  let t : Places n := fun i => decide (i.val < r + 1)
  have ht : card t = r + 1 := card_first n hr
  have hD : ¬ IndepCols A t := fun hI => by
    have : card t ≤ r := (h t).2 hI
    omega
  obtain ⟨x, hx⟩ := Classical.not_forall.1 hD
  obtain ⟨h3, hx⟩ := Classical.not_imp.1 hx
  obtain ⟨h4, h0⟩ := Classical.not_imp.1 hx
  refine ⟨x, h4, h0, Nat.le_antisymm ?_ (hge x h4 h0)⟩
  rw [← ht, ← card_support]
  exact card_mono fun i hi => Classical.byContradiction fun hn => support_iff.1 hi (h3 i (Bool.eq_false_iff.2 hn))

omit [DecidableEq K] in
/-- `U(0, n)`, `U(1, n)`, `U(n - 1, n)` and `U(n, n)` are representable over every field. -/
theorem uniform_easy (h : r = 0 ∨ r = 1 ∨ r + 1 = n ∨ r = n) : Representable K (uniform r n) := by
  by_cases h3 : r = n
  · -- the unit vectors
    subst h3
    refine ⟨r, one K r, fun s => ⟨fun _ x _ h0 => ?_, fun _ => card_le s⟩⟩
    rwa [one_mv] at h0
  by_cases h0 : r = 0
  · subst h0
    refine ⟨0, fun i => i.elim0, fun s => ⟨fun h => fun x hx _ => funext fun i => hx i ?_, fun h => ?_⟩⟩
    · exact Bool.eq_false_iff.2 fun hi => by
        have := card_pos.2 ⟨i, hi⟩
        have h : card s ≤ 0 := h
        omega
    · apply Nat.le_of_not_lt
      intro hpos
      obtain ⟨i, hi⟩ := card_pos.1 hpos
      have := h (unit i) (fun j hj => unit_ne fun e => by rw [← e, hi] at hj; cases hj) (funext fun i => i.elim0)
      exact one_ne_zero (K := K) (by rw [← unit_self (R := K) i, this]; rfl)
  by_cases h1 : r = 1
  · subst h1
    refine ⟨1, fun _ _ => 1, fun s => ⟨fun h x hx h0 => ?_, fun h => ?_⟩⟩
    · -- a vector supported on one place has its entry as its sum
      apply Classical.byContradiction
      intro hne
      obtain ⟨i, hi⟩ := exists_entry hne
      have hsi : s i = true := Classical.byContradiction fun hn => hi (hx i (Bool.eq_false_iff.2 hn))
      have hsj : ∀ j, j ≠ i → x j = 0 := fun j hj => hx j (Bool.eq_false_iff.2 fun hs => by
        have := two_terms_le_sum (fun i => if s i then 1 else 0) hj
        rw [ite_eq_left hs, ite_eq_left hsi] at this
        have h : card s ≤ 1 := h
        have : 1 + 1 ≤ card s := this
        omega)
      have h5 : sum x = 0 := (sumZero_ker x).2 h0
      rw [sum_single i x hsj] at h5
      exact hi h5
    · apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨i, j, hij, hi, hj⟩ := two_ones (f := fun i => if s i then 1 else 0) (fun i => by split <;> omega) hlt
      have hi : s i = true := Classical.byContradiction fun hn => by rw [ite_eq_right hn] at hi; omega
      have hj : s j = true := Classical.byContradiction fun hn => by rw [ite_eq_right hn] at hj; omega
      have h5 := h (unit i - unit j) (fun k hk => by
        have e1 : i ≠ k := fun e => by rw [← e, hi] at hk; cases hk
        have e2 : j ≠ k := fun e => by rw [← e, hj] at hk; cases hk
        rw [sub_at, unit_ne e1, unit_ne e2]; grind) ((sumZero_ker _).1 (by
          show sum (fun k => (unit i : Vec K n) k - (unit j : Vec K n) k) = 0
          rw [sum_sub, sum_unit, sum_unit]; grind))
      have h6 := congrFun h5 i
      rw [sub_at, unit_self, unit_ne fun e => hij e.symm, zero_at] at h6
      exact one_ne_zero (K := K) (by grind)
  · -- differences of neighbours along a path: the only relations are the constant ones
    obtain rfl : n = r + 1 := by omega
    refine ⟨r, path K r, fun s => ⟨fun h x hx h0 => ?_, fun h => ?_⟩⟩
    · obtain ⟨a, rfl⟩ := (path_ker x).1 h0
      obtain ⟨i, _, hi⟩ : ∃ i, (fun _ : Fin (r + 1) => true) i = true ∧ s i = false := exists_missing (by
        have h : card s ≤ r := h
        have : card (fun _ : Fin (r + 1) => true) = r + 1 := by
          show sum (fun _ => 1) = _
          rw [sum_const, Nat.mul_one]
        omega)
      funext j; exact hx i hi
    · apply Nat.le_of_not_lt
      intro hlt
      have hall : ∀ i, s i = true := fun i => by
        have := eq_of_card (s := s) (t := fun _ => true) (fun _ _ => rfl) (by
          have := card_le (fun _ : Fin (r + 1) => true)
          have hlt : r < card s := hlt
          omega)
        rw [this]
      have h5 := h (fun _ => 1) (fun i hi => by rw [hall i] at hi; cases hi) ((path_ker _).2 ⟨1, rfl⟩)
      exact one_ne_zero (K := K) (congrFun h5 0)

end Uniform

/-- **Binary uniform matroids.** `U(r, n)` with `r ≤ n` is representable over the field with two elements iff `r` is 0,
1, `n - 1` or `n`. -/
theorem uniform_binary_iff {r n : Nat} (hr : r ≤ n) :
    Representable F2 (uniform r n) ↔ r = 0 ∨ r = 1 ∨ r + 1 = n ∨ r = n := by
  constructor
  · rintro ⟨m, A, h⟩
    by_cases h1 : r = n
    · exact .inr (.inr (.inr h1))
    · have := binary_mds (uniform_code h (by omega)) (by omega) (by omega)
      omega
  · exact uniform_easy

/-- `U(2, 4)` is not binary. A representation would be a `[4, 2, 3]` code. -/
theorem u24_not_binary : ¬ Representable F2 (uniform 2 4) := fun h => by
  have := (uniform_binary_iff (by omega)).1 h
  omega

/-- The check matrix of a ternary `[4, 2, 3]` code. -/
def tetra : Mat F3 2 4 := fun i j => if i.val = 0 then (if j.val = 1 then 0 else 1) else if j.val = 0 then 0 else if j.val = 3 then -1 else 1

instance {r n : Nat} (s : Places n) : Decidable ((uniform r n).Indep s) := inferInstanceAs (Decidable (card s ≤ r))

theorem tetra_represents : Represents tetra (uniform 2 4) := by unfold Represents; decide +kernel

/-- `U(2, 4)` is ternary. -/
theorem u24_ternary : Representable F3 (uniform 2 4) := ⟨2, tetra, tetra_represents⟩

/-- There is a ternary `[4, 2, 3]` code, so the field matters for the Singleton bound. -/
theorem ternary_423 : IsCode (Ker tetra) 2 3 := uniform_code tetra_represents (by omega)

end CodingHomology
