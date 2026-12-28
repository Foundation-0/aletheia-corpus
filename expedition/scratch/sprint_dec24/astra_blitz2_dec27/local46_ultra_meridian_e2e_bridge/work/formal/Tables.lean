import Init

namespace Meridian.Table

abbrev Row := Nat × List Nat
abbrev Result := Option (Nat × Nat × Bool)

/-- Score, earliest winning index and a unique maximum flag. -/
def insert (x : Nat) : Result → Result
  | none => some (x, 0, true)
  | some (m, j, b) =>
    if x < m then some (m, j + 1, b) else some (x, 0, decide (m < x))

def rank : List Nat → Result
  | [] => none
  | x :: xs => insert x (rank xs)

def valid (xs : List Nat) : Result → Prop
  | none => xs = []
  | some (m, i, b) =>
    ∃ h : i < xs.length, xs[i] = m ∧
    ∀ j (hj : j < xs.length), xs[j] ≤ m ∧ (b = true → j ≠ i → xs[j] < m)

theorem rank_valid (xs : List Nat) : valid xs (rank xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rank]
    cases he : rank xs with
    | none =>
      rw [he] at ih
      change xs = [] at ih
      subst xs
      refine ⟨Nat.zero_lt_succ _, rfl, ?_⟩
      intro j hj
      have hz : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst j
      exact ⟨Nat.le_refl x, fun _ h => False.elim (h rfl)⟩
    | some p =>
      obtain ⟨m, i, b⟩ := p
      rw [he] at ih
      obtain ⟨hi, hm, hu⟩ := ih
      rw [insert]
      cases Nat.lt_or_ge x m with
      | inl h =>
        rw [ite_eq_left h]
        refine ⟨Nat.succ_lt_succ hi, hm, ?_⟩
        intro j hj
        cases j with
        | zero => exact ⟨Nat.le_of_lt h, fun _ _ => h⟩
        | succ j =>
          have u := hu j (Nat.lt_of_succ_lt_succ hj)
          exact ⟨u.1, fun hb hn => u.2 hb (fun eq => hn (congrArg Nat.succ eq))⟩
      | inr h =>
        rw [ite_eq_right (Nat.not_lt_of_ge h)]
        refine ⟨Nat.zero_lt_succ _, rfl, ?_⟩
        intro j hj
        cases j with
        | zero => exact ⟨Nat.le_refl x, fun _ hn => False.elim (hn rfl)⟩
        | succ j =>
          have u := hu j (Nat.lt_of_succ_lt_succ hj)
          exact ⟨Nat.le_trans u.1 h, fun hb _ => Nat.lt_of_le_of_lt u.1 (of_decide_eq_true hb)⟩

def chosen (scores : List Nat) : Nat :=
  match rank scores with
  | none => 0
  | some (_, i, _) => i

def accepts (row : Row) : Bool :=
  match rank row.2 with
  | some (_, i, true) => decide (i = row.1)
  | some (_, _, false) => false
  | none => false

def check : List Row → Bool
  | [] => true
  | row :: rows => accepts row && check rows

theorem strict_winner (row : Row) (h : accepts row = true) :
    chosen row.2 = row.1 ∧
    ∃ p : row.1 < row.2.length,
      ∀ j (hj : j < row.2.length), j ≠ row.1 → row.2[j] < row.2[row.1] := by
  have hv := rank_valid row.2
  unfold accepts at h
  unfold chosen
  cases he : rank row.2 with
  | none =>
    rw [he] at h
    contradiction
  | some p =>
    obtain ⟨m, i, b⟩ := p
    rw [he] at h hv
    cases b with
    | false => contradiction
    | true =>
      have eq : i = row.1 := of_decide_eq_true h
      subst i
      obtain ⟨hi, hm, hu⟩ := hv
      refine ⟨rfl, hi, ?_⟩
      intro j hj hn
      rw [hm]
      exact (hu j hj).2 rfl hn

theorem check_at (rows : List Row) (h : check rows = true) (t : Fin rows.length) :
    accepts (rows.get t) = true := by
  induction rows with
  | nil => exact False.elim (Nat.not_lt_zero _ t.isLt)
  | cons row rows ih =>
    rw [check] at h
    cases hr : accepts row with
    | false =>
      rw [hr] at h
      contradiction
    | true =>
      rw [hr] at h
      obtain ⟨i, hi⟩ := t
      cases i with
      | zero => exact hr
      | succ j => exact ih h ⟨j, Nat.lt_of_succ_lt_succ hi⟩

#print axioms rank_valid
#print axioms strict_winner
#print axioms check_at

end Meridian.Table
