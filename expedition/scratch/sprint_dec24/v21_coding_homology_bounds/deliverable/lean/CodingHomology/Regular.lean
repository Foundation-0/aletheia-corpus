import CodingHomology.Fano
/-
Regular matroids are those representable over every field. A matroid is regular as soon as it is representable over the
fields with two and with three elements (Tutte).
The proof takes the ternary matrix in standard form, reads its entries as 0, 1 and -1 in any field, and compares Gaussian
elimination over the two small fields with elimination over the third one.
-/
namespace CodingHomology

/-- Representable over every field. -/
def Regular {n : Nat} (M : Matroid n) : Prop := ∀ (K : Type) [Field K], Representable K M

section Lift
variable {K : Type} [Field K]

/-- The elements 0, 1, -1 of the field with three elements, read in another field. -/
def lift3 (K : Type) [Field K] (a : F3) : K := if a = 0 then 0 else if a = 1 then 1 else -1

theorem lift3_zero : lift3 K 0 = 0 := rfl
theorem lift3_one : lift3 K 1 = 1 := by
  show (if (1 : F3) = 0 then (0 : K) else if (1 : F3) = 1 then 1 else -1) = 1
  rw [ite_eq_right (by decide), ite_eq_left rfl]
theorem lift3_neg_one : lift3 K (-1) = -1 := by
  show (if (-1 : F3) = 0 then (0 : K) else if (-1 : F3) = 1 then 1 else -1) = -1
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

theorem lift3_f3 (a : F3) : lift3 F3 a = a := by
  rcases F3.cases a with h | h | h <;> subst h <;> decide

theorem lift3_ne_zero {a : F3} : lift3 K a ≠ 0 ↔ a ≠ 0 := by
  rcases F3.cases a with h | h | h <;> subst h
  · rw [lift3_zero]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [lift3_one]; exact ⟨fun _ => by decide, fun _ => one_ne_zero⟩
  · rw [lift3_neg_one]
    exact ⟨fun _ => by decide, fun _ h => one_ne_zero (K := K) (by grind)⟩

theorem lift3_mul (a b : F3) : lift3 K (a * b) = lift3 K a * lift3 K b := by
  have e1 : (0 * 0 : F3) = 0 := by decide
  rcases F3.cases a with h | h | h <;> rcases F3.cases b with h' | h' | h' <;> subst h <;> subst h'
  · rw [show (0 * 0 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (0 * 1 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (0 * -1 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (1 * 0 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (1 * 1 : F3) = 1 by decide, lift3_one]; grind
  · rw [show (1 * -1 : F3) = -1 by decide, lift3_one, lift3_neg_one]; grind
  · rw [show (-1 * 0 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (-1 * 1 : F3) = -1 by decide, lift3_one, lift3_neg_one]; grind
  · rw [show (-1 * -1 : F3) = 1 by decide, lift3_one, lift3_neg_one]; grind

/-- Differences are read correctly, except for `1 - (-1)` and `-1 - 1`. -/
theorem lift3_sub {a b : F3} (h : a = 0 ∨ b ≠ -a) : lift3 K (a - b) = lift3 K a - lift3 K b := by
  rcases F3.cases a with h1 | h1 | h1 <;> rcases F3.cases b with h' | h' | h' <;> subst h1 <;> subst h'
  · rw [show (0 - 0 : F3) = 0 by decide, lift3_zero]; grind
  · rw [show (0 - 1 : F3) = -1 by decide, lift3_zero, lift3_one, lift3_neg_one]; grind
  · rw [show (0 - -1 : F3) = 1 by decide, lift3_zero, lift3_one, lift3_neg_one]; grind
  · rw [show (1 - 0 : F3) = 1 by decide, lift3_zero, lift3_one]; grind
  · rw [show (1 - 1 : F3) = 0 by decide, lift3_zero, lift3_one]; grind
  · exact absurd h (by decide)
  · rw [show (-1 - 0 : F3) = -1 by decide, lift3_zero, lift3_neg_one]; grind
  · exact absurd h (by decide)
  · rw [show (-1 - -1 : F3) = 0 by decide, lift3_zero, lift3_neg_one]; grind
end Lift

/-! ### Independence modulo some rows -/

section Rows
variable {K : Type} [Field K] {m n : Nat}

/-- The columns in `s` are independent even when the rows in `R` are ignored. -/
def IndepOff (A : Mat K m n) (R : Places m) (s : Places n) : Prop :=
  ∀ x, (∀ i, s i = false → x i = 0) → (∀ i, R i = false → mv A x i = 0) → x = 0

theorem indepOff_none (A : Mat K m n) (s : Places n) : IndepOff A (fun _ => false) s ↔ IndepCols A s :=
  ⟨fun h x hx h0 => h x hx fun i _ => congrFun h0 i, fun h x hx h0 => h x hx (funext fun i => h0 i rfl)⟩

/-- A row of zeros can be ignored or kept. -/
theorem indepOff_zero_row {A : Mat K m n} {R : Places m} {p : Fin m} (hp : ∀ j, A p j = 0) (s : Places n) :
    IndepOff A R s ↔ IndepOff A (drop R p) s := by
  constructor
  · intro h x hx h0
    exact h x hx fun i hi => h0 i (Bool.eq_false_iff.2 fun h => by rw [(drop_iff.1 h).1] at hi; cases hi)
  · intro h x hx h0
    refine h x hx fun i hi => ?_
    by_cases hip : i = p
    · subst hip
      show sum (fun j => A i j * x j) = 0
      rw [sum_congr (g := fun _ => 0) fun j => by rw [hp j]; grind, sum_zero]
    · exact h0 i (Bool.eq_false_iff.2 fun h => by rw [drop_iff.2 ⟨h, hip⟩] at hi; cases hi)

/-- Elimination of the first column, with some rows ignored. -/
theorem clear_iff_off {c : Fin (n + 1) → Vec K m} {p : Fin m} {R : Places m} (hR : R p = false) (hp : c 0 p ≠ 0)
    {s : Places (n + 1)} (hs : s 0 = true) :
    IndepOff (tr c) R s ↔ IndepOff (tr (clear c p)) R fun i => s i.succ := by
  have e : ∀ (y : Vec K n) i, mv (tr (clear c p)) y i
      = mv (tr fun j => c j.succ) y i - mv (tr fun j => c j.succ) y p / c 0 p * c 0 i := by
    intro y i
    show sum (fun j => (c j.succ i - c j.succ p / c 0 p * c 0 i) * y j) = _
    have h1 : ∀ j, (c j.succ i - c j.succ p / c 0 p * c 0 i) * y j = c j.succ i * y j - c j.succ p * y j * (c 0 i / c 0 p) :=
      fun j => by grind
    rw [sum_congr h1, sum_sub, sum_mul_right]
    show mv (tr fun j => c j.succ) y i - mv (tr fun j => c j.succ) y p * _ = _
    grind
  constructor
  · intro h y hy h0
    have h1 : cons (-(mv (tr fun j => c j.succ) y p / c 0 p)) y = 0 := by
      refine h _ (Fin.cases (fun h => by rw [hs] at h; cases h) hy) fun i hi => ?_
      have := h0 i hi
      rw [e] at this
      rw [comb_succ]
      show c 0 i * -(mv (tr fun j => c j.succ) y p / c 0 p) + mv (tr fun j => c j.succ) y i = 0
      grind
    funext j; exact congrFun h1 j.succ
  · intro h x hx h0
    have h1 : ∀ i, R i = false → c 0 i * x 0 + mv (tr fun j => c j.succ) (fun j => x j.succ) i = 0 := h0
    have h2 := h (fun j => x j.succ) (fun i hi => hx i.succ hi) fun i hi => by
      rw [e]
      have a := h1 i hi
      have b := h1 p hR
      grind
    refine succ_zero ?_ h2
    have b := h1 p hR
    rw [h2, mv_zero, zero_at] at b
    grind

/-- Without the first column. -/
theorem skip_first {c : Fin (n + 1) → Vec K m} {R : Places m} {s : Places (n + 1)} (hs : s 0 = false) :
    IndepOff (tr c) R s ↔ IndepOff (tr fun j => c j.succ) R fun i => s i.succ := by
  constructor
  · intro h y hy h0
    have := h (cons 0 y) (Fin.cases (fun _ => rfl) hy) fun i hi => by
      rw [comb_succ]
      show c 0 i * 0 + mv (tr fun j => c j.succ) y i = 0
      rw [h0 i hi]; grind
    funext j; exact congrFun this j.succ
  · intro h x hx h0
    have h1 := hx 0 hs
    refine succ_zero h1 (h _ (fun i hi => hx i.succ hi) fun i hi => ?_)
    have := h0 i hi
    rw [comb_succ, h1] at this
    grind

/-- A first column that vanishes outside `R` makes every set that contains it dependent. -/
theorem zero_first {c : Fin (n + 1) → Vec K m} {R : Places m} {s : Places (n + 1)} (hs : s 0 = true)
    (h : ∀ i, R i = false → c 0 i = 0) : ¬ IndepOff (tr c) R s := by
  intro hI
  have := hI (unit 0) (fun i hi => unit_ne fun e => by rw [← e, hs] at hi; cases hi) fun i hi => by
    rw [mv_unit]; exact h i hi
  exact one_ne_zero (K := K) (by rw [← unit_self (R := K) (0 : Fin (n + 1)), this]; rfl)
end Rows

/-! ### Tutte's theorem -/

section Tutte
variable {m n : Nat}

/-- A matrix of the entries 0, 1, -1, read in the field `K`. -/
def read (K : Type) [Field K] (Z : Fin n → Vec F3 m) : Mat K m n := tr fun j i => lift3 K (Z j i)

/-- The binary and the ternary reading have the same independent sets, whichever rows are ignored. -/
def Agree (Z : Fin n → Vec F3 m) : Prop := ∀ R s, IndepOff (read F2 Z) R s ↔ IndepOff (read F3 Z) R s

/-- Elimination agrees with reading, unless a determinant is 2 or -2. -/
theorem read_clear {K : Type} [Field K] {Z : Fin (n + 1) → Vec F3 m} {p : Fin m} (hp : Z 0 p ≠ 0)
    (h : ∀ (j : Fin n) i, Z j.succ i = 0 ∨ Z j.succ p / Z 0 p * Z 0 i ≠ -Z j.succ i) :
    tr (clear (fun j i => lift3 K (Z j i)) p) = read K (clear Z p) := by
  funext i j
  show lift3 K (Z j.succ i) - lift3 K (Z j.succ p) / lift3 K (Z 0 p) * lift3 K (Z 0 i)
    = lift3 K (Z j.succ i - Z j.succ p / Z 0 p * Z 0 i)
  rw [lift3_sub (h j i), lift3_mul]
  congr 2
  -- division by 1 or -1
  have hv : ∀ a b : F3, b ≠ 0 → lift3 K a / lift3 K b = lift3 K (a / b) := fun a b hb => by
    have h1 : lift3 K b * lift3 K b = 1 := by
      rcases F3.cases b with e | e | e
      · exact absurd e hb
      · rw [e, lift3_one]; grind
      · rw [e, lift3_neg_one]; grind
    have h2 : (a / b : F3) = a * b := rfl
    have h3 : lift3 K b ≠ 0 := lift3_ne_zero.2 hb
    rw [h2, lift3_mul]; grind
  exact hv _ _ hp

/-- If two entries of the first column and two of another one give the determinant 2 or -2, the two readings differ. -/
theorem no_two {Z : Fin (n + 1) → Vec F3 m} (hZ : Agree Z) {p : Fin m} (hp : Z 0 p ≠ 0) (j : Fin n) (i : Fin m) :
    Z j.succ i = 0 ∨ Z j.succ p / Z 0 p * Z 0 i ≠ -Z j.succ i := by
  apply Classical.byContradiction
  intro hn
  rw [not_or, Classical.not_not] at hn
  obtain ⟨h1, h2⟩ := hn
  have h3 : Z 0 i ≠ 0 := fun h => h1 (by rw [h] at h2; grind)
  have h4 : Z j.succ p ≠ 0 := fun h => h1 (by rw [h] at h2; grind)
  have h0j : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  -- ignore all rows but i and p, and take the two columns
  let R : Places m := fun l => decide (l ≠ i ∧ l ≠ p)
  let s : Places (n + 1) := fun l => decide (l = 0 ∨ l = j.succ)
  have two : ∀ {K : Type} [Field K] (x : Vec K (n + 1)), (∀ l, s l = false → x l = 0) → ∀ q,
      mv (read K Z) x q = lift3 K (Z 0 q) * x 0 + lift3 K (Z j.succ q) * x j.succ := by
    intro K _ x hx q
    show lift3 K (Z 0 q) * x 0 + sum (fun l : Fin n => lift3 K (Z l.succ q) * x l.succ) = _
    rw [sum_single j]
    intro l hl
    rw [hx l.succ (decide_eq_false_iff_not.2 fun h => h.elim (Fin.succ_ne_zero l) fun e => hl (Fin.succ_inj.1 e))]; grind
  have hdep : ¬ IndepOff (read F2 Z) R s := by
    intro hI
    have := hI (unit 0 + unit j.succ) (fun l hl => by
      have hl := decide_eq_false_iff_not.1 hl
      rw [add_at, unit_ne fun e => hl (.inl e.symm), unit_ne fun e => hl (.inr e.symm)]; decide) fun q hq => by
        rw [two _ fun l hl => by
          have hl := decide_eq_false_iff_not.1 hl
          rw [add_at, unit_ne fun e => hl (.inl e.symm), unit_ne fun e => hl (.inr e.symm)]; decide]
        have hq : q = i ∨ q = p := Classical.byContradiction fun h => by
          rw [not_or] at h
          have h5 : R q = true := decide_eq_true h
          rw [hq] at h5; cases h5
        have one : ∀ a : F3, a ≠ 0 → lift3 F2 a = 1 := fun a ha => F2.ne_zero.1 (lift3_ne_zero.2 ha)
        rw [add_at, add_at, unit_self, unit_self, unit_ne h0j, unit_ne h0j.symm]
        rcases hq with e | e <;> rw [e]
        · rw [one _ h3, one _ h1]; decide
        · rw [one _ hp, one _ h4]; decide
    have h5 := congrFun this 0
    rw [add_at, unit_self, unit_ne h0j.symm] at h5
    have h5 : (1 + 0 : F2) = 0 := h5
    exact absurd h5 (by decide)
  refine hdep ((hZ R s).2 fun x hx h0 => ?_)
  have hi := h0 i (decide_eq_false_iff_not.2 fun h => h.1 rfl)
  have hp' := h0 p (decide_eq_false_iff_not.2 fun h => h.2 rfl)
  rw [two x hx, lift3_f3, lift3_f3] at hi hp'
  have hx0 : x 0 = 0 ∧ x j.succ = 0 := by
    generalize x 0 = a at *
    generalize x j.succ = b at *
    generalize Z 0 i = u at *
    generalize Z 0 p = v at *
    generalize Z j.succ i = w at *
    generalize Z j.succ p = t at *
    have key : ∀ a b u v w t : F3, u ≠ 0 → v ≠ 0 → w ≠ 0 → t ≠ 0 → t / v * u = -w → u * a + w * b = 0 → v * a + t * b = 0 →
        a = 0 ∧ b = 0 := by
      intro a b u v w t hu hv hw ht h1 h2 h3
      have e1 : t * u = -(w * v) := by grind
      have e2 : 2 * (w * v * a) = 0 := by grind
      have e3 : w * v * a = 0 := by grind
      have e4 : a = 0 := by grind
      exact ⟨e4, by grind⟩
    exact key a b u v w t h3 hp h1 h4 h2 hi hp'
  funext l
  by_cases hl : s l = true
  · rcases of_decide_eq_true hl with e | e <;> rw [e]
    · exact hx0.1
    · exact hx0.2
  · exact hx l (Bool.eq_false_iff.2 hl)

/-- **The two small fields decide.** If the binary and the ternary reading of a matrix with the entries 0, 1, -1 have the
same independent sets, so has the reading in every field. -/
theorem read_all (K : Type) [Field K] {Z : Fin n → Vec F3 m} (hZ : Agree Z) (R : Places m) (s : Places n) :
    IndepOff (read K Z) R s ↔ IndepOff (read F2 Z) R s := by
  induction n generalizing R with
  | zero => exact ⟨fun _ x _ _ => funext fun i => i.elim0, fun _ x _ _ => funext fun i => i.elim0⟩
  | succ n ih =>
    by_cases hs : s 0 = true
    · by_cases h0 : ∀ i, R i = false → Z 0 i = 0
      · exact ⟨fun h => absurd h (zero_first hs fun i hi => by rw [h0 i hi]; rfl),
          fun h => absurd h (zero_first hs fun i hi => by rw [h0 i hi]; rfl)⟩
      · obtain ⟨p, h0⟩ := Classical.not_forall.1 h0
        obtain ⟨hR, hp⟩ := Classical.not_imp.1 h0
        have h2 := no_two hZ hp
        -- one step of elimination in each field
        have step : ∀ (K : Type) [Field K] (R : Places m), R p = false → ∀ s : Places (n + 1), s 0 = true →
            (IndepOff (read K Z) R s ↔ IndepOff (read K (clear Z p)) R fun i => s i.succ) := by
          intro K _ R hR s hs
          rw [← read_clear hp h2]
          exact clear_iff_off hR (lift3_ne_zero.2 hp) hs
        have hrow : ∀ (K : Type) [Field K] j, read K (clear Z p) p j = 0 := by
          intro K _ j
          show lift3 K (Z j.succ p - Z j.succ p / Z 0 p * Z 0 p) = 0
          rw [show Z j.succ p - Z j.succ p / Z 0 p * Z 0 p = 0 by grind]; rfl
        have hZ' : Agree (clear Z p) := by
          intro R' s'
          have hR' : drop R' p p = false := Bool.eq_false_iff.2 fun h => (drop_iff.1 h).2 rfl
          rw [indepOff_zero_row (hrow F2) s', indepOff_zero_row (hrow F3) s']
          have a := step F2 (drop R' p) hR' (cons true s') rfl
          have b := step F3 (drop R' p) hR' (cons true s') rfl
          exact a.symm.trans ((hZ _ _).trans b)
        rw [step K R hR s hs, step F2 R hR s hs]
        exact ih hZ' R _
    · have hs := Bool.eq_false_iff.2 hs
      have a : ∀ (K : Type) [Field K] (R : Places m) (s : Places (n + 1)), s 0 = false →
          (IndepOff (read K Z) R s ↔ IndepOff (read K fun j => Z j.succ) R fun i => s i.succ) := fun K _ R s hs =>
        skip_first (c := fun j i => lift3 K (Z j i)) (R := R) hs
      have hZ' : Agree fun j => Z j.succ := by
        intro R' s'
        exact (a F2 R' (cons false s') rfl).symm.trans ((hZ _ _).trans (a F3 R' (cons false s') rfl))
      exact (a K R s hs).trans ((ih hZ' R _).trans (a F2 R s hs).symm)

end Tutte

/-! ### Standard form -/

section Standard
variable {n : Nat} {M : Matroid n}

/-- A largest independent set. -/
theorem Matroid.exists_basis (M : Matroid n) : ∃ b, M.Indep b ∧ ∀ e, b e = false → ¬ M.Indep (add b e) := by
  have key : ∀ k b, n - card b = k → M.Indep b → ∃ b, M.Indep b ∧ ∀ e, b e = false → ¬ M.Indep (add b e) := by
    intro k
    induction k with
    | zero => intro b hk hb; exact ⟨b, hb, fun e he h => by have := card_le (add b e); rw [card_add he] at this; omega⟩
    | succ k ih =>
      intro b hk hb
      by_cases h : ∀ e, b e = false → ¬ M.Indep (add b e)
      · exact ⟨b, hb, h⟩
      · obtain ⟨e, h⟩ := Classical.not_forall.1 h
        obtain ⟨he, h⟩ := Classical.not_imp.1 h
        exact ih _ (by rw [card_add he]; omega) (Classical.not_not.1 h)
  exact key _ _ rfl M.empty

/-- Coordinates with respect to a basis: the columns of the basis become unit vectors. -/
theorem standard_form {K : Type} [Field K] {m k : Nat} {A : Mat K m n} (hA : Represents A M) {b : Places n} {p : Fin k → Fin n}
    (hp : ∀ i j, p i = p j → i = j) (hb : ∀ i, b i = true ↔ ∃ j, p j = i) (h1 : M.Indep b)
    (h2 : ∀ e, b e = false → ¬ M.Indep (add b e)) :
    ∃ X : Mat K k n, Represents X M ∧ ∀ j, (fun i => X i (p j)) = unit j := by
  have hI := (hA b).1 h1
  have h3 : ∀ j, Im (pick A p) fun i => A i j := by
    intro j
    by_cases h4 : b j = true
    · obtain ⟨l, rfl⟩ := (hb _).1 h4
      exact ⟨unit l, mv_unit _ _⟩
    · exact column_in_span hb hI fun h5 => h2 j (Bool.eq_false_iff.2 h4) ((hA _).2 h5)
  obtain ⟨X, hX⟩ := lift _ _ h3
  have hinj := (indepCols_iff A hp hb).1 hI
  refine ⟨X, fun s => (hA s).trans ?_, fun j => ?_⟩
  · have e : ∀ x, mv A x = 0 ↔ mv X x = 0 := fun x => by
      rw [← hX, mm_mv]; exact ⟨hinj _, fun h => by rw [h, mv_zero]⟩
    exact ⟨fun h x hx h0 => h x hx ((e x).2 h0), fun h x hx h0 => h x hx ((e x).1 h0)⟩
  · refine hinj.eq ?_
    rw [mv_unit]
    exact congrFun (congrArg tr hX) (p j)

/-- In standard form, ignoring rows is the same as adding columns of the basis. -/
theorem ignore_rows {K : Type} [Field K] {k : Nat} {X : Mat K k n} {p : Fin k → Fin n} (hp : ∀ i j, p i = p j → i = j)
    (hX : ∀ j, (fun i => X i (p j)) = unit j) (R : Places k) (s : Places n) :
    IndepOff X R s ↔ (∀ i, R i = true → s (p i) = false) ∧
      IndepCols X fun l => s l || decide (∃ i, R i = true ∧ p i = l) := by
  have mem : ∀ l, (s l || decide (∃ i, R i = true ∧ p i = l)) = true ↔ s l = true ∨ ∃ i, R i = true ∧ p i = l := fun l => by
    rw [Bool.or_eq_true, decide_eq_true_eq]
  -- the image of a vector supported on basis columns
  have himg : ∀ y : Vec K k, mv X (spread p y) = y := by
    intro y
    rw [← pick_mv, show pick X p = one K k from funext fun i => funext fun j => by
      have := congrFun (hX j) i
      show X i (p j) = if i = j then 1 else 0
      rw [this]; simp only [unit, eq_comm], one_mv]
  constructor
  · intro h
    have hdis : ∀ i, R i = true → s (p i) = false := by
      intro i hi
      apply Bool.eq_false_iff.2
      intro hs
      have := h (unit (p i)) (fun l hl => unit_ne fun e => by rw [← e, hs] at hl; cases hl) fun l hl => by
        rw [mv_unit, hX]; exact unit_ne fun e => by rw [← e, hi] at hl; cases hl
      exact one_ne_zero (K := K) (by rw [← unit_self (R := K) (p i), this]; rfl)
    refine ⟨hdis, fun x hx h0 => ?_⟩
    -- split off the part on the added columns
    let y : Vec K k := fun i => if R i then x (p i) else 0
    have hz : x - spread p y = 0 := by
      refine h _ (fun l hl => ?_) fun i hi => ?_
      · by_cases hl2 : ∃ i, R i = true ∧ p i = l
        · obtain ⟨i, hi, rfl⟩ := hl2
          rw [sub_at, spread_at hp]
          show x (p i) - (if R i then x (p i) else 0) = 0
          rw [ite_eq_left hi]; grind
        · have h1 : x l = 0 := hx l (Bool.eq_false_iff.2 fun h => ((mem l).1 h).elim (fun h => by rw [h] at hl; cases hl) hl2)
          rw [sub_at, h1]
          by_cases hl3 : ∃ i, p i = l
          · obtain ⟨i, rfl⟩ := hl3
            rw [spread_at hp]
            show 0 - (if R i then x (p i) else 0) = 0
            rw [h1]; split <;> grind
          · rw [spread_off y fun j e => hl3 ⟨j, e⟩]; grind
      · rw [mv_sub, h0, himg]
        show 0 - (if R i then x (p i) else 0) = 0
        rw [hi, ite_eq_right (by decide)]; grind
    have hy : y = 0 := by
      rw [← himg y, ← show x = spread p y from vec_sub_eq_zero.1 hz, h0]
    rw [show x = spread p y from vec_sub_eq_zero.1 hz, hy]
    funext l; show sum _ = 0
    rw [sum_congr (g := fun _ => 0) fun j => by split <;> rfl, sum_zero]
  · rintro ⟨hdis, h⟩ x hx h0
    -- correct x on the added columns so that the image vanishes
    have hsupp : ∀ i, R i = false → mv X x i = 0 := h0
    have h1 := h (x - spread p (mv X x)) (fun l hl => by
      have hl : ¬ (s l = true ∨ ∃ i, R i = true ∧ p i = l) := fun h => by
        have h2 := (mem l).2 h
        rw [show (s l || decide (∃ i, R i = true ∧ p i = l)) = false from hl] at h2; cases h2
      rw [not_or] at hl
      rw [sub_at, hx l (Bool.eq_false_iff.2 hl.1)]
      by_cases hl3 : ∃ i, p i = l
      · obtain ⟨i, rfl⟩ := hl3
        rw [spread_at hp, hsupp i (Bool.eq_false_iff.2 fun hi => hl.2 ⟨i, hi, rfl⟩)]; grind
      · rw [spread_off _ fun j e => hl3 ⟨j, e⟩]; grind) (by rw [mv_sub, himg, vec_sub_self])
    funext l
    by_cases hl : s l = true
    · have h2 := congrFun h1 l
      rw [sub_at] at h2
      by_cases hl3 : ∃ i, p i = l
      · obtain ⟨i, rfl⟩ := hl3
        have hRi : R i = false := Bool.eq_false_iff.2 fun hi => by rw [hdis i hi] at hl; cases hl
        rw [spread_at hp, hsupp i hRi, zero_at] at h2
        show x (p i) = 0; grind
      · rw [spread_off _ fun j e => hl3 ⟨j, e⟩, zero_at] at h2
        show x l = 0; grind
    · exact hx l (Bool.eq_false_iff.2 hl)

/-- In standard form an entry vanishes iff exchanging one column of the basis gives a dependent set. -/
theorem entry_iff {K : Type} [Field K] {k : Nat} {X : Mat K k n} (hM : Represents X M) {p : Fin k → Fin n}
    (hp : ∀ i j, p i = p j → i = j) (hX : ∀ j, (fun i => X i (p j)) = unit j) (i : Fin k) (j : Fin n) :
    X i j ≠ 0 ↔ (∀ l, l ≠ i → decide (j = p l) = false) ∧
      M.Indep fun l => decide (l = j) || decide (∃ q, decide (q ≠ i) = true ∧ p q = l) := by
  have h1 := ignore_rows hp hX (fun q => decide (q ≠ i)) fun l => decide (l = j)
  have h2 : X i j ≠ 0 ↔ IndepOff X (fun q => decide (q ≠ i)) fun l => decide (l = j) := by
    have hone : ∀ x : Vec K n, (∀ l, decide (l = j) = false → x l = 0) → ∀ q, mv X x q = X q j * x j := fun x hx q =>
      sum_single j (fun l => X q l * x l) fun l hl => by rw [hx l (decide_eq_false_iff_not.2 hl)]; grind
    constructor
    · intro h x hx h0
      have := h0 i (decide_eq_false_iff_not.2 fun h => h rfl)
      rw [hone x hx] at this
      funext l
      by_cases hl : l = j
      · rw [hl]; show x j = 0; grind
      · exact hx l (decide_eq_false_iff_not.2 hl)
    · intro h h0
      have := h (unit j) (fun l hl => unit_ne fun e => decide_eq_false_iff_not.1 hl e.symm) fun q hq => by
        have hq : q = i := Classical.not_not.1 (decide_eq_false_iff_not.1 hq)
        rw [mv_unit, hq]; exact h0
      exact one_ne_zero (K := K) (by rw [← unit_self (R := K) j, this]; rfl)
  rw [h2, h1, hM]
  refine and_congr ⟨fun h l hl => ?_, fun h l hl => ?_⟩ Iff.rfl
  · have := h l (decide_eq_true hl)
    exact decide_eq_false_iff_not.2 fun e => decide_eq_false_iff_not.1 this e.symm
  · have := h l (of_decide_eq_true hl)
    exact decide_eq_false_iff_not.2 fun e => decide_eq_false_iff_not.1 this e.symm

/-- **Tutte's theorem.** A matroid that is representable over the fields with two and with three elements is representable
over every field. So the regular matroids are the matroids that are both binary and ternary, no fewer. -/
theorem regular_iff : Regular M ↔ Representable F2 M ∧ Representable F3 M := by
  refine ⟨fun h => ⟨h F2, h F3⟩, ?_⟩
  rintro ⟨⟨m2, A2, h2⟩, ⟨m3, A3, h3⟩⟩ K _
  obtain ⟨b, hb, hmax⟩ := M.exists_basis
  obtain ⟨p, hp, hbp⟩ := exists_list b
  obtain ⟨X2, r2, u2⟩ := standard_form h2 hp hbp hb hmax
  obtain ⟨X3, r3, u3⟩ := standard_form h3 hp hbp hb hmax
  have e3 : read F3 (tr X3) = X3 := by funext i j; exact lift3_f3 _
  -- both forms have the same nonzero entries, so the ternary one also describes the binary one
  have e2 : read F2 (tr X3) = X2 := by
    funext i j
    show lift3 F2 (X3 i j) = X2 i j
    have h := (entry_iff r3 hp u3 i j).trans (entry_iff r2 hp u2 i j).symm
    by_cases h0 : X3 i j = 0
    · rw [h0]
      exact (Classical.byContradiction fun hn => h.2 (fun e => hn (by rw [e]; rfl)) h0)
    · rw [F2.ne_zero.1 (h.1 h0)]; exact F2.ne_zero.1 (lift3_ne_zero.2 h0)
  have hag : Agree (tr X3) := by
    intro R s
    rw [e2, e3, ignore_rows hp u2, ignore_rows hp u3, ← r2, ← r3]
  refine ⟨_, read K (tr X3), fun s => ?_⟩
  rw [← indepOff_none, read_all K hag, e2, indepOff_none]
  exact r2 s
end Standard

/-! ### Examples -/

/-- The Fano matroid is binary and not regular, the non-Fano matroid and `U(2, 4)` are ternary and not regular. -/
theorem not_regular : ¬ Regular fano ∧ ¬ Regular nonFano ∧ ¬ Regular (uniform 2 4) :=
  ⟨fun h => fano_not_ternary (h F3), fun h => nonFano_not_binary (h F2), fun h => u24_not_binary (h F2)⟩

/-- `U(r, n)` with `r ≤ n` is regular iff it is binary. -/
theorem uniform_regular_iff {r n : Nat} (hr : r ≤ n) : Regular (uniform r n) ↔ Representable F2 (uniform r n) :=
  ⟨fun h => h F2, fun h _ _ => uniform_easy ((uniform_binary_iff hr).1 h)⟩

end CodingHomology
