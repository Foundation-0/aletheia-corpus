from pathlib import Path
s=Path('form.lean').read_text()
s=s[:s.index("def pairs")]+"""def total (f : Nat → Nat) (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f (x + d) + total f d xs

def reps (a : List Nat) (d : Nat) := total (fun y => copies y a) d a

""" +s[s.index("/-- Check"):]
s=s[:s.index("theorem outside")]+"""private theorem isMark {a : List Nat} {z : Nat} (h : copies z a = 1) : z ∈ a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases e : x == z with
    | true =>
      have eq := Nat.eq_of_beq_eq_true e
      exact eq ▸ List.Mem.head xs
    | false =>
      change (bif x == z then (copies z xs).succ else copies z xs) = 1 at h
      rw [e] at h
      exact .tail x (ih h)

private theorem outside {a : List Nat} {m d : Nat} (h : ∀ x ∈ a, x ≤ m)
    (hd : m < d) (l : List Nat) : total (fun y => copies y a) d l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x+d) a + total (fun y => copies y a) d xs = 0
    rw [noCopies (Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)) h, ih]

-- The numeral is an untrusted lookup table. Only positive indices are needed.
def entry (bits y : Nat) := (Nat.shiftRight bits y) % 2

def tableOK (a : List Nat) (bits m : Nat) :=
  scan (fun y => copies y a == entry bits y) (m+m)

private theorem agrees {f t : Nat → Nat} {m d : Nat}
    (ht : ∀ y, 0 < y → y ≤ m+m → f y = t y) (hd : 0 < d) (hle : d ≤ m)
    (l : List Nat) (hl : ∀ x ∈ l, x ≤ m) :
    total f d l = total t d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hp := Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)
    have hu := Nat.add_le_add (hl x (.head _)) hle
    change f (x+d) + total f d xs = t (x+d) + total t d xs
    rw [ht _ hp hu, ih (fun z hz => hl z (.tail x hz))]

private theorem same {a : List Nat} {bits m : Nat}
    (ht : tableOK a bits m = true) : ∀ y, 0 < y → y ≤ m+m → copies y a = entry bits y :=
  fun _ hy hu => Nat.eq_of_beq_eq_true (checked
    (p := fun y => copies y a == entry bits y) ht hy hu)

def within (a : List Nat) (g bits d : Nat) :=
  (total (entry bits) d a).ble g

theorem cover {a : List Nat} {m g bits : Nat}
    (hm : ∀ x ∈ a, x ≤ m) (ht : tableOK a bits m = true)
    (h : scan (within a g bits) m = true) :
    ∀ d, 0 < d → reps a d ≤ g := by
  intro d hd
  change total (fun y => copies y a) d a ≤ g
  cases Nat.lt_or_ge m d with
  | inl s =>
    rw [outside hm s]
    exact Nat.zero_le _
  | inr l =>
    rw [agrees (same ht) hd l a hm]
    exact Nat.le_of_ble_eq_true (checked h hd l)

/-- An insertion at any vacant position would violate the bound. -/
def Maximal (g m : Nat) (a : List Nat) :=
  ∀ z, z ≤ m → z ∉ a → ∃ d, 0 < d ∧ g < reps (z :: a) d

-- Byte z of code supplies a proposed excess distance for position z.
def proposed (code z : Nat) := (Nat.shiftRight code (8*z)) % 256

def augmented (bits z y : Nat) :=
  bif z == y then (entry bits y).succ else entry bits y

def blocked (a : List Nat) (g m bits code z : Nat) : Bool :=
  let d := proposed code z
  bif entry bits z == 1 then true else
    (1 : Nat).ble d && (d.ble m && (g+1).ble (total (augmented bits z) d (z :: a)))

theorem maximal {a : List Nat} {g m bits : Nat} (code : Nat)
    (hm : ∀ x ∈ a, x ≤ m) (hz : 0 ∈ a) (ht : tableOK a bits m = true)
    (h : scan (blocked a g m bits code) m = true) : Maximal g m a := by
  intro z hu fresh
  have pos : 0 < z := by
    cases z with
    | zero => exact False.elim (fresh hz)
    | succ _ => exact Nat.succ_pos _
  have test := checked h pos hu
  unfold blocked at test
  cases e : entry bits z == 1 with
  | true =>
    have one := (same ht z pos (Nat.le_trans hu (Nat.le_add_right m m))).trans
      (Nat.eq_of_beq_eq_true e)
    exact False.elim (fresh (isMark one))
  | false =>
    dsimp only at test
    rw [e] at test
    let d := proposed code z
    have check : ((1 : Nat).ble d && (d.ble m &&
        (g+1).ble (total (augmented bits z) d (z :: a)))) = true := test
    have hd : 0 < d := Nat.le_of_ble_eq_true (splitAnd check).1
    have rest := splitAnd (splitAnd check).2
    have le := Nat.le_of_ble_eq_true rest.1
    have he : ∀ y, 0 < y → y ≤ m+m → copies y (z :: a) = augmented bits z y := by
      intro y hp hy
      change (bif z == y then (copies y a).succ else copies y a) = _
      rw [same ht y hp hy]
      rfl
    have lim : ∀ x ∈ z :: a, x ≤ m := by
      intro x hx
      cases hx with
      | head => exact hu
      | tail _ hmem => exact hm x hmem
    refine ⟨d, hd, ?_⟩
    unfold reps
    rw [agrees (f := fun y => copies y (z :: a)) he hd le _ lim]
    exact Nat.le_of_ble_eq_true rest.2

""" + s[s.index("structure Ruler"):]
s=s.replace('  attained :','  maximality : Maximal g m a\n  attained :')
Path('core.lean').write_text(s)
