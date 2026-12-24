namespace Erdos23E2E

/-! ## The counting definitions used in the final statements -/

/-- Unordered edges `{u, v}` (counted once, with `u < v`) whose ends lie on the same side of `S`. -/
def monoEdges (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) : Nat :=
  ((List.finRange N).map fun u =>
    (List.finRange N).countP fun v => decide (u.val < v.val) && (adj u v && (S u == S v))).sum

/-- Ordered pairs `(u, v)` that are edges with both ends on the same side of `S`. -/
def orderedMonoPairs (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) : Nat :=
  ((List.finRange N).map fun u =>
    (List.finRange N).countP fun v => adj u v && (S u == S v)).sum

/-! ## Finite integer sums over a list -/

section Sums
variable {α β : Type}

def lsum (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: l => f a + lsum l f

theorem lsum_congr (l : List α) (f g : α → Int) (h : ∀ a, a ∈ l → f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem lsum_ext (l : List α) (f g : α → Int) (h : ∀ a, f a = g a) : lsum l f = lsum l g :=
  lsum_congr l f g fun a _ => h a

theorem lsum_zero (l : List α) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; rfl

theorem lsum_add (l : List α) (f g : α → Int) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; omega

theorem lsum_mul (l : List α) (c : Int) (f : α → Int) :
    lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [lsum, ih, Int.mul_add]

theorem lsum_const (l : List α) (c : Int) : lsum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    simp only [lsum, ih, List.length_cons, Int.natCast_add, Int.add_mul]
    omega

theorem lsum_swap (l : List α) (m : List β) (f : α → β → Int) :
    lsum l (fun a => lsum m (f a)) = lsum m (fun b => lsum l (fun a => f a b)) := by
  induction l with
  | nil => simp only [lsum]; exact (lsum_zero m).symm
  | cons a l ih => simp only [lsum, ih]; rw [← lsum_add]

theorem lsum_nonneg (l : List α) (f : α → Int) (h : ∀ a, 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => simp only [lsum]; have := h a; omega

theorem lsum_le (l : List α) (f g : α → Int) (h : ∀ a, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => simp only [lsum]; have := h a; omega

theorem lsum_ge_mem (l : List α) (f : α → Int) (h : ∀ a, 0 ≤ f a) (v : α) (hv : v ∈ l) :
    f v ≤ lsum l f := by
  induction l with
  | nil => cases hv
  | cons a l ih =>
    simp only [lsum]
    have h1 := h a
    have h2 := lsum_nonneg l f h
    rcases List.mem_cons.mp hv with e | e
    · rw [e]; omega
    · have := ih e; omega

theorem lsum_append (l m : List α) (f : α → Int) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_map (l : List β) (g : β → α) (f : α → Int) :
    lsum (l.map g) f = lsum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, lsum, ih]

/-- All ordered pairs from a list. -/
def pairs (l m : List α) : List (α × α) :=
  match l with
  | [] => []
  | a :: l => m.map (fun b => (a, b)) ++ pairs l m

theorem lsum_pairs (l m : List α) (f : α × α → Int) :
    lsum (pairs l m) f = lsum l fun a => lsum m fun b => f (a, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pairs, lsum_append, lsum_map, lsum, ih]

theorem lsum_mul_lsum (l : List α) (f : α → Int) :
    lsum l (fun a => lsum l fun b => f a * f b) = lsum l f * lsum l f := by
  have h : ∀ a, lsum l (fun b => f a * f b) = lsum l f * f a := fun a => by
    rw [lsum_mul, Int.mul_comm]
  rw [lsum_ext l _ _ h, lsum_mul]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with q | q
  · exact Int.mul_nonneg q q
  · exact Int.mul_nonneg_of_nonpos_of_nonpos q q

theorem sum_countP (l : List α) (m : List β) (p : α → β → Bool) :
    (((l.map fun a => m.countP (p a)).sum : Nat) : Int)
      = lsum l fun a => lsum m fun b => if p a b then 1 else 0 := by
  have h : ∀ (m : List β) (q : β → Bool), ((m.countP q : Nat) : Int) = lsum m fun b => if q b then 1 else 0 := by
    intro m q
    induction m with
    | nil => rfl
    | cons b m ih =>
      simp only [lsum, List.countP_cons, Int.natCast_add, ih]
      cases q b <;> simp <;> omega
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, ih, h]

end Sums

/-! ## Five-fold sums and symmetrization over the 120 orderings -/

section Five
variable {α : Type}

def S5 (l : List α) (f : α → α → α → α → α → Int) : Int :=
  lsum l fun a => lsum l fun b => lsum l fun c => lsum l fun d => lsum l fun e => f a b c d e

theorem S5_add (l : List α) (f g : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b c d e + g a b c d e) = S5 l f + S5 l g := by
  simp only [S5, lsum_add]

theorem S5_mul (l : List α) (k : Int) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => k * f a b c d e) = k * S5 l f := by
  simp only [S5, lsum_mul]

theorem S5_le (l : List α) (f g : α → α → α → α → α → Int) (h : ∀ a b c d e, f a b c d e ≤ g a b c d e) :
    S5 l f ≤ S5 l g :=
  lsum_le _ _ _ fun a => lsum_le _ _ _ fun b => lsum_le _ _ _ fun c => lsum_le _ _ _ fun d =>
    lsum_le _ _ _ fun e => h a b c d e

theorem S5_const (l : List α) (k : Int) :
    S5 l (fun _ _ _ _ _ => k) = ((l.length ^ 5 : Nat) : Int) * k := by
  simp only [S5, lsum_const, Int.natCast_pow]
  grind

theorem S5_sw1 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f b a c d e) = S5 l f := by
  simp only [S5]; exact lsum_swap _ _ _

theorem S5_sw2 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a c b d e) = S5 l f := by
  simp only [S5]; exact lsum_ext _ _ _ fun _ => lsum_swap _ _ _

theorem S5_sw3 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b d c e) = S5 l f := by
  simp only [S5]; exact lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_swap _ _ _

theorem S5_sw4 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b c e d) = S5 l f := by
  simp only [S5]
  exact lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_swap _ _ _

def J2 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (f a b c e d)
def J3 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f a b d c e) (f a b e c d))
def J4 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f a c b d e) (Nat.add (f a d b c e) (f a e b c d)))
def J5 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f b a c d e) (Nat.add (f c a b d e) (Nat.add (f d a b c e) (f e a b c d))))
/-- The sum of `f` over all 120 orderings of its five arguments. -/
def Sym (f : α → α → α → α → α → Nat) : α → α → α → α → α → Nat := J5 (J4 (J3 (J2 f)))

/-- Integer-valued version of a natural-valued function of five points. -/
def toI (f : α → α → α → α → α → Nat) : α → α → α → α → α → Int := fun a b c d e => (f a b c d e : Int)

theorem S5_Sym (l : List α) (f : α → α → α → α → α → Nat) :
    S5 l (toI (Sym f)) = 120 * S5 l (toI f) := by
  have h2 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J2 f)) = 2 * S5 l (toI f) := by
    intro f
    have u : toI (J2 f) = fun a b c d e => toI f a b c d e + toI f a b c e d := by
      funext a b c d e; simp only [toI, J2, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_sw4 l (toI f)]
    omega
  have h3 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J3 f)) = 3 * S5 l (toI f) := by
    intro f
    have u : toI (J3 f) = fun a b c d e => toI f a b c d e + (toI f a b d c e + toI f a b e c d) := by
      funext a b c d e; simp only [toI, J3, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f a b d c e), S5_sw3 l (toI f)]
    omega
  have h4 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J4 f)) = 4 * S5 l (toI f) := by
    intro f
    have u : toI (J4 f) = fun a b c d e =>
        toI f a b c d e + (toI f a c b d e + (toI f a d b c e + toI f a e b c d)) := by
      funext a b c d e; simp only [toI, J4, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f a d b c e),
      S5_sw3 l (fun a b c d e => toI f a c b d e), S5_sw2 l (toI f)]
    omega
  have h5 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J5 f)) = 5 * S5 l (toI f) := by
    intro f
    have u : toI (J5 f) = fun a b c d e =>
        toI f a b c d e + (toI f b a c d e + (toI f c a b d e + (toI f d a b c e + toI f e a b c d))) := by
      funext a b c d e; simp only [toI, J5, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f d a b c e),
      S5_sw3 l (fun a b c d e => toI f c a b d e), S5_sw2 l (fun a b c d e => toI f b a c d e),
      S5_sw1 l (toI f)]
    omega
  unfold Sym
  rw [h5, h4, h3, h2]
  omega

theorem J3_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e) :
    (∀ a b c d e, J3 f a b c e d = J3 f a b c d e) ∧ (∀ a b c d e, J3 f a b d c e = J3 f a b c d e) := by
  constructor <;> intro a b c d e <;> simp only [J3, Nat.add_eq]
  · have := h a b c d e; omega
  · have := h a b e c d; omega

theorem J4_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e)
    (h' : ∀ a b c d e, f a b d c e = f a b c d e) :
    (∀ a b c d e, J4 f a b c e d = J4 f a b c d e) ∧ (∀ a b c d e, J4 f a b d c e = J4 f a b c d e) ∧
      (∀ a b c d e, J4 f a c b d e = J4 f a b c d e) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a b c d e <;> simp only [J4, Nat.add_eq]
  · have := h a b c d e; have := h a c b d e; omega
  · have := h' a b c d e; have := h a e b c d; omega
  · have := h' a d b c e; have := h' a e b c d; omega

theorem J5_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e)
    (h' : ∀ a b c d e, f a b d c e = f a b c d e) (h'' : ∀ a b c d e, f a c b d e = f a b c d e) :
    (∀ a b c d e, J5 f a b c e d = J5 f a b c d e) ∧ (∀ a b c d e, J5 f a b d c e = J5 f a b c d e) ∧
      (∀ a b c d e, J5 f a c b d e = J5 f a b c d e) ∧ (∀ a b c d e, J5 f b a c d e = J5 f a b c d e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a b c d e <;> simp only [J5, Nat.add_eq]
  · have := h a b c d e; have := h b a c d e; have := h c a b d e; omega
  · have := h' a b c d e; have := h' b a c d e; have := h e a b c d; omega
  · have := h'' a b c d e; have := h' d a b c e; have := h' e a b c d; omega
  · have := h'' c a b d e; have := h'' d a b c e; have := h'' e a b c d; omega

theorem Sym_symm (f : α → α → α → α → α → Nat) :
    (∀ a b c d e, Sym f a b c e d = Sym f a b c d e) ∧ (∀ a b c d e, Sym f a b d c e = Sym f a b c d e) ∧
      (∀ a b c d e, Sym f a c b d e = Sym f a b c d e) ∧ (∀ a b c d e, Sym f b a c d e = Sym f a b c d e) := by
  have s2 : ∀ a b c d e, J2 f a b c e d = J2 f a b c d e := fun a b c d e => Nat.add_comm _ _
  have s3 := J3_symm s2
  have s4 := J4_symm s3.1 s3.2
  exact J5_symm s4.1 s4.2.1 s4.2.2

/-- A property of five points that is invariant under adjacent swaps holds everywhere
as soon as it holds when the points are sorted by some key. -/
theorem sorted_suffices (K : α → Nat) (R : α → α → α → α → α → Prop)
    (h4 : ∀ a b c d e, R a b c d e → R a b c e d) (h3 : ∀ a b c d e, R a b c d e → R a b d c e)
    (h2 : ∀ a b c d e, R a b c d e → R a c b d e) (h1 : ∀ a b c d e, R a b c d e → R b a c d e)
    (hs : ∀ a b c d e, K b ≤ K a → K c ≤ K b → K d ≤ K c → K e ≤ K d → R a b c d e) :
    ∀ a b c d e, R a b c d e := by
  have t1 : ∀ a b c d e, K c ≤ K b → K d ≤ K c → K e ≤ K d → R a b c d e := by
    intro a b c d e i1 i2 i3
    by_cases j1 : K b ≤ K a
    · exact hs _ _ _ _ _ j1 i1 i2 i3
    · by_cases j2 : K c ≤ K a
      · exact h1 _ _ _ _ _ (hs _ _ _ _ _ (by omega) j2 i2 i3)
      · by_cases j3 : K d ≤ K a
        · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (hs _ _ _ _ _ i1 (by omega) j3 i3))
        · by_cases j4 : K e ≤ K a
          · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (h3 _ _ _ _ _ (hs _ _ _ _ _ i1 i2 (by omega) j4)))
          · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (h3 _ _ _ _ _ (h4 _ _ _ _ _ (hs _ _ _ _ _ i1 i2 i3 (by omega)))))
  have t2 : ∀ a b c d e, K d ≤ K c → K e ≤ K d → R a b c d e := by
    intro a b c d e i2 i3
    by_cases j2 : K c ≤ K b
    · exact t1 _ _ _ _ _ j2 i2 i3
    · by_cases j3 : K d ≤ K b
      · exact h2 _ _ _ _ _ (t1 _ _ _ _ _ (by omega) j3 i3)
      · by_cases j4 : K e ≤ K b
        · exact h2 _ _ _ _ _ (h3 _ _ _ _ _ (t1 _ _ _ _ _ i2 (by omega) j4))
        · exact h2 _ _ _ _ _ (h3 _ _ _ _ _ (h4 _ _ _ _ _ (t1 _ _ _ _ _ i2 i3 (by omega))))
  have t3 : ∀ a b c d e, K e ≤ K d → R a b c d e := by
    intro a b c d e i3
    by_cases j3 : K d ≤ K c
    · exact t2 _ _ _ _ _ j3 i3
    · by_cases j4 : K e ≤ K c
      · exact h3 _ _ _ _ _ (t2 _ _ _ _ _ (by omega) j4)
      · exact h3 _ _ _ _ _ (h4 _ _ _ _ _ (t2 _ _ _ _ _ i3 (by omega)))
  intro a b c d e
  by_cases j4 : K e ≤ K d
  · exact t3 _ _ _ _ _ j4
  · exact h4 _ _ _ _ _ (t3 _ _ _ _ _ (by omega))

end Five

/-! ## Packed tables and the row evaluator

Tables are single natural numbers cut into fixed-width fields, so that the kernel evaluates
every lookup with its built-in natural number arithmetic. -/

/-- Field number `k` of width `w`. -/
def fld (w T k : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul w k)) (Nat.pow 2 w)
/-- Base three code of three colours. -/
def c3 (a b c : Nat) : Nat := Nat.add a (Nat.mul 3 (Nat.add b (Nat.mul 3 c)))

/-- The tables of one certificate. Rooted values are stored with the offset `2 ^ 41`. -/
structure Tables where
  row : Nat
  col : Nat
  val : Nat
  oneIdx : Nat
  oneVal : Nat
  oneW : Nat

def OFF : Nat := 2199023255552
def rowAt (t i : Nat) (T : Tables) : Nat := fld 16 T.row (Nat.add t (Nat.mul 27 i))
def colAt (t j : Nat) (T : Tables) : Nat := fld 5 T.col (Nat.add t (Nat.mul 27 j))
/-- Three-root row: root type `t`, colour patterns `i`, `j` of the two free points, edge bit `e`. -/
def hr (T : Tables) (t i j e : Nat) : Nat :=
  fld 42 T.val (Nat.add (rowAt t i T) (Nat.add (Nat.mul 2 (colAt t j T)) e))
/-- One-root row, for two flags given by their base three codes. -/
def ho (T : Tables) (p q : Nat) : Nat :=
  fld 42 T.oneVal (Nat.add (Nat.mul T.oneW (fld 5 T.oneIdx p)) (fld 5 T.oneIdx q))

/-- The complete row at the ordered sample `(a, b, c, x, y)`, for a colouring `C`. -/
def hrow {α : Type} (T : Tables) (C : α → α → Nat) (a b c x y : α) : Nat :=
  Nat.add (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c))
      (Nat.mod (C x y) 2))
    (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)))

/-- One if the five points in this order form a closed walk along edges, else zero. -/
def walk {α : Type} (C : α → α → Nat) (a b c d e : α) : Nat :=
  Nat.mul (Nat.mod (C a b) 2) (Nat.mul (Nat.mod (C b c) 2) (Nat.mul (Nat.mod (C c d) 2)
    (Nat.mul (Nat.mod (C d e) 2) (Nat.mod (C e a) 2))))

/-! ## Exhaustive enumeration of admissible colourings, with pruning -/

def all3 (p : Nat → Bool) : Bool := and (p 0) (and (p 1) (p 2))
theorem all3_spec {p : Nat → Bool} (h : all3 p = true) {c : Nat} (hc : c ≤ 2) : p c = true := by
  simp only [all3, Bool.and_eq_true] at h
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with e | e | e <;> rw [e]
  · exact h.1
  · exact h.2.1
  · exact h.2.2
def imp (a b : Bool) : Bool := cond a b true
theorem imp_spec {a b : Bool} (h : imp a b = true) (ha : a = true) : b = true := by
  rw [ha] at h; exact h
/-- The mask bit says whether the colour triple is allowed on a triangle. -/
def ok3 (mask a b c : Nat) : Bool := Nat.beq (fld 1 mask (c3 a b c)) 1

/-- Checks `leaf` on every colouring of the ten pairs all of whose ten triangles are allowed. -/
def enum (mask : Nat) (leaf : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  all3 fun c01 => all3 fun c02 => all3 fun c12 => imp (ok3 mask c01 c02 c12) <|
  all3 fun c03 => all3 fun c13 => imp (ok3 mask c01 c03 c13) <|
  all3 fun c23 => imp (ok3 mask c02 c03 c23) <| imp (ok3 mask c12 c13 c23) <|
  all3 fun c04 => all3 fun c14 => imp (ok3 mask c01 c04 c14) <|
  all3 fun c24 => imp (ok3 mask c02 c04 c24) <| imp (ok3 mask c12 c14 c24) <|
  all3 fun c34 => imp (ok3 mask c03 c04 c34) <| imp (ok3 mask c13 c14 c34) <| imp (ok3 mask c23 c24 c34) <|
  leaf c01 c02 c03 c04 c12 c13 c14 c23 c24 c34

theorem enum_spec {mask : Nat} {leaf : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : enum mask leaf = true) {α : Type} (C : α → α → Nat) (hC : ∀ x y, C x y ≤ 2)
    (hok : ∀ x y z, ok3 mask (C x y) (C x z) (C y z) = true) (a b c d e : α) :
    leaf (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e) = true := by
  have h1 := imp_spec (all3_spec (all3_spec (all3_spec h (hC a b)) (hC a c)) (hC b c)) (hok a b c)
  have h2 := imp_spec (all3_spec (all3_spec h1 (hC a d)) (hC b d)) (hok a b d)
  have h3 := imp_spec (imp_spec (all3_spec h2 (hC c d)) (hok a c d)) (hok b c d)
  have h4 := imp_spec (all3_spec (all3_spec h3 (hC a e)) (hC b e)) (hok a b e)
  have h5 := imp_spec (imp_spec (all3_spec h4 (hC c e)) (hok a c e)) (hok b c e)
  exact imp_spec (imp_spec (imp_spec (all3_spec h5 (hC d e)) (hok a d e)) (hok b d e)) (hok c d e)

/-! Five abstract points whose mutual colours are given numbers. -/
structure Row5 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
structure Pt where
  row : Row5
  sel : Row5 → Nat
def Cpt (p q : Pt) : Nat := q.sel p.row

/-- Evaluate a five-point functional of a colouring on explicitly given colours. -/
def ev (F : (Pt → Pt → Nat) → Pt → Pt → Pt → Pt → Pt → Nat)
    (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Nat :=
  F Cpt ⟨⟨2, c01, c02, c03, c04⟩, Row5.v0⟩ ⟨⟨c01, 2, c12, c13, c14⟩, Row5.v1⟩
    ⟨⟨c02, c12, 2, c23, c24⟩, Row5.v2⟩ ⟨⟨c03, c13, c23, 2, c34⟩, Row5.v3⟩ ⟨⟨c04, c14, c24, c34, 2⟩, Row5.v4⟩

def cube (c : Nat) : Nat := Nat.mul c (Nat.mul c c)
def key (a b c d : Nat) : Nat := Nat.add (cube a) (Nat.add (cube b) (Nat.add (cube c) (cube d)))
/-- Restrict a leaf check to colourings whose points are sorted by `key`. -/
def sortedLeaf (body : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  imp (Nat.ble (key c01 c12 c13 c14) (key c01 c02 c03 c04)) <|
  imp (Nat.ble (key c02 c12 c23 c24) (key c01 c12 c13 c14)) <|
  imp (Nat.ble (key c03 c13 c23 c34) (key c02 c12 c23 c24)) <|
  imp (Nat.ble (key c04 c14 c24 c34) (key c03 c13 c23 c34)) <|
  body c01 c02 c03 c04 c12 c13 c14 c23 c24 c34

/-- The enumeration over sorted admissible colourings settles every five-tuple of points. -/
theorem pointwise {mask : Nat} {body : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : enum mask (sortedLeaf body) = true) {α : Type} (C : α → α → Nat) (hC : ∀ x y, C x y ≤ 2)
    (hsym : ∀ x y, C x y = C y x) (hdiag : ∀ x, C x x = 2)
    (hok : ∀ x y z, ok3 mask (C x y) (C x z) (C y z) = true) (P : α → α → α → α → α → Prop)
    (h4 : ∀ a b c d e, P a b c d e → P a b c e d) (h3 : ∀ a b c d e, P a b c d e → P a b d c e)
    (h2 : ∀ a b c d e, P a b c d e → P a c b d e) (h1 : ∀ a b c d e, P a b c d e → P b a c d e)
    (hP : ∀ a b c d e, body (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e)
      (C d e) = true → P a b c d e) : ∀ a b c d e, P a b c d e := by
  intro a b c d e
  let K : α → Nat := fun x => cube (C x a) + cube (C x b) + cube (C x c) + cube (C x d) + cube (C x e)
  let R : α → α → α → α → α → Prop := fun a b c d e =>
    (∀ x, K x = cube (C x a) + cube (C x b) + cube (C x c) + cube (C x d) + cube (C x e)) → P a b c d e
  have key : ∀ a b c d e, R a b c d e := by
    apply sorted_suffices K R
    · intro a b c d e r k; exact h4 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h3 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h2 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h1 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e i1 i2 i3 i4 k
      apply hP
      have q := enum_spec h C hC hok a b c d e
      rw [k a, k b, hdiag, hdiag, hsym b a] at i1
      rw [k b, k c, hdiag, hdiag, hsym b a, hsym c a, hsym c b] at i2
      rw [k c, k d, hdiag, hdiag, hsym c a, hsym c b, hsym d a, hsym d b, hsym d c] at i3
      rw [k d, k e, hdiag, hdiag, hsym d a, hsym d b, hsym d c, hsym e a, hsym e b, hsym e c, hsym e d] at i4
      refine imp_spec (imp_spec (imp_spec (imp_spec q ?_) ?_) ?_) ?_ <;>
        (apply Nat.ble_eq.mpr; simp only [Erdos23E2E.key, Nat.add_eq]; omega)
  exact key a b c d e fun x => rfl

theorem ev_Sym_hrow (T : Tables) {α : Type} (C : α → α → Nat) (hsym : ∀ x y, C x y = C y x) (a b c d e : α) :
    ev (fun C => Sym (hrow T C)) (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e)
      = Sym (hrow T C) a b c d e := by
  have h : ∀ q10 q20 q30 q40 q21 q31 q41 q32 q42 q43, q10 = C b a → q20 = C c a → q30 = C d a → q40 = C e a →
      q21 = C c b → q31 = C d b → q41 = C e b → q32 = C d c → q42 = C e c → q43 = C e d →
      Sym (hrow T Cpt) ⟨⟨2, C a b, C a c, C a d, C a e⟩, Row5.v0⟩ ⟨⟨q10, 2, C b c, C b d, C b e⟩, Row5.v1⟩
        ⟨⟨q20, q21, 2, C c d, C c e⟩, Row5.v2⟩ ⟨⟨q30, q31, q32, 2, C d e⟩, Row5.v3⟩
        ⟨⟨q40, q41, q42, q43, 2⟩, Row5.v4⟩ = Sym (hrow T C) a b c d e := by
    intros; subst_vars; rfl
  exact h _ _ _ _ _ _ _ _ _ _ (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _)
    (hsym _ _) (hsym _ _) (hsym _ _)

theorem ev_Sym_walk {α : Type} (C : α → α → Nat) (hsym : ∀ x y, C x y = C y x) (a b c d e : α) :
    ev (fun C => Sym (walk C)) (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e)
      = Sym (walk C) a b c d e := by
  have h : ∀ q10 q20 q30 q40 q21 q31 q41 q32 q42 q43, q10 = C b a → q20 = C c a → q30 = C d a → q40 = C e a →
      q21 = C c b → q31 = C d b → q41 = C e b → q32 = C d c → q42 = C e c → q43 = C e d →
      Sym (walk Cpt) ⟨⟨2, C a b, C a c, C a d, C a e⟩, Row5.v0⟩ ⟨⟨q10, 2, C b c, C b d, C b e⟩, Row5.v1⟩
        ⟨⟨q20, q21, 2, C c d, C c e⟩, Row5.v2⟩ ⟨⟨q30, q31, q32, 2, C d e⟩, Row5.v3⟩
        ⟨⟨q40, q41, q42, q43, 2⟩, Row5.v4⟩ = Sym (walk C) a b c d e := by
    intros; subst_vars; rfl
  exact h _ _ _ _ _ _ _ _ _ _ (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _)
    (hsym _ _) (hsym _ _) (hsym _ _)

/-! ## Checked certificate blocks -/

/-- One root type: its code, the start of its table, its table width, the scale `c`, a weighted
Gram list `(D, b, L)` (fields of `L` have width `b` and offset `2 ^ (b - 1)`) and its rooted cuts
`(weight, states)`, where states 0, 1, 2 mean side probabilities 0, 1/2, 1. -/
structure Blk where
  t : Nat
  base : Nat
  w : Nat
  c : Nat
  gram : List (Nat × Nat × Nat)
  cuts : List (Nat × Nat)

/-- Four times the probability that independent points in states `a`, `b` are on the same side. -/
def qn (a b : Nat) : Nat := Nat.add (Nat.mul a b) (Nat.mul (Nat.sub 2 a) (Nat.sub 2 b))
def st (s i : Nat) : Nat := fld 2 s i
def cutK (cuts : List (Nat × Nat)) (i j : Nat) : Nat :=
  match cuts with
  | [] => 0
  | (lam, s) :: r => Nat.add (Nat.mul lam (qn (st s i) (st s j))) (cutK r i j)
def lamSum (cuts : List (Nat × Nat)) : Nat :=
  match cuts with
  | [] => 0
  | (lam, _) :: r => Nat.add lam (lamSum r)
def off (b : Nat) : Nat := Nat.pow 2 (Nat.pred b)
def gX (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r => Nat.add (Nat.mul D (Nat.mul (off b) (Nat.add (fld b L i) (fld b L j)))) (gX r i j)
def gY (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    Nat.add (Nat.mul D (Nat.add (Nat.mul (fld b L i) (fld b L j)) (Nat.mul (off b) (off b)))) (gY r i j)
/-- The Gram form `Σ D (L_i - o) (L_j - o)`. -/
def gP (G : List (Nat × Nat × Nat)) (i j : Nat) : Int :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    (D : Int) * (((fld b L i : Nat) - (off b : Nat) : Int) * ((fld b L j : Nat) - (off b : Nat) : Int)) + gP r i j

theorem gP_eq (G : List (Nat × Nat × Nat)) (i j : Nat) : gP G i j = (gY G i j : Int) - (gX G i j : Int) := by
  induction G with
  | nil => rfl
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, gX, gY, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul, ih]
    grind

theorem gP_sum {β : Type} (G : List (Nat × Nat × Nat)) (l : List β) (ι : β → Nat) :
    0 ≤ lsum l fun x => lsum l fun y => gP G (ι x) (ι y) := by
  induction G with
  | nil => simp only [gP, lsum_zero]; exact Int.le_refl 0
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, lsum_add, lsum_mul]
    have sq := lsum_mul_lsum l fun x => ((fld b L (ι x) : Nat) - (off b : Nat) : Int)
    simp only [lsum_mul] at sq
    rw [sq]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (sq_nonneg _)) ih

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => and (p n) (allB n p)
theorem allB_spec {n : Nat} {p : Nat → Bool} (h : allB n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allB, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.1
    · exact ih h.2 i (by omega)

/-- `c * (v - OFF + 8 * lam) = gP G i j`, written in natural numbers. -/
def gramOk (c lam v : Nat) (G : List (Nat × Nat × Nat)) (i j : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.mul c (Nat.add v (Nat.mul 8 lam))) (gX G i j)) (Nat.add (Nat.mul c OFF) (gY G i j))

theorem gramOk_spec {c lam v : Nat} {G : List (Nat × Nat × Nat)} {i j : Nat} (h : gramOk c lam v G i j = true) :
    (c : Int) * ((v : Int) - OFF + 8 * lam) = gP G i j := by
  unfold gramOk at h
  generalize OFF = o at h ⊢
  have h1 := Nat.eq_of_beq_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h1
  have h2 : ((c * (v + 8 * lam) + gX G i j : Nat) : Int) = ((c * o + gY G i j : Nat) : Int) := by rw [h1]
  simp only [Int.natCast_add, Int.natCast_mul] at h2
  rw [gP_eq]
  grind

/-- Everything that is checked about a root type. -/
def blkOk (T : Tables) (kap : Nat) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <|
  and (allB 27 fun i => and (Nat.blt (colAt B.t i T) B.w)
    (Nat.beq (rowAt B.t i T) (Nat.add B.base (Nat.mul 2 (Nat.mul B.w (colAt B.t i T)))))) <|
  and (allB B.w fun i => (B.cuts.all fun s => Nat.ble (st s.2 i) 2)) <|
  allB B.w fun i => allB B.w fun j =>
    and (gramOk B.c (lamSum B.cuts) (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))) B.gram i j)
      (Nat.beq (fld 42 T.val (Nat.succ (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))))
        (Nat.add (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j))))
          (Nat.mul kap (cutK B.cuts i j))))

theorem blk_value {T : Tables} {kap : Nat} {B : Blk} (h : blkOk T kap B = true) {i j e : Nat}
    (hi : i < 27) (hj : j < 27) (he : e ≤ 1) :
    ∃ v : Int, (B.c : Int) * v = gP B.gram (colAt B.t i T) (colAt B.t j T) ∧
      (hr T B.t i j e : Int) - OFF
        = v - 8 * lamSum B.cuts + e * (kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) : Nat) := by
  simp only [blkOk, Bool.and_eq_true] at h
  obtain ⟨_, h1, _, h3⟩ := h
  have a1 := allB_spec h1 i hi
  have a2 := allB_spec h1 j hj
  simp only [Bool.and_eq_true] at a1 a2
  have b1 : colAt B.t i T < B.w := Nat.le_of_ble_eq_true a1.1
  have b2 : colAt B.t j T < B.w := Nat.le_of_ble_eq_true a2.1
  have b3 := Nat.eq_of_beq_eq_true a1.2
  have c1 := allB_spec (allB_spec h3 _ b1) _ b2
  simp only [Bool.and_eq_true] at c1
  have d1 := gramOk_spec c1.1
  have d2 := Nat.eq_of_beq_eq_true c1.2
  refine ⟨_, d1, ?_⟩
  unfold hr
  rw [b3]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one] at d2 ⊢
  have e01 : e = 0 ∨ e = 1 := by omega
  rcases e01 with e0 | e0
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 0)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) := by omega
    rw [this]; simp
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 1)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) + 1 := by omega
    rw [this, d2]
    generalize kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) = z
    simp only [Int.natCast_add]
    omega

section Blocks
variable {α : Type}

/-- The hypothesis delivered by the rounding argument: every assignment of states has large cost. -/
def Costly (l : List α) (C : α → α → Nat) (kap : Nat) : Prop :=
  ∀ s : α → Nat, (∀ x, s x ≤ 2) →
    8 * ((l.length : Int) * l.length) + 1 ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * qn (s x) (s y) : Nat) : Int)

theorem cuts_sum {l : List α} {C : α → α → Nat} {kap : Nat} (H : Costly l C kap) (ι : α → Nat)
    (cuts : List (Nat × Nat)) (h : ∀ p, p ∈ cuts → ∀ x, st p.2 (ι x) ≤ 2) :
    (lamSum cuts : Int) * (8 * ((l.length : Int) * l.length) + 1) ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * cutK cuts (ι x) (ι y) : Nat) : Int) := by
  induction cuts with
  | nil => simp [cutK, lamSum, lsum_zero]
  | cons p r ih =>
    obtain ⟨lam, s⟩ := p
    have h1 := H (fun x => st s (ι x)) (h (lam, s) (by simp))
    have h2 := ih fun p hp => h p (by simp [hp])
    have h3 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg lam)
    have e : (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK ((lam, s) :: r) (ι x) (ι y) : Nat) : Int))
        = lam * (lsum l fun x => lsum l fun y => ((C x y % 2 * qn (st s (ι x)) (st s (ι y)) : Nat) : Int))
          + lsum l fun x => lsum l fun y => ((C x y % 2 * cutK r (ι x) (ι y) : Nat) : Int) := by
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro x
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro y
      simp only [cutK, Nat.add_eq, Nat.mul_eq, Int.natCast_mul, Int.natCast_add]
      grind
    rw [e]
    simp only [lamSum, Nat.add_eq, Int.natCast_add, Int.add_mul, Int.mul_add] at *
    have e2 : ∀ X : Int, (kap : Int) * (lam * X) = lam * (kap * X) := fun X => by grind
    rw [e2]
    omega

theorem c3_lt {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) : c3 a b c < 27 := by
  simp only [c3, Nat.add_eq, Nat.mul_eq]; omega

/-- The rooted part of the row, summed over the two free points, is at least the cut weight. -/
theorem rooted_sum {T : Tables} {kap : Nat} {B : Blk} (hB : blkOk T kap B = true)
    {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2) (H : Costly l C kap) (a b c : α) :
    (lamSum B.cuts : Int) ≤ lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  let ι : α → Nat := fun x => colAt B.t (c3 (C x a) (C x b) (C x c)) T
  have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
  have hb := hB
  simp only [blkOk, Bool.and_eq_true] at hb
  obtain ⟨hc, h1, h2, _⟩ := hb
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  have hι : ∀ x, ι x < B.w := fun x => by
    have := allB_spec h1 _ (hlt x)
    simp only [Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true this.1
  have hs : ∀ p, p ∈ B.cuts → ∀ x, st p.2 (ι x) ≤ 2 := fun p hp x =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp (allB_spec h2 _ (hι x)) p hp)
  have hcut := cuts_sum H ι B.cuts hs
  let V : α → α → Int := fun x y =>
    (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF
      + 8 * lamSum B.cuts - kap * ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int)
  have hV : ∀ x y, (B.c : Int) * V x y = gP B.gram (ι x) (ι y) := by
    intro x y
    obtain ⟨v, v1, v2⟩ := blk_value hB (e := Nat.mod (C x y) 2) (hlt x) (hlt y)
      (by have := Nat.mod_lt (C x y) (show 0 < 2 by omega); show C x y % 2 ≤ 1; omega)
    have : V x y = v := by
      show (_ : Int) - OFF + 8 * lamSum B.cuts - _ = v
      rw [v2]
      have : (Nat.mod (C x y) 2) = C x y % 2 := rfl
      rw [this]
      simp only [Int.natCast_mul]
      grind
    rw [this]; exact v1
  have hpos : 0 ≤ lsum l fun x => lsum l fun y => V x y := by
    have h3 : 0 ≤ (B.c : Int) * lsum l fun x => lsum l fun y => V x y := by
      rw [← lsum_mul, lsum_ext l _ (fun x => lsum l fun y => gP B.gram (ι x) (ι y)) fun x => by
        rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
      exact gP_sum _ _ _
    exact Int.nonneg_of_mul_nonneg_right h3 hc0
  have e : (lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF)
      = (lsum l fun x => lsum l fun y => V x y)
        + (kap * (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int))
          + (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))) := by
    rw [← lsum_const l ((l.length : Int) * (-(8 * lamSum B.cuts))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro x
    rw [← lsum_const l (-(8 * (lamSum B.cuts : Int))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro y
    show _ = (_ : Int) - OFF + 8 * lamSum B.cuts - _ + _
    omega
  rw [e]
  have e2 : (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))
      = -(lamSum B.cuts * (8 * ((l.length : Int) * l.length))) := by grind
  rw [e2]
  rw [Int.mul_add, Int.mul_one] at hcut
  omega

/-- Root types without a block must have constant rows. -/
def restOk (T : Tables) (blocks : List Blk) : Bool :=
  and (and (Nat.beq (fld 42 T.val 0) OFF) (Nat.beq (fld 42 T.val 1) OFF)) <|
  allB 27 fun t => or (blocks.any fun B => Nat.beq B.t t)
    (allB 27 fun i => and (Nat.beq (rowAt t i T) 0) (Nat.beq (colAt t i T) 0))

theorem rooted_nonneg {T : Tables} {kap : Nat} {blocks : List Blk} (hB : ∀ B, B ∈ blocks → blkOk T kap B = true)
    (hr0 : restOk T blocks = true) {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2)
    (H : Costly l C kap) (a b c : α) :
    0 ≤ lsum l fun x => lsum l fun y => (hr T (c3 (C a b) (C a c) (C b c))
      (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  simp only [restOk, Bool.and_eq_true] at hr0
  obtain ⟨⟨z0, z1⟩, h1⟩ := hr0
  have h2 := allB_spec h1 _ (c3_lt (hC a b) (hC a c) (hC b c))
  rcases (Bool.or_eq_true _ _).mp h2 with h3 | h3
  · obtain ⟨B, m1, m2⟩ := List.any_eq_true.mp h3
    have m3 := Nat.eq_of_beq_eq_true m2
    have := rooted_sum (hB B m1) hC H a b c
    rw [m3] at this
    omega
  · have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
    apply Int.le_of_eq
    symm
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro x
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro y
    have k1 := allB_spec h3 _ (hlt x)
    have k2 := allB_spec h3 _ (hlt y)
    simp only [Bool.and_eq_true] at k1 k2
    unfold hr
    rw [Nat.eq_of_beq_eq_true k1.1, Nat.eq_of_beq_eq_true k2.2]
    have : (Nat.mod (C x y) 2) = 0 ∨ (Nat.mod (C x y) 2) = 1 := by
      show C x y % 2 = 0 ∨ C x y % 2 = 1
      omega
    rcases this with e | e <;> rw [e]
    · show ((fld 42 T.val 0 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z0]; omega
    · show ((fld 42 T.val 1 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z1]; omega

/-- The one-root block. -/
def oneOk (T : Tables) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <| and (Nat.beq B.w T.oneW) <|
  and (allB 27 fun i => Nat.blt (fld 5 T.oneIdx i) B.w) <|
  allB B.w fun i => allB B.w fun j =>
    gramOk B.c 0 (fld 42 T.oneVal (Nat.add (Nat.mul B.w i) j)) B.gram i j

theorem one_nonneg {T : Tables} {B : Blk} (hB : oneOk T B = true) {l : List α} {C : α → α → Nat}
    (hC : ∀ x y, C x y ≤ 2) (a : α) :
    0 ≤ lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF := by
  simp only [oneOk, Bool.and_eq_true] at hB
  obtain ⟨hc, hw, h1, h2⟩ := hB
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  let ι : α × α → Nat := fun p => fld 5 T.oneIdx (c3 (C a p.1) (C a p.2) (C p.1 p.2))
  have hι : ∀ p, ι p < B.w := fun p =>
    Nat.le_of_ble_eq_true (allB_spec h1 _ (c3_lt (hC _ _) (hC _ _) (hC _ _)))
  let V : α × α → α × α → Int := fun p q =>
    (ho T (c3 (C a p.1) (C a p.2) (C p.1 p.2)) (c3 (C a q.1) (C a q.2) (C q.1 q.2)) : Int) - OFF
  have hV : ∀ p q, (B.c : Int) * V p q = gP B.gram (ι p) (ι q) := by
    intro p q
    have k := gramOk_spec (allB_spec (allB_spec h2 _ (hι p)) _ (hι q))
    rw [← k]
    show (B.c : Int) * ((ho T _ _ : Int) - OFF) = _
    unfold ho
    rw [← Nat.eq_of_beq_eq_true hw]
    simp [ι]
  have e : (lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF)
      = lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [lsum_pairs]
    apply lsum_ext; intro b
    apply lsum_ext; intro c
    rw [lsum_pairs]
  rw [e]
  have h3 : 0 ≤ (B.c : Int) * lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [← lsum_mul, lsum_ext _ _ (fun x => lsum (pairs l l) fun y => gP B.gram (ι x) (ι y)) fun x => by
      rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
    exact gP_sum _ _ _
  exact Int.nonneg_of_mul_nonneg_right h3 hc0

end Blocks
end Erdos23E2E
