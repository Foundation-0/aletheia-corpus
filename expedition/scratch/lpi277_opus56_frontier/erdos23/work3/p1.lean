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
