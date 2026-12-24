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
    rw [lsum_mul_lsum l fun x => ((fld b L (ι x) : Nat) - (off b : Nat) : Int)]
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
  have h1 := Nat.eq_of_beq_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h1
  have h2 : ((c * (v + 8 * lam) + gX G i j : Nat) : Int) = ((c * OFF + gY G i j : Nat) : Int) := by rw [h1]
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

/-! ## Certificate data for Theorem A -/

def blkA000 : Blk := ⟨0, 2, 21, 0xe0aa9104ef8a3f60902260a4d09fb65340ed900955f5c4bdbcdc1c33d11e9c9f450ee1c97f4e8c5bd1dfe57740bd163522ab908dacf6e51e105f3774ff3d2662e003ef9ec9d2f9c5872c1b8710e2710ac8982898110502f4204cc815e5801d280930976d64fabd61aec3bc0c2d6df3af72e0b861fa80124ac5671c118c9ba75047e5525f99e76a0365d7db962b22042d3d7e837680361cb716c823629f930166780c16563327a44fce949a2db5d8e5328bd5f205006f12792f43c867d7649df31271c8d71331e498ab68ba71b773c935c1ce9ede8f7c74a12ff8f95fb94868ba4f537eb533825a55e3334e7baac4ecf258775ec652ebb7567b7d24a41f71d302a923c60023c9c55119a689deb02717b35a1aa56ab5f88d7e68fb0ddfa225b6da388724598c15e0259b7eb7acb16a2ebf9e328cd3ef3b9e19534cc9c580b0db4fe6412c2805a0b315fe52f4db6716992348d5c2f404aa4498ed05a67cf2d010f4531ba01a9f,
   [(0xeb82342239c5683f7c5c0b2850525c702151ae1fccbe3db9ca8aa2b1437047ef0fb5bfd53e3e6c0c173ad18a8f7cc24b9dddd97eb95add27f9cd0319878cff94cbfa3e0c5b76a7086a5ab659eb83454dde5479ebda6ed3ffd52f9dda4dcbdb2ce35f3024cd964d5f489b7693fd9ade0d0cacf8170a089c58dcb4dd6787a363d6a9dbcc4729c13d2ff68d11033f1c1871e9c17e3397189a185a5ef0018d4b1b26741b58a1a4370856a748233a9f9fe64ccbca0841be1d6d4a6535c1fa97a93123f0e44b74f5a596738faa81b37abf02178e4947ab3ab022cda7c485855d11469f36071b9f525f7647e998fe2f6bf417747e9457aafb33245e8cae02eb16b44425d4b7f4eb4197fb63ea11c9344f873f67c5b4c0de13e2edb94c47304fe1e7972b48f54ab7de8b966df489eca3f49abc1fa575287a20e3d1faf336101557a7a56d966483a546115b106412f90955139213c4138467f25231e4f78feb3f37495f6b301bc2b6, 21, 0x1000003e4895e2156e0a057885567ea95c14099faa510cb4bc42ab3f5499faa4b9759b828133f54a21968cfd525cbacc432d172eb32ebe8),
    (0x4fec22e79c5e0e9cce941c197bb1c771d8a0b22117712cd653867fa3f6cf4c2d234507d112fda91e7515cada268514966dfe8298ff066847a112c00cd175d437fe9312f543b7243fd1683bb7d2af8c38bde0d161edee45a3fe36d5421c9c11c99f742cc7737b4bd11578029aa6369a748a4c042f45116c89db20fdf37863e51dc6ec55e6edb282bdbd4b6ca6f36cbb187b60b3c3996cba2866d0d1d13019ae70950a80475c717352c34ac0a63f2e43d9fa9c40bff6a8968c55406fb3d5845cdf462f9e2d3319bfd6f67d474da24cf33b7f37d16fc05c5aeada139fd0f00967a498056168935c94b8a37d4d8da9270b2ea33933d5dfae022ded6081205ab672e496aad98a158fbd84b9def4efae40e4b6f6e8739816d8a275122086f282a1439f9aa2e743fd10eadf7c552d0e1bf42e99a1f28f0dea83d1d30f7f57b909be8e3f472b856317e335b2589def671ba974e8aca844242feb4d53f206b046ae4a3a, 43, 0x400000000007e6fa650b5d2688ef2c28ddef7b637ff3c6f74567c3a8b817dcc5d0922899825a8bee148e0341cfd9f652c78dee8acf8751702fb98b8ceb046c8ef28ec67159d7849144cc12d45f70a4701a0e7ecfb29619d608d91de51d8ce2b3aeecb90f71873792dfa576bc0000000000),
    (0x98579809b1cfce4fa7fc9e293a9493eff657daa791088b095f9106a1d12fb0cb2f7b343255cc41c6c636bfa449faa9848b78cbead07b63db4d0bc3759b52e15301b96f7cae2bbd3500a5eac029aecd38db9d3a0f7baa89b9b927c03ebdb20d8a0568fc7ecf510ff3a710f39004b7039d83ad008454960931bd8d1d3a95b5c961da7bc9389f0c676b82e2fd67d3d73ed633ea22273f08d9809ce19fa7b46ac0d1d913ea4e3021ce2a1961c7bbe0467f17644655c6d8a28308e22124274bafa7fe03dd5ba975538dc8cedb195e8d8ed6915bf43af670c2b2e516727417a598241274ee5f2dd5ca11193d1b4a12c48fa73187c7186d948a4ddff77483d2c3bf3683a5a34833fe88e158c2ea9c7da08cf99dd9e1c4bfe38ce9764c4d4ad4def9a6cd3e88cac97b978c5cb5051157cf278cff6ded1ca4811e5f5a14dbb415e422244dfb961c4c23d6473f928c2b5aee1b5f6d45df16c22fd4175cbd0, 63, 0x4000000000000000a0e9bdaf11bf27ba98c97572ee5cb18d2407587452a37ee3172902ffa48e281dac004919fa3e4c91a39409ac8c71b11a706770225738483fab9147e0fbd73062e5205ff491c503b58009233f47c991312db128f041057372c929ebab022e68d1ca04d64638d88d3833b8112b9c241fd5c8a3f07deb982625b6251e0820ae6e59253d756045cd6217ab38452037760000000000000004000000000000000),
    (0x257f55566be2c6719491bf8b7b7324dc44792a064e2f00d77b4a1aa989be4bec6dc743803591d03b54071be9016eaf49753c3a431a9c30022a6073707e16050f1ff9dab87aa382f54bb5a48d68ea0bdeab38de95f2a165f80445da38fc4992ad703bca5218a3f41653d5698e04f43c4f3c6f9b41f56d6bd56c24952a08c7ace2c94ae2a875296fdac4be9c576869a32dec69fb47cf34625ba1f309f9cd92df0e4e62a6d5e645fd106ac775579cb32f02eb0efe3683f44b76f20c615720ff1d66497b9778910a096fb3c6beda79dcb417626505c415bbae294363004b44cf47c53527719bb15483c3fd65075d724ec7d7771daff2d30153238caedec9dc290b1075a120886f62edfbd86c03221b33c1b5753be2ccdba3a83adee79005f16bd294ca4c7778233b5e4941976c38e39c6049a23aa54b12965244eb4449ee41af3d1fcf8164a8a1828743b4c7751e9058b1a3245251a74c, 83, 0x4000000000000000000007d5261d1de232a3fbd60d03dccf94e844edd76edb9fb4b0c3d77209d58316fccb2fe86935efd7f2660adf95bd0e941c9636dd2aeecc2b54902e99b0c265878115dc3e41147d925820c484b24c99d6239e7d8206d1569f5236272b50b03c496f4547ea3a2939584da0ed1f94a5c8da463e21305f77f617f07a6a049b548be96b7123d802b9ed770378bd949af25572a7dffdcb16563e53ba121ff9b33d0987293eb83b71e9405f7b7a6d85ce91cf8272e900000000000000000000200000000000000000000400000000000000000000),
    (0xa14fd402ea94cca7c816630745ca14ddcf1a21ac0869147c861cba8080c5e627471f0346088aaa5e49d43f094612ef4e96bdb86b12a10a2c9b4f4f9f5c4ea51debdff5a5ba23a7d6cc831214d20ea228e43e0656f647fe1c6b673e337c0b97988748ae1849d6f9446d37063f5767134088927831978c913766c1958a7fd0901f9a618262c5acaef536194737badec14edbe9ee528a48ae7e4d0fc9ed017664dfb08f7a02a3eaaf1b10c25a744a08528ef2cebf675d8992dbdaabc64f505c49c088d108bb7f058019e47b94302a56bb9ce271dd968e3e245e88845e9fddf145e0e98764e2e1376cb19fb4c7d3fbc2f73f9f4e96dc998fe2d48cd18d159dd07c9b8473be7501519df99af58df49b832c35bc414a2589d9c0939f3e43938839089246d62d54925170adacf97e63a8efbaaecc141b60106bee627a6dc0de790fad89750795e1c13938f1f092f2c85de74, 107, 0x40000000000000000000000000097e57c80a9f873f0d724d752554a969cd9df68f18303c58463cc199afd2d78862a18c79c213c81eebcbef223ba9dfe5b24c50195216906a3d455a2c6118eaa1fdbcbfb501f2e55e7847afc70bd73a370d10c5150b05849be5dbdb6e1909cec89b379b867412958bd3113a05989f85d0649c98ed5a0a349a74db8f44c9f286526fca84fc2d559769e57adc4df1a61352391c9113c1c34c5d524b96fe20f7812904452360aede4b40a9a7a43b048f9551a9f66d64d57104b2820d4835c12717044a24b505b7323d426d7a5f6f50e3ca868cb217eb0c28b80000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000),
    (0x708c7a8ff37c50d652b331231b117a2c115639d524e37626ef49165f7841219bf3b9f3c05c9ab6dbead1629520e48afea21d1b6164a306c4c7e55711438a7c97fa311e3c8358296748d06b651b356b183158ec2de3499c7d481b2db62cdede0b205fdb1d3af936f087f2a296414e177323bac80cab78d1480199454b308ff6d6335d0ecc16bcdb9d55da4d7864075a1978a77cd48636bce49bab2aa84e1151a60da210b23080cb0f5026f4bf4ec66e39a84aaf3bed29ff2a76c56632a0046e1de5613faa97cf54e3b087b56d9d4886f253f6dc99173782706095a6228e1bbe58e07c17295e575d7c995d94a51dba53f4a76173a4ffc1bbe12a08a2c175686e0193fa0244b8049ff7635e4f84f5056bfa5ebebc71c586ec1eba7767e25028bd80e3e1a3ed63731def89ce31f1d3987b2989450217e3682bc2a0f7d7a9020e49684069206d9f59fa36b50, 127, 0x40000000000000000000000000000000b434b92b8963926ff24fc0596230a80a96757d3a0603b88745fc6969bc8f549600b61e2f634bce34a3c3da845c81e4f1e34d901a325a58ec96a3736d48527c183da661a8edc90e0af69cc40e1b6a63c9b5455f713a0047d4a38922281b868ab9dcb245ea2886d4e78510fcba6025ad46a51a7a4ba2fb28d17d61f5ee0823b8467c932cb1a1915fd976a2a96742b2d67cd76707b6fcc6f7d0c1c3b8fba582933590d54ff3f2d7ab8e86e1bd0cd86f627d3052b88d1a7a9ad692ea2817d22047a8fa05b40cf111fcd97c7b31b67b6ac9d68b62bf26087fea24b66291cbf3b22d67ba3bd931d1d25dc2c37a45bee04cc00000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000),
    (0x34a8b817dbf1bc653206fce19f1b2c29f4c27d34c597fbd7a2884c1db431a03adf14f65701845e3777efd649b97f46f75f697dbbb95b51ddd2f3c5ddc8a26221ba89c3de076dbc0c1e803e523df39d1b1b7d4ed40cdd125af502e940c198da15bbb991e5eb6bdccf18ae361512ad5902f0997300ecd16c5d3fa354b21a774cbf81c62023d854485b0822844ff817ef82084909d29b368deaf8eeec22a24bcd36b0d92b986fd1c54ca994e8426e197b82558247d6d1de39bef1a84fab8eda27612907f333587d5860e10d417437056c8142cf30ee5d73cd891f9e073dc872a7c208a2b0d4d766e7276b51461675c99559b4c6302469dcb4ca5fc27b31d62b1a4b996e434a09ca1be92761ac35ecb828426599114d9a2ea02e1e645b27171d9fee69d57b797279930762a0bfea30d0d8877ade338a1c311cff7c92763b6a6a463099f5a9e018, 146, 0x2000000000000000000000000000000000000995161c6e7800ca501dc99edaf6433a1e52e9d698489f27d61b3ff55df245d840729cc2209ab2934f50c4516b6dc69994fc2f00ee092f54d994a8f75c91b9ce30d67a622095dafa4a8634fb8b2327e57a58d936c6d2b35eff065dcd957f34f9f0d97be395a16580eca4c0a4438f94f7ea93ae13c7a70a446fde82ef94bdbabd65675c6cae575680673446fb2050ddc2f04a45c44ebb19f28c617cef0e294cde6360156395f6f6af0844f67862a9d7702f4ec4c2170943628a09c0d13fe3b036e4d6d8fe18679d1871dc74a601ad0d1efbc0e711e9364dd1691d92958f2982ca82d53a464f7f86fbd0619f84fe237648449cd3d0af4526800127ff666484a48e800000000000000000000000000000000000200000000000000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000000000),
    (0x2d63cbdc05438b0acc34af4454b388a73c46c3f54f2d7679e870125e84d73f3e23688cf3eed94b0f74dde80c32463b252f02f7ea6e63c2ca3ec14b38ad80a86d23f91917a8af656aa093d24865922a2a3b4e5e2eff342e772055a9c2e51f287b0b1298aa339f553cab860326558f7fb7b49638cda73c3444b482eacb475c723ff0209e476404d418ac9597c4b828afaa92d28d40ca71d02c0c4d3dab03a7b026a1802fe2b574967f4bfc2734cac8b66228263fe8aa4b904197ee8b83e2e055773ed6917109c9576baa8e5ce9300d0e7149ec7d2402b0a2010aa603be3fc1dcf19635cb64bbe14ebbd1276b2d5f77a881cb59a82173d250c7973ed8ecd163c2ef4627c1e4634c602fbd6d3ca42d7aa4c5a3a5c0e66d215c253719e54bdedd61b497148a9b2bc486da9df87a9967e886ca0d5c4c78b310f5f93b6d1fa3dbf18e90bbf65182742bcf3cce95d5f97821aa30, 101, 0x1000000000000000000000000075b74fd910f3f9c7be1b6b216baaffcac002514132ea957a245eb393fa7b8498891e5fbc22b6eabff2b00094504cbaa55e89120e5a00c395bbe4363e4a56a53d6727f4f70931123cbf78456c83968030e56ef90d8f9295a9521c0e2881ed327743cb19f3d4c0438072e1dae20c97cd1b7f45bd0a08d9890c34294f062a84ede85046cc4861a14a78315426da5d9aabe13f62a5237d2ef4ddf7a9de3430108987294794dcc00000000000000000000000020000000000000000000000001000000000000000000000000080000000000000000000000004000000000000000000000000200000000000000000000000010000000000000000000000000),
    (0x4983ea7a5dbe97d7213fa767be4a031e4e0a1be8953d0b6f858f790ed129e5b76a50a416a7ef9337aeaa74ea46a16f2e82f91e50311a2a0e788073ca155246b1b4fb272fc27c35e6a3daa077fce7de294b0437b2ef9f93a6fab05fdcca08e2c66cba2c91211bc6fcb813b911e0f443804e1bf5348f7708f31fa2f2c92210c27f68ceb8817ab035ee318f00cc9316da235a11a1b880f929b458fb675cf6d15f57e9d79246be234c9e0066f43e3666b61efd6594da0524032c8934646c4e5ff074f9386abdf6ce35f7d6282d92f6f131005a6ad22c6f2587e26e7da0cbc617842475a8d57335459b932152dfbb7feaffefeb57d815e80bdf2de69e3c7ca827cec7eac41c124b1d007c5bb8f362256cec908c4e24c951b4c5fc9ccd1f3bee6c37372ab95133641119545431d4ada3ab6516d9197351df4595e8407ca7bee59e768c6f9c20cf864bff049fd3f8, 120, 0x800000000000000000000000000000811cb09ce4e89c7cdc6b5d20022680454c97de134d07b7f0be3fee6d5e223ded32e48e52d7bf7e59ee61f8c5f3454c97de134d07b7f0be3fee6d5e2272129198b6c49eb700acb109d27a153ded32e48e52d7bf7e59ee61f8c5f372129198b6c49eb700acb109d27a15383296e4cca3997adac99f33e0b290b2ed35dbf6807766a75d15e0ca37c3dc24c7ce0e82a5d84c34365307a211dc24c7ce0e82a5d84c34365307a211e4602c723e5ac188532de8026faf19800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000),
    (0x324a04d2e72ff81596011d997b58f803d458a4b3aebf59c23b92f8936a26b44b3bf4ea58c165a6c72b4f8432dda3f93d03361acd42c1952509f9a13178199d0f45f663414f72ae2e3f33ebf2c071e5f10df6f96f610f5eb5ecff91338356bb309009ef7f7d15cafc868c77273c97800e60d1425694579e79a48fe737bfb0adde303a0b0e41c69d6a6313a72af1bf2687753ceaebb964ef657972c6674899bf0e5e591810bef672e6d7ebe155b1237fdc11340440d15833ef50c46209bf1405cd7a3812e7efea4b8d0e5c662efcb8f3c65b73d1afc56b6d2804caf6775530412d94d563a7efdc2c135a6ee2e417746eec7ebab3d11b9ee92a6bdb039908a16ea04f7643af0d9ba6bb767d860620f7246832e262b2b93c85b4b2726ff693a863173591257cf112f0319f40280502df65eed74df9894fc642, 202, 0x200000000000000000000000000000000000000000000000000988d1b0b33ce7f48f592da94b558ca0a9c17f471013fa8ee2895b16adbe4a1e7670abe6856958ffc23b23fd311a6cfa537ad367d02a99a73499e0517a65ca4f5ca4a289fb01f6107b259aff5a1b7aacba5b57baa4c14b1244071805ab74e8787b99b7d31d27956b4fad4e9040ef0aff6c1e00e52975f11d1a6e64e71e3b9965ccea9e58a84da55b9d27cd65cf35c0eb3316262683271fac87f47a7131632c12c35d9a26bb693e065aa717bcc92dbd1304dfda4a3f49e3d9c1971dcbb1f0fed5f5678637d5c222a41839e6544866ff63b8b409c5a82bc32e6ea45b553b128b3465ee90ae64824929f7c12f3bf00d3cbacdf4f6c3ed6a8b6caa047cf33dc1ada38770a8696680bbf1cccb1c925c8a87e03ddbadec874620000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000),
    (0x26d6f7485f93ab132bda6ac25fbe267371f973b43b3d082f141e7c90145a957e1b8ee20558db713c853287f59d797717119dcb85f08523fe8b804cdabf6b073142e790f22dda2bc8c3bd65daf690bd4d5c581c8e4c78fcce32684a6f9f55378cc2677f3b7a8bd6d59e6bb8d3b5968d36600c7fe24688abff0845c86ae1a95becf9a6308dabc5d56045a205ce84da2d38e5de9886cc9e2ce2c5dbb67f2481695719599b2af72ba0d478a1d42822b1954306be2be9caba454a42817d9ad8980006ca649a9abf48fd65af7453eff268341f30bc9c9def08bd039bcb569221bcbfa62364f16b8524163e62b5515f2a68a825531e3185236660b9aa09c66a1b88b68219f26ae19a50b065e2e14005c530213e5a48dd3a733a655c755b90a599ecce4e90edb7fa7075bac34183f44cbcae580bfc9e, 222, 0x2000000000000000000000000000000000000000000000000000000092ab3720967e5ee0da03c09677fcd2b61db4c1b1843443c179e99579d9960c3432f15b004dc8b6968143ea0fadbdab8e1e227842f4400f55beb41545bca3126c29e54345aaf0725586c4fe4ce4cc7ef4268712d6152697101c326c12db5318e86c1a886d70a8f74d3563cdbecd8d668cef978203bfd7070a25e6e9201f2f22a52c2e64e52e1c9c323147c9d180d473325870cde3ae0791c00cf31f1821ff7546c0ba4e8410f0c740c3e16f32c154c819cc4357d2e399866d4e81488c8aeabe33ce855fe353410d8029cba5c6f898bdd0112843b98860be3f762c853c1e626bac32e748762875e4bc9570ed1a275a3b5de860f4d2b2c0f8bd43571431fbe227cb0d49ea8f05ef5889e1206d919c81fd98bd687a17aab800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000),
    (0x4707f01839b2169a4a1151eec631fa7bbbde3a61a18e1daaf7d7e3cc226539a89d8774de2e54dd2eaaa8339cb3933a04bcd3d22d13dca4bc2adaf41036a980c735344e446c20e2c4026d4a9d91a445d9e81ae91513c41c24177bdd79da302c76d411fb6295dcf2c07f92343591e95d7b3d70a567dfcebd1386580b2ee714eeabe1636814d003819fe8522ccdd0d31f51f22e4da1f6a8fd5fff5a0e2fcf3dbfcca3f14b7a44da45f86c46f7e6dd1589c99c3b1bd3e4bbb21616ef0db5558618e8203d6c6e1e7a9a5f4b94dc94eea4c3b1473a5fcfc88fd5a5bbf2a55c77d3206645a56af894d474b24049d9da086bd1fa3574b2ffe8cc2d233488f2223b8143f4588f676beefdfa3d5f85e3857a6fd5943c19b036aaa04e23fdb02103ae5f1ee4a132e32c5b422a2b468ec7c756b5e51985d954fc6f639a390af94164c6ab591fc3c6, 157, 0x10000000000000000000000000000000000000005cd6ddbb5fa9f73c0eb51e4f511b2d852af04b3c89369ad2a470ad4b9138fa7302b50916c97f8621ed85061f9ba93dad27bd797e62e76940a2b269224da6b4a91c2b52e44e3e9cc0ad4245b25fe185d6f02f3a1d5eef9f1f6239affc127e2ea7576bc3db0a0c3f37527b5a4f7af2fcc5ced2814564d175bc0bce8757bbe7c7d88e6bff049f8ba9d5daef29afc8f691c2744723e256466b1fbb88c256c9de4e3034e3b6a2d76b8872dda8565e8d5f501e4400000000000000000000000000000000000000200000000000000000000000000000000000000100000000000000000000000000000000000000080000000000000000000000000000000000000040000000000000000000000000000000000000020000000000000000000000000000000000000010000000000000000000000000000000000000008000000000000000000000000000000000000004000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000000),
    (0x6b8f05e736be1c8281ead21b87886126b9ff1c979ea9ebdbe7eed0e3cd4bea24e70c0bef1aa43c1388e068d59dd814d7e1f3c5d2a36ece3d58ac0d624487dca500057db98826ac09ac84d3fdd8bfad4205a1b895a23926ca2259322fc1b77265df52ae2a07ee4b366662dc703de972c2150fd730376d98844b911fce9c6662acc6396e831e283840d8f20aad8e59ad13c7dc516fb8733d8158450a7ac982da3d78b0ff47c9849d6efe4be605bbeec6b0ac880d2f4c38abf13ff21fac6bce5568a0189bb3a8a0b0453d9db7f08d8f8e8b64a68365da2fc845b3ba33d15a93f994a69c5be6ecd2d596dab6554a86d7432dfd61dcfc4d3ee38b4f97da1409929ffb907cdd1b8587706677466cd01c74629c8c7a3bf29ceff83a0521ff9334e378ac2d925aaacfb50e1d491f3213a599ca4938893698b5b978afff834d7ca, 177, 0x1000000000000000000000000000000000000000000005cca71eec462cc1a4d5d47dd850ae0a520d7f9a6d48cdb39717573825369a84997fc55edca9da0f78735d1c81d9b303ec70aab84b7947b7eb6c49910b5769523d19596ce5c5d5ce094da6a1265ff157b72a7683de1cd7472019ec7d5cf908d3144bfc64dcb5850baad084e15572f0bb36607d8e1557096f28f6fd6d8932216aed2a47a32b067b1f573e4234c512ff19372d6142eab42138555cbc3aafa2f65f29d628984d8486d80c74496a2432f94c3c7800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000),
    (0x6fb93142fed3bffdb4437ea68cbf83f353e70743365e0286e54281d2016fd236e962fc3a90ad6886fab9550bc58c19e8d983673551bdd157dcccc1f71d7de2247d26d4a27e813a6e654f44612d296cf80005204505508feb7497d5697633b0c8823b94a8861d46e2a5d5b67ca4c108fce55eb4b881c8276c959aebe829c5bd12aca615c400f5f0d71f90c56b9b43810b4be73636f1ed01444688fb08b522e9860d74fcf52becdf8d1fe0011f28ae196145e6f0dfec12d53ebed9868b45b803834072914105655866afbcbe0500d1f1989042efef0f21c340086edc99beff1a58e486effd5a39c2f7eecbbe267cba71f0a92cf1a32cfef1970bd554be81b05a82fb30713fb3c03a8cd6adfb0f9fc81de2d5a99aec316d44e17de30e01869ad11edb773288, 276, 0x8000000000000000000000000000000000000000000000000000000000000000000008c3b3280fee2e06229cc253ce649fc512efdb4a3dc68ea4c0284342e85dc8f73bf08759f0598cb4acdfeda6deb582d4c21d409e8424e6420c7457396563431439f9c324798958107cd1ef90058f9f9de5e3cda5dea1733ac1a1fa09540756129df3463143c5c4c5698aa605bdde656cc454a2bab59cb89e1b7e3759dc1e18882b9628ded421a3577808e587eeabb586623b654946f027e692cb04cf79f8f0d4c47e4b2d5c2dab9a524adadb9443be191665b361273b5dd4026214c7f79b5926b12f00ff32de8de91216720ee40e511f7638466c50c3c06bc9765a83da4a36581d9b02801f882e12dd6f9d1bf7644307095e800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000),
    (0x3d48deb1265c10e6d368580c1061f0d8c3a64ef4ed21e6c0911eecb31d705b25ccf6dd6e403e27e04bf56735e6a024020d41ec3a0968ea79cfca2213772988e30e99e0094ac484457c5d3f0fb276725ed4fdc8f792cd86a22232b83cb1f1226d15bf7a871f2f2c5151eed20c4be1f406942c8a369d24806d9e5ad26066967dd17451928ebc82099d8736944f5e56f8a39d56d2d496b256184fdf8e7aad43e30ac8668b4fe69914b82da22756702cc6661e8f852e6c673b04a91ac94f8d5feecdd4bade40e03bc59075f5462074e43682bad315702583f0fa4ecb378e5b06dd806cdbf485654e4b6a2bdbcfb76ccf323eb28ff37b66aaa222ff5a86ee3ad7b69d96963ac5da7454b7cc0513a3862a9d2ba693e4325980ad2ffc6476c92ed08, 298, 0x2000000000000000000000000000000000000000000000000000000000000000000000000007e4d03ac6a0d0cdb3c2c12603437fe922af76ccc5649cbea8d0692d4c24c1e2aa4ed5c3c93d6e446ede78cba7ce318c6859e1a1504f36d7fbfeb51a4f1a8048c93f731c543eec04bdb0927b4833e534b22433d28d7459705c430519f808bb4bb3aac21fa8c0dee85e2a07f78729d8d9e3d815070a626d1e46db242ed999cb2db42711b3344489b04fe24fb6499749cf505ef45ec4283c2836e7cbd57afb247ec4ce8219d343e41d4635bba7c814a6e35b373ba362a69c2ffc6b0b6a84af1516faf8867ec982fc381641794312962c1f91cca656fe4dd057b08da968ae019d9180000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x60dcb74927068cef2b5632ff9575d9da64556b2d1643c028fcd33a3464f7c9af8176f3bb6899053e68b513ecd749298613846cd68989a31f21bd241fd3563a6a09ee8669b48b9f50a2db549233614c3105e1c23fc5dde09e43524d177fb5ab2d66f7fdf74862a39c08146214c493a8fda3d45a5262f9b31965cbffa580ee3b5a0b09b00a1f447a26a42ce24bce04c13769cdae3dec21cf8902c13c2b951ecb73f2a45bd7098c9b19441b065f5889fadfcece55f824ed5fbcb119f6d46933d345e0841cbca392f5bdbfbcac7ce0a9fe3c4db86aac8e7ebb773a13ac4a16f08b9922c400ab64a160c6fd0efed05e2bb479fb0dcb567fc5df0804a89ac865e31d3d0eb4ab9fe8407f9e4d24fa442d6fb31bbe138fddeab877ffd6f4b19c23518, 298, 0x2000000000000000000000000000000000000000000000000000000000000000000000000009290b678d96b606ff9a7df1697083223bcf9496b83bc8775db43ca19e3bdf95146eff018c79633f3a886e60380a22dce2b0002d5d599ff73018d0a4457c53a623daf6486ef0fd9019a02843981b1ba672fa166138e803d4696977365007f6d12032b9b7cd66796c33c08c749998b4e352fa16b9e861e4d8b04c30a61675d208d6154122c1bd4e594f29e2d85bc2dc93587792b8c9bf8f60e0baacd3e6af231cc3f456cd61eeb44e2180716e8a0fa65b13804780533c14db3b4bd20000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x59b2a7577cf166ee6972e6001bd709383b332a950dc1551e034b58dfbdb9524914b6b1ef70f8bf208bb8eb894de27b256340d2cb6908324ba6e1dc37e53037f37b012095b8fc5ed97c6685dce25de2e787f8f735b806cbb43ec5c2120e84896eb9c18679a49d4fa799472c44663b986715ddbde7e9a05a8d792351388aaa858c8aaeea22995031af448d6fa9767ef25db99e3bb57d070236e3dd99a67ae92700b26009cb8cc07eedf917fab9503921f35b23c739ea8275adda8187759ab207ece4046f09f30422753885061ba7679295c280c53cfecdd70fe8048ce13b919272237d78585a92ac7d479a56ea589cc848e9d218da71632f6e02fe27a22a00d4b65831bf0d6898f697126f41b181393b96dec3fb34f96d431ab50299008ac743aaf0ab226a037ab991cbf40d65b6bfb94450c5cea0c0987f708, 194, 0x20000000000000000000000000000000000000000000000005e76826416af02c0a604d677d5fd928a34de1b510976ed8e9aa2570578f347133b07124725d40cc3bc5ab28d4bc62aca46d3c49360ce6a9073a7cf1babc9af54becf73c136e287323fc9842f66e88d27a575c5f4b36b3809b1ea5205ae778c6b3780000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000),
    (0x508f85dca55f208f31b3a722a615d129e4cc45d98a68308932dececa9ddec07484b1b80127cc5b1c460a25fc49be6bc20f17bb074ad2afab79182591a98098a1816fb317c8ce7e1ade2ca1139453f00bb13a4eb15a48f04f0c4de2bc8a6759f40239122dde4035afc27c67202b1de36feb83ec77b08add7db6b4e045bd1f7228f0747a7b3deb2341a968e73b013a428c76ef4568e62d7f55d04fc833c50403b228ff1c7f305cc8e4c400534bd129ec51a07c9a806006115a28d3ce8093f127eda607ad2df85a23bc87d8f2aa51ac950af2364a88f76d73ce6bdffd223f66da556e7a83cf24eae474caf3cab89df0de7e952e090704441389158e0c28ff6c497525cdf110a4d76b860b92a546bad9ac641d926c17a2e9c3685ee5c2ab11df13647518ce3b89f755f35090bd0ed55788c77a4418b8, 212, 0x8000000000000000000000000000000000000000000000000000074b87fe2cbc77cdeb607ece63c98932167f488d39f9aeb1d63c018874b31999e0ceebcd555f2b63235033e72216afe6cc971b25b4bcc7637767898912a09f6690900fac580e625b724f40d627e72abe8000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000),
    (0x3da7e573abcad7e39e52412d3899d3a8070fb8bcf03f4f6ba96d738f89b5bb98f63ba1233fccd5b0901fe18344ca3dda8cdefc039613ac00b0a7a7b4274fe73c434bc7a1cc978cfa91fe1f79168f77165b5aff13507613a0cb6841ecb68ab2f376babd8320044c9bdb53b83c050a36af318ffdedbbf01d731dc2bfc34f2f68892564cd0559a33e984b1ac3db510c1c36f4a2f304c3c63dfc7080c8da420f7e3e546b69ecacb170767b02d0696941f042fa7031fccd45a2ad3531b85a9cb7c65a3caaf2c1d1e02cb31869f6f5ab6920bbbee68c61b3a32d00014061df64a6f3240e5b3cce1f0870087301b2b906214053fe46856fd5fffb53cf0b6904cdc71fea4fbf986c058c2437a9459fd65ae44c8d73b25aa8c08c54ac7b6a2666065b7379d5122837949da983d2a503046adaf36184f5b8eae0fceb120234ab538a32bec07687beb9fa9c9c2634e715bcdd48, 109, 0x100000000000000000000000000066d8f1093958e4b6f6bf765b35ae0e7c26205f8c6a22724f697ce760000000000000000000000000010000000000000000000000000008000000000000000000000000004000000000000000000000000002000000000000000000000000001000000000000000000000000000800000000000000000000000000400000000000000000000000000200000000000000000000000000100000000000000000000000000080000000000000000000000000040000000000000000000000000020000000000000000000000000010000000000000000000000000008000000000000000000000000004000000000000000000000000002000000000000000000000000001000000000000000000000000000),
    (0x4b628eb4540db179a7c1bf298ad37d53d68b0e7d5ea44af5fe637546ea3ed3f272847fe3179961d42fbd02aa3c874f966cb2fb49731dac597b19e08fad028ff0a54b1d0919e1923b2f59b28ebc0b06f72b4471287f96c861408491cb1a1ed8ec3df50d05a8ddcdc2ec60f4b63b023e6b60d1ed40fa9eaafb16975103ada3050fccd836b24903c2efc6f4afc7f4ca71d935c30948806037420d23fc75b9f4ec20e75054af02338a8018d6500cee743fe30e87aae4164a5029451adceff08fb5d3c708a8bc27bcffa904a6b3101a852d16662c438dee921e469c8562ce32b2f37fe8d65f5ac760a331405772ab8a807ac15b227fb843bbd9c32524ad51f67461f78a2d4b01a9da5bd18d97ef2b5afb99f0e21409c0609d739d966cffec4d6c4ba37e494fc2e69461f1dfab720c4a6a480251356f37dcfb432d8992d8a7428bad715e2645525720ef67e5f905dbe8ea3abca45aad338b5af31c58c209c5f45fed8e93ded097562e105a0, 2, 0x2eaaaaaaaaa)],
   [(54245744, 0x8000aa8a20), (22956304, 0x2288aa2289)]⟩
def blkA010 : Blk := ⟨3, 884, 14, 0x259b1eb94813ddf51160a5229135b2f15e6bd0b63c9e99da04d2d6dc672dd21d67c450ac8fc42b165efc69ce6f9e881a3fdf5ad1d1b015b396b960f53abd41350a7c1845f2c8cd629c0851da68f3a317f7496ebf77ebe2ea12eb0374e802968a48dfc40e2cf36d207a2a01b154d4f7ff28c13805bd8249e66f8df8da5012b7e017aa77ed7db8a9f816abee662ee405865798f30dfb223d64a6ad6cadf0e6da4de40cd7cdee58baba0c39,
   [(0x4507153e526d30e97052700b0208683fb2b24effba000b1d971cfb9267e918685d6c40a578d2c0a04efdf3e9af36457bef36b95a91dcc292e46152c63006491c60eb72a5ad09e252ae603f22fa7c2b2e7541f4e55d4d9c16201a17aa032ceb010384ad334049d2119406d74d56b563cc426427dc5ecd012e51434674996ff76b801f8567b0c28b462817024ef8d5df8ea426ee49bd1a830561cb9da714af69231a78325107e05d010, 25, 0x2000000deb8f590ef5bcb2ea05da81ad0929416f637dbb4f6924399f70e8a84965e489e4f3c21245d11ab1e9),
    (0x1008888c26f08dc24f7aa3aee012ef660b715ca597f8d90f0f712f60acf23a2d09e59f73f0dac3597d1a615699a79c46f265e76ec4cd47d621f357fd180f97ab14b0b7ceee99f7dad793fa9896acb10a907ed3d5fe919a0406150e730d651578ecb3815b5e99d5d0709a3ee3b864a3c4a869eaa71ff394776aa2c13ac8c9cbb5173d1a599f5c2816afcd4c9a0dc0514a6e9a9fc59374bd9210bc0742624c027bbb36048, 44, 0x80000000000f9bcc1621fc30924a1163aa85442797cde1be21a8c7a4023da5cb2400f2c51785c1a3a30d49d5cfca30abfc57f26198b17e61ddcb0460e829da1dff6cc4e25832e7280000000000),
    (0x3bb71a2872cdeea36e1f4575a1a47a7cd3e6f8df0cda2d8b4d7c8b6287a61400fade33db43df50e541bf678edfb4af75d964e64e25cbb384727b19633d0ae61adb04a5bcc7d5949f16ad3c903912be8423b11bf60d5434c7ad7c881a8eee7618aa473491f394c7a1a22948a7e2ff3a60bf96210f000405347c1b4801065eae16d3a9b95f991a1491aa8f4e09c0162683e0636a536310e558c8acee7a19ea3c, 60, 0x8000000000000007f81ef9b7a4a96f79e498ea43e06fc90c6c93c21d8a366323f988f9b1e2e8f27a431de849b79bdc011675c068b79f447f95be765d6796815ab8daa7e5d9f9f4ea28f0b199236540f5f4094e458554992e16e4800000000000000800000000000000),
    (0xae0215af1714f1fa6545c292e270a660fea56c4aa8e2f1c1f38ce71772d2506a82ed1701d14412e14dfe9c6a8935a530ad8dafbfc3eee5d49ef914fde519827991b1fb36634d6cb3fd5ad96e7f99f6045e7da6963fa56399c17efba658a15056db6bfd878915c5a32675453faa2f7faaeb62b6a1fd3ad4e927497c339f907744e0e790126c6f8a3891c94e6a1975e3f86039007a10a824296, 87, 0x2000000000000000000000497ac17f93242110994830c3cbb1b7e07a3a037968681e6d3dddcabb38df5dea51c9b11d75d0675d7f08461c127287dde26fe45922c3c646c0cd6b46f553fd6ae4516eb7ca449af2e6b1203a4f99667baa6b038466adda400276c1a787e13782de04fb80de0857e99b2af6fcd500000000000000000000020000000000000000000004000000000000000000000),
    (0xd92a9031fab295fdcba5eab8b1d58adafb8640595c367a8238ff7fa5d259906c939cdc9274093fa7b73efc3f5fbee03ae90d0a6b8f1bf00cbc82f01361fb9e807560e5463164ee3cc772356e57f2b126dd64b2863531fed9f11e8e8a6f0a8c491848805a22b44fc680b9a1c409fa9a69803a8afb66947a7ecd913b5ff820876d81f4c1de9fc764b1c21385216c39acc221a8ec, 106, 0x8000000000000000000000000019f0d2fce6961c9d0d833abeceb7a8d7a1bd4e02e22a5fda7ad6620fb965677dbdd0d3a0f7485192715d60204ec7612a1c4dc58ef1603dfd5158115a9c29880a042c76a012f491283bb1fd41d0e7b19dca55ef778c7c68fc78b666d2787b3a786068ab1c5a2e26239287b19693dad07378b374c7354c6df8000000000000000000000000020000000000000000000000000080000000000000000000000000200000000000000000000000000),
    (0x17fdf4216084de7dd47f7a592e45d9b016649ed91c58542a8eceefa9cbcbe4435e285a7c3538c5816ec66d87120fa422026adaf1cb77fa203ab1ae18afd744bf99d38f3e851666398d331e94f86aa0bbbff45caa32cda62a4db7116ec3143e4fc0898dd04a1ca5ad92ed4ceebeded7f9f9cc559085a772d755cc6cacc4882f488b9cdd395176d22dbb3e5eba00928, 127, 0x200000000000000000000000000000002080cdde978151c195d24e55a6f21d1c6b717fbc0871c058267cbd9d680d55058ff5422e9c27e04d2ac169e788f9f4756b5916cbbf6590f87d64557a32c9715423e35f4905f9876b0b1db0e3b1d96ae8784ba913b1b0b63c4d72c9f7e44d87d295185ceafe9f968b594d8c5c54f2d7f1779e17b5332d2f8073ab43f81df515c00000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000),
    (0x13d77d808ac58953f92e547931493cceafbae6e78d6a2774358b62b21b2ad528537997f9d8e2ce4854f07bc566a99224ac90f38ad5dab854179598913c09b0c9d909702940cf166d3fcd8717d90dfaea1fba9cab45202489e0cc1182f1bcbce3a98419ca2c2eb0112c7c694a2e75dc2820177a5fd07a9c1394a474d2d5cd58b262749e2708306597e, 152, 0x80000000000000000000000000000000000000555d739d0cd6a0349c780d0ae9466c848babba79e88474ed056fefa3bc3558431981a80f8c447a796839d60452c295f9bb00c77b9c2b970eb02d0f1a94472e73914fe4bab9d836ba378a6815816d76c21df2e9281e0363d3a94551bc86da2eae088f0b3aba3562d672dd2c2c7c95b04ebafcd5117a899b3c6414a736a00e4a8aa768042285800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000),
    (0xef566d88c3dbbbea109a7d99e486dc139cb0a1f7150280e894230ed542b40025c9927dce586cf68eb806bb789b2afbfd88d247667ffc37f782d4cb02195ca29623b65994885eeaea72317f5c78105c558e6e3348db7b7653753c6f09efa847312fe9f1ce8999499e6953efe59b4712be8d38b499dddb986a8170c4b7e625cbaafa2514, 171, 0x2000000000000000000000000000000000000000000186ddb7a358c0375c4a367b23449d7fb4bea3d5be178487d54fbe1256b31be2ab96d7cef84da109095750cd1a8db0517eeecc2075fbf3651b5c8a4f6265aea0c9c9dc592a096be23697d1a90a9c3c5399e0d15d7006c4c0235ac31e42abe8558926c196f2bafadb9d92f8ff3d8c53e86958a25cd14e6bdc78256d074e4007735500000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000),
    (0x2879ff36add9f4505c8b9935035a537d1ca0d7405f751698a56ddddedef5064e371e164399a308c68ec5ef039b4e7128216479562c678fc228ef1e95b10e5df0939f4df65e0c29d63e932c23b0e4d3f493e34c768f1f4813d51df3b154c260550193dff9de52ba0c94eca304783368b01f0f82799364347a1865b3b882fc, 192, 0x800000000000000000000000000000000000000000000000319f3c91ccfe8507a7bb4d741b0ad579bec01bfb6e8d85b1861fd035024d09d5ca9e25f4f1f6f9f7a81aa960efe789b6f2eb7a86da3f6c837945bf24e961af780f7c0c70db003baa5b7548e758c20e74defef366fb937b0e31c3d793b6723ea5bc5c69a27e4af30633b8fad5433a5f5b94098675c782437d800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000),
    (0x156769db22fc607f5de7445ca728744a74c5d41e9c3e7cb75d0449c56fc207be675c8def8e3f30a7c59e7ec181aedcc2e0c10d0e47ba02fae6004391abb0f6470c5a32976bab9d2820a4af33974ba29f35383c5b9b6665b8c287a79b1e17cab898edcb474b34cd3a7ea9927b685c5942c2ea04f1b84c29a0a20, 209, 0x200000000000000000000000000000000000000000000000000004ebc1dc4266e8584ec8e49f00c759d5a142e90f77ccc4835e5a0267f628de242c6152e54cb6db4f63dd607fe685f0751676d03a42f7649b84a928fd60fffe81a916f772636701d102b0a9d80e4dc7e6d576b55e8e7645a6e42b4b5b990c1a2421f58fae12838d0ddf00000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000),
    (0x1465389f1ac61d13cc9b52b4c375debb88e5cc1cf136f71c253cf965287d235ee69af6b43c5ea18e2cab907068622229bff457fff5adef06cfd300ef4a9c385458a6a9fdc5cf5adf4ad2798d5899885d90ad00e8e7ec8e73c2ad5ab325ef62557b2a8823ccccdbd12ddbab1b9e74cf8c94787ad73370, 225, 0x2000000000000000000000000000000000000000000000000000000005fa7e00dc52952a14d7625c8e2dadfe20255de6c2b54e8535390093578ce07889971c1d2a508792ace09798b95bc9780e7d46fd89765ec59681607fc8eb5ab57aca2768dc74948077f6a8864f52ac5eb2b1bfdb2e0000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000),
    (0x331af963d3772b6edc96a3a74b96e62b6c45e216ab00afdd3f0dc69b5af3d6e0c469611e2c5919f86dc07bd02c84624be878de6435193bb058645f986e4925051097241be17cb62e3f3e803ab084d405bc1b706d34438daaeb746535518e729a872c854df30fd50c57d15e838128dad5a106d037a253a6ede39192b3e6ae7cc9fe97fe73264380d40c3f7e44cd3617ba3508bd5bcfac92bc94dd021d5210400629125d9e61efa39db7ecc529ac0, 2, 0xaeaaaaa)],
   [(246817180, 0x20a0aa), (247020059, 0xaa89)]⟩
def blkA020 : Blk := ⟨6, 1276, 19, 0x43fd339c3a9923cabd99d2e0706c9fc764e55609933c6e03887e3574e2b5a4bf8f234cd61a627cf1960f655cc65b3893e632fde8096e5ed8562f4b101f2041f0898d673fe91eda4f03bb0ce16fbb5f6a21325789ea8c94064ee74b70816dac40c7f0b3198e23e4f5bce4844d609af8970a22c8bd9a4242c4f182ca8448fda5803141e118e3a9e2dc2b708bae8d5600d1c7dfff2ec7a25575157e1025ef0b639322afeee73c54f934cfc6627fd31bc6cefea19cdb61b34e65a789b31395333cda026bf3a5a419a5695db22236f629d67f648016898718b38a8935c90e9a089315e48c4c5c754eb88d8f5b923999100a38dbffb6d16fad36c3ce0763aa583468150758c42b52fe801ffce50467c2024f12d9d24631c30da7985fe0712aafb4590796499dfd632ff82418da57f3e3af9ed726,
   [(0x7acff4e6772f4e28bc93dba1bd0e4ae7c009580c8a642bfc562d1f0ee27a1639e1eb3e67f33d4c364f35d9c0e56c86eaa27f9e6f6cb1d22a3cba0cb197b081a749ede66a5e0bf6bbb19053cc594c86bb7eface932fb1c93c8570c9f673f73e5dbf2f94473f7d4f30ca85f30b5e22718c539d3ccdffc205dc04ff1302c257708b2dc43c9d6075fb4701fcd44300bfebf39158d2d35c45013c7c1bd148b5e53abc4c92e043c6e36ed04d86553d07b88f0e7deac1fd3bbc97fd7ee7a81b2719f40e1e22268ef7460b2ab800b87d0c5abe64161516b99900095881d8e08886ccbdbac007c3a4510c7ec2fb8de2cb8c60a36a5a660cace3a95e3aa87531d4a703e1b78310f923e34a5ec1528e6915ffc9300af967e2d2a0afcf1fbaea28c0290c986541fec3c24e92e9df98b2c93d75e1f61, 23, 0x1000003762032dc40c43d770e24af50f5dc4225bfa631a0fabd705ac5fe70ef75b8818fabd72f5ff93892bda066130896ff3877bdb2060),
    (0x6637f9232ba1aba13b62b6dc66bdb5c600f80ee97d1c8bbdd72f07f71836c839f4ee7eb4401f953cb0d3ddc0ea5069bfeb3c20feb25fdf575d94063fa34b953d3235d4597066d4d03f36a7a1dfe56bee9a7ba590adb7454b35da1a087d84452e89e6fe7afcf88ca217774dbbd85b9ca332621969ef1e49e2b18e971ebdbff0a3b2ef0923746fb75757f556e38c21d51cf89582953a76333f0e43277bac26d99934127643fb72c0ddb12014726aa8892fd890bdb5973d51f2f8e1f0f86949de5c3d009c489e0ce08c0e59e639aa86ecfcea9f77e9a315982c32b48a2f4187485b5b1ab71be57d36f7df1b1d563254aed770dfa4e8a42ea1e3cbeeb91b054f11c3a99be304a2937ee351f333c8f7db333079561da9473c7de66e1c845a87af35c91f668eb5e0c44263b4af7, 44, 0x800000000006484b73085e8105f41e95c6fd734838b889a96cfd0016fd734838b86be4a4e31eb8a1c2c4729077dac9f5b2c8f5140c36eb8f8194bf08358352ba3c1c8fe603a5b6c7b2fd47771a442bd6fa6c1a72f9e4659d51b89f317abe01e0b6240380000000000),
    (0x3b5afe14138f1b939c94deed615f4de65e643be34ccc62866606e093df4b837d620338c505afac018c8c023a76f04a8afca5331e28753e58b1aa9a77f34df6fbad893aafd72a44170b2fd7725c77fe984b77e1c3620cd593426daa390e45ba1a39420e47d20619340c1da9e109d4e7569a89bdae586014737867ed09f6bd310a84e23c3fadfbb2bde8c7e1e6a3592615c114fd86f0da9186cc44c763213d51b3363005f347bc1eb0ce0d1c9c8864ce55ff5ff1b0dbeac3f6692c610baed4126ee4065e20ef09e6747ceb4b9c5ff7add58f8c599b4b60244542be3b1419695f11e655b32f6f3e131cd966137e200a1620b9ee29c0abfbbdfc5258b0ed472d03cd732007613dceae9ffaddc8e832f2b8eefa957a5bb32146afec6521045cbb313a82fe259ba0, 67, 0x100000000000000002273b2a33dc3e35c73ac4accdc91a2f03984f65c5d0b27d7c5b82621b859ffd4ec5213d971742c9f5f16c13591178874dc84e811b6b9a716f8d932fa004c3624a3200f9f0bf5e23864cd5763200c07845ee1b8c676d97e1437584a9ad0cd7b9d52ced212060ed3f703735a903cb3d79cb8c873300c16b443bd4c2c75c035255f5fb9f7a64d556000000000000000040000000000000000),
    (0xd50613e700cd7b92edf7f014d8c64596fdef3f61c4b8adcffe5b2fb9750c458097da17cc72a6ea7cfa8afc57c4dad5603064c100560b18e594e4193ca395cdb92483a94220ab0449755b771234d68eb41d14d0efb9e1e3dcfae20757afa452907e6a5097393d91b65c5b2ba027fa9f509efa52285e6b8a0e16a8323c421a5fe48704ffa063c97cee23ff906ff8c31d985bb869b940cbdeb3674c35b7c2c9b334ff5c133b85c6f15f06956109bbbef4b5cb66a2e2af57ed171e3746ac0a31664aab036d8679f5fe82f6d307f5993b64e3eabcf6a6d6a601aec4687fa76fea3484ab0aed9a8aecdffb844f1d4880b2b0fa4d8a384ed955791a4f9676fccbcabea56e7c4017d9994a434a2dd13ab6b6d8d6f79a84534f7808732e05691a556d8, 91, 0x100000000000000000000001b63bea1d3fc247f26b83c8e2198aab63080b23401107a72cde784f21e3a11c6232aa60b5d34faa6253523e55279cb379e13c878e847188caaabbe1c14af9695f896a01506a2ce705756754d874d7f30e3867cc8042011cb7b2ac5a0687fc7f19e6820dddf2435446d31692501a55ed5b6b0e96fbd2d750e2e5014b4524cda4d6749fa2f4d4742f139ad4bbea58f021e7a735fa28666e612cb0a3969aa93bb6d5b360a02c317ce54fac4c500000000000000000000002000000000000000000000040000000000000000000000),
    (0x2927a1725b13c3c1e956dd4a34d1b6b44a85acfd5e4d15e56319f2cd3bbdb90dec30742ee5c539d51a164b0f3664abcd5b6be83e23f93165b361660bb9e99a3438631a911b37dd2ebdec617201bb7147cd80bed17f9359fd358233441df33f0f0b6b8595e46bdd3ed67e79eee23702eb434bfe74d59bb93d6baadb30de2f803d2eb705258bcceddf89a4d3387e8c2bfcb06fcd95238b441a38c5c4424124bc348a57b36542dc6aa3bf2d3d00baca5cb00024ee395af094c38b4f6cd548c43d0032ea5a8ee49953f2fded57d8274c71e5f54a626224e666599c0af6e33125d7ce2fdbb07569e53bc3526469f898268177db9509556e22b5e06eda009e4b5b3abd25e6b3e9f7c701161aa36b3ecf62357e7d5a04618b38ed5658, 114, 0x200000000000000000000000000007a04b29b2f38610bab1ffcb789164c94f4d9a1014c96ffc7e743810f27aaf06e49bb85f6c66a1ab19d96ddb51f9cc736313ac343df2740dd7c7aaf06e49bb85f6c66a1ab19d96dda453485c9797e583210ba0c7fafc9103cb24e408b9eccb12ea97e621a575338a24077bdfe5c8df0f404f0868a84e24c782ea84dc7190ac2842dea0833660490824de8e1b94152045fcd20a086f797a8d482b49cf441e2eb9d7166469d764926af67af78790eef9468d5f7866ec2a9721b68fe39d928f7fd48b67dc2f7513d0b2800000000000000000000000000020000000000000000000000000000800000000000000000000000000020000000000000000000000000000),
    (0x3bc265627c84d2b947425c09306f97c76ed1c5f18a44e3b60ab0287af1c4067e5d081af274b0eb8aa84a691d36a96d63a4b294ef8070e2f47e0b33c0e7a41a91cff22434f2d222b48be35d411615a295753ec84e5dfc279432412ebfdaceae06247ca9118831b91d0a27dc3d54f7c4af1b27e576e8150e1cebe04ad531ba57cb9225c084b1a0c36b95fbf2b6cf49c22cbb393b7c1e8d2208ac8e2a7b27d2b65fdf319921ed94ffd52edb631bf7f1a9671c8e6c8e579c9330180020ad70572b528216d5fda90d11f205eb664f14344df5854993dd6eb3afcaba5374e2f7471d91a49130f1f982d9e7187f58cb30c13fa46e03b9ddd3357df7b0261d03259a62a378092f24762fd794a1f2e1c69a1a727bd917310, 135, 0x10000000000000000000000000000000000f6f1801cc6cf8a5d9bb7fd69db9e98f822dff82feac2f4a3d8ffecc27362bb759c07e1854d2f4cb10207569412522573c387a992e9bd37f471596979e20a0e15e49be6df861534bd32c4081d5a50494895cf0e1eb2691767e2d97ed88ea708b0d4a8d9e5a89a4287d3cdfc892677422fd180f30f898d3b7394bb872eb18dd5518bd2d543185535c32d47682e246bb2cadbff86ebef7dd78d9d1bb442f91f388798a78d69192bee05478c84d296f070fcf034371d5e9d05cd4d3154b3b07da1b5d4ffb9286790eb4188e4eec1472942cc1645211193aa021ebc9465c000000000000000000000000000000000800000000000000000000000000000000100000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000000),
    (0x302e10552468983737438d99cb97846da44e8b9bcfb64923a99a99d3dffc4367f0187b5a2ea6748d7f96076fa60f7c16a9ad6cca982be50576b92dcadfac4e5d08379e8e98bf9acaf0f6b3fd12822bc1a2cc1e27724ca4373d6fb690d28c858a010dd84c1a50523d23f98118d3fe1dd50d4cf70326624ef8c169fc18f6c740ea5b97510b1d85ac8c92da3a418b60a063ab04b93211ca6f166f77c1a42073fd4ef3a0d290067b7a8d8aa7f71a436633d671342654fb83a1c86a62d1665e3e86010005a57cc3bbb9e24a3f3d797ed8547ec9e6d38da57f86cc061c8b248d9f262c24be4f8b581f4d69e1c9715f9c0fbe68036562a48633aafd4e172df3931614842a0e6a8b5d197d334db5c1fd48770, 155, 0x1000000000000000000000000000000000000001b58f78f2d74c67dffa02ed5c63feeb1bdb8f599fdc166fc28ca747af8aa2db69d0bcacf0817f27ef6cd9cfeb05c1a965464284a85037cbe7e119c1f59b0452df62d77c1950fbaf408ba68506d3dfbdb3673fac1706a595190a12a140df2f9f8463d122b6e6713f053648822054cc1ee502aadfb4903ca9211d6defd67c623853e2012f8d0d49c0505c853a64648415961b316a3ab6ef7e09c4dac611c775a0bd78f7f161d11011bfd43ac9fb5919c04ba248d63dac8f9d4fc7861babc72ffa250e4553416e447be0e45e79164d1f217a643ad4027f4afb1458b66dc12123a6377121c4b9cf48b8dfe0000000000000000000000000000000000000040000000000000000000000000000000000000080000000000000000000000000000000000000100000000000000000000000000000000000000200000000000000000000000000000000000000400000000000000000000000000000000000000),
    (0x6336542039dd7aecd4ed576096f4b243bd03a6baf6c3af402af9b1e23145237d54e5d85f574b8272f360a0d5a1c0b3d5cb9fde4a53f224a0003dc6ddff3435c9a21514f04c2adf1396b0ecf43cb98de17a503164a63509a788d6e9b4def18e075df84edb3fc2cb1351ea61a47d2b18bf9b0adfa60eaab3c78a4f886b43d67f5b8e8b116474f1888d52bc649c54c7b125313fd7f56c7f039597e67d0a37df96090c814fc43b9af89c453cb9d870fbeb9995fffda52d536a6df1b6b92a7ef349ea048e1afcb48b2d9441d707158c7f30c15d72c45b43825b605a988339713a41f3fb4001e33983c0ba93ef84a70bb5d1daf9c65d07efca541389d1c9a8f9d3fda09178c4b69a7dfcd78e0, 175, 0x100000000000000000000000000000000000000000002466d463540751f7bb72cd98159e17729888d937dc926623e5e05ad50be9c57bed82526cdc7c70506c51c0c682311e0ac24beb1f931e4209e77155f0ba9f850815aa533864dceb61897a3c4d6748802c1ff88dddee7ec77608c4782b092fac7e4c7908279dc557c2ea7e142056acdba1de8365e4aec52f239049f0cb763ced8665a841d6d429a0d518c1d61213b67b7828e240a82d04a6580ace3ac3da493e89a04f22435315ba82c4e5958c3dfdb6df2ff613f66fb12032af37751605b492697351aab86e250b45ebd9e0110491836ad4fa356e811818085d22b2b952b9b9029b1ce8fe6b0e1bdce7b96da211f4b81977000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000000000008000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000040000000000000000000000000000000000000000000),
    (0xac347a71dc53813d4b02945c20eecf5354f9dbf62bbbbc818ff62f9050f7b73a1c2666aaa65cb6dbcb1432aadde868a4d0688dd2188176fb2a01323ad37d98606fcead4ba59da691a2b5e11817fa7cc1b8168d5a8ccb2e36b139a304cefeb327eb8f152e6697ecbd8b1692b047ad6a0e06828a43c664cb1d8a7d647f111572bf389827c45564a6859f4aa788b1feb5e739f09c3abab933bc8ffbd80e1cc6928f603cc0dc79d1966ad456fd37c9a5405868a1684e0a25fe87ba5f14c6cf4cd72f137bea56b7f92b910f2b9881a892ad41c7e9812248669cb37d8fc1cdb6b9e355c2a6fce223ebc272d7c46e01766a124bf050468cff3bc58e428ddf6f40d4f8d693e5e00450, 193, 0x4000000000000000000000000000000000000000000000001e0845f45d90d901062440b4d615f299d2eccc81af50a73be70013df3405bc2b219bdd6dc68b9ae67627bfcccdf4bdc3c72d5d82f6fd43df9d56d36d21fa5bd7f26e9971ba4b1f75bbc3c5af23b8e0ab09b61808d4079f4144beec362b8b78ec99cb5760bdbf50f7e755b4db487e96f5fc9ba65c6e92c7dd6e9c17be9c7c2037225bd4c8998a9176521b0878917b9efb908cc28ed48de3ed94afd44b8312dfadb5f79de8950e5afff1ca84bd098edb3a0b10e36cc0da59a8f17e8ff4da2d522bc6a55c2a3ec70c0c9ce3301101555f43391bb6edcb3abf9d1a1c264c100556d397ae977a8c812848927b3a74e403b060c3480000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000),
    (0xf72a6d5bb230d9596b0fd7a2a5766bd451970d812ef964882e9b53934f57ca6d286659a4caf755f7e20efcf095e8f413d565cee8d7ced7be7e595f0d343cb6369bb4daf000d307061f4e2eb23bb40bb628596a0a1d81f3033e1f2c9457b553543ec7051258877f64b90ba7326e30ddc550c9e1e088a6d0d5dc1f5ad050a9ba2c8be4a7931a06984739cb3e2fcc43a2739e78c28e4980b46e3d8fc7280afef5a8522c76b8d5d05649c7a2d20375d97b67d67031bc83eae7c4b35e8a6220f3549e28a66798e317f97d8d9634aa64eca8b3f3bc444347d9ab1951f6eb9b5771756fc8d4559a987e4135ede36e0fbca64c2bc13347f505e3a27881c5c6b2d4f47e0, 212, 0x80000000000000000000000000000000000000000000000000000319862f05f994793ac5374f86343965d1ccbed69c6b70328d8365b17b9dc13fcdc25d1c74cb3c491a040fef8a4f0d48c90ac150c696c9083f658e02cb421a41f26bfe1e9462d0bd1c21c9cce920de782c9b98265519e8ae6dc11cc3bed752d404c0e7e1ba018d6f6ef896c9083f658e02cb421a41f26bfe1e9462d0bd1c21c9cce920de7862db002826faac88fd1684d89b953ceeca37b2b2368698f169f88770d335460958c873d96221949a7421f0b3f41166e7dfc4ce00a2b0e55ad588eeff1cc94ae2a1462a4e629e0fdf4ece968ce1e6e9cfe3961ce8e10d27cd2ce2aa0d35154f77ddd2dfb919163662bf09800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000),
    (0x3f93a5fe7ab87699728d273eb7428aefacfa3c8f924b7fd1f45c11bfbf4e3cbcd6fd771a2d1c063366bb9f81a35156d6329f2817e568ed21b1b32a9c0179c1d72808cabe764d8d8eabfb29ff9d4459b183939545a1a5bb0b4cc2f06835c230c90011069f308f73c131ed7400e6e84da02dfab5b1716a1272e716893e9cfd2849b1302fb46f770a398efd8eaba0ad8ff3f0ab72045c1213cedf08a84d41897f4332b4c8ef23f81b580043960b80820776e5aceb9210a02999d16ea4c0229a0ac73fbafb37bf2fd51f01f2de64bb879f4bf8a163d6b09e14b1341b803ff7a46d67bcae7e37dbdbbb72bf8f8bcd2b2568f908bba3281623eb29aa300d0, 229, 0x400000000000000000000000000000000000000000000000000000000211128addaa9a8720b634499dbb5e1460ad5156b1d894395b20a0d08faf9ee50378234b571f703ef3e808161519e867d9bc98d98dd4d7027f92780e0ed68bf62b6b647cdc202abfef5b138fe5463fbc4af1597905beda722989fb09cd3575dac046778483f1c292b67d6fd8ff60138d4db93d1e0383b5a2fd8adad91f37080aaffbd6c4e3f9518fef12bc565e416fb6c0e7217f353275c5592ba81c6d7852366e497ec7f321a28dc1f4bb84e8b9f3f9b7d6d0761097935583ba89c31ad8bdfc70a625bc684e5c05e6f5234d2dd2210afa00b8d48855ac4788aee788f28c5ba85b81b963537200000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000),
    (0x6e0892c342400955afb8eab5dcde6867825361a73cef741e185322c73edf226972cf4bef48ca018d795410e6bf58133012607f099b173f7807ae247e737f362be1009c2a845479763e10a08bfd89471bb57be046f106d968cced124f44e13dff22f725158e93fe19261ff9ff6cd986bdcc0644321d925142d88f90874a0e085710ec651e53511f3c5be4c9f5fff87b90c9cfc4ab960efda1fca7e2c1ac928aaaf529ccc36aea17aba74a3c5223e4e44969f8ebc1039b0d3de052a541b0a1a61ce2d28afecf0a4357c34eb2b3a9a9b007718d921e7ebfd9bb5492c1ac716619a8f3fddebff45f5a55e29982f1a0deb5d7527a7e42b4186ddfc, 241, 0x4000000000000000000000000000000000000000000000000000000000000e5d2520aaf1af112eb15c1e5481c0a3b36266741c8fbc1d62328eb3dffcc844b5d898a2b548cd39db97c353d6f58180ea95e35dd2a75a801e2ae856e8239a42a6632ad26a53b2b18c7e541402377e98532dcdc25e80aa71c5bc7e6a91a95272609a644d96d0df37a035a3e95effcfc3211d6ca60f5e7dbada08e690a998cab49a94ecac631f9505008ddfa614cb737097a02a9c716f1ee24427b1a0db76135de3f631790826576ff8be87211a258baaaced88bcb0c218232887d3e96dfac439551e2e7af0eb8693252807573ea72076f7c87e400000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000),
    (0x13307de09cc9eb3db900217aa6e911a8af99182518d74cea93a1ad5feccef78fb013dfae357018576f898a6e95cf7d6357a90310ec584ca2b9054c41618573f7098399f37c87a6e16f008c9ca571244ecc7234e3618e70e0cc468cc9e67dd7bb4d01c2fcd8a25fb7c746a5a1795ad0e52ae6806ce14c97530332a56d99c7acf1f2812148ae5e01df997701313119950a624a932fcfa52bec1d167d888196a524e3bab6902eb4cd674e015d97d2c7d8fed05aa244a8b492a803016288a5d2b9a07bba342c03cabb4c1bf2ed52c8500fa39a9a32f1c6f5b38b82cbef17809e0fd88834f9b99d05df32e9548450ed7c7584c8e833c8, 260, 0x80000000000000000000000000000000000000000000000000000000000000000ac9250e0dc7712f11ab4b045f410e3532eb8ad21299d6531cbcbe3983b400c24a9ecf186a152ec4eaf4825e43a6ffa962394aa8c4929c48b3dc3ac5a7fb4493fee69b6d78f91c4768772a5a7dd05f78e5668a3a96f6b314d671a1a0e33e25ff9edb50c2f58037fd67d3af6c5e07593149bb3591c9a403f5cf6ec923ba98d7b830a6869b6d78f91c4768772a5a7dd05f78e5668a3a96f6b314d671a1a0e33e25ff9edbdcbfdc0676dc34c70561e829e32dc22310725cab21ab7c95147ad69d94831be48800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000),
    (0xa47ff42220aaee8906f0d48abe029074e784dd96056c62dab0b885fb8cf661258ea2de521f03abee102b7f03d2a57213f3f94a494a863f9c36a854cd7957af9fefa31128423fe19e39a4d0acb58dc2b6be82e9e7bf14181d5c2a7c62134a967710a956e6a517325ae1ae57e7204e6c678b11a051d1bb50844c75bf36b0c22a3a259195990c9a097ed1e653605f78b6890a993b7272c1cee202e57c0f73c77bf3b0f17ff584d2a9e6c12c224f6b6985346000351a5a9f446da4ca17a6646c01df4049f11796ecfaaccdef6a80ea5349936fa4eb0df4da174a072cb1df28e52e076fbac53e3a2bd085a128494f61b9cdc, 276, 0x800000000000000000000000000000000000000000000000000000000000000000000103415f9978ef7560d10f44b5fb2e1d6e79047af37798d02302ab5287f7485d9c13663b72b1fe13936ee1ee57f32c679e5b95010a662f32f6a36e6c83fc922c95c5ae79ce2b7e5f50334388454f97785da50268f148c37dc286443397ee7eaa56bc045bd131f64d8bd7eaf7c449c9a27f2b65bc0a04947b565a22bef7fa697fcfa63f85e9333e780a4b6b7e5f50334388454f97785da50268f148c37dc286443397ee7eaa56bc045bd131f64d800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000),
    (0x64c2272bff3a6d32871063f3af112c470de96377055911b614b1ebb0d5cc86c2eef1f0c6061164c5dfb0b7e4ac4633e56bfc50b9608a5e71322ae963c6b25b4a743e7b6b1d126416a0e618c50b4fd9d75f71d1f4adc89e5d9dfbeecc3bdbcad8be8a5752a263c555711e62e0f3c576c92b00a52bebfcc57b168d07f01eed059ca8b47559a3b3c408554a67f50c8b112748d2a43b239253dd2eab9151e33460e5884fe37d0d773497a43fd67e8a3140c9c262ba2f981ae5c0537bb3ab14b764a8a2f357421bc26954f205c6d78f2a686e388e40639b5d37bf0686bb94dc93e2f4b67d4e606b3b9860c88dea0, 294, 0x2000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000f8c16233c8c697caf84545c86aa3933528fa8e6a556b79b9cb64c1732dfe533c27ded002c80000000000000000000000000000000000000000000000000000000000000000000000003c645d54d5d25404f64650db793ee147eff9b8b61697c945a2f71f0356fb2ff2fd7d091139800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x44727a2ec0e9ba49191243077a94feb9a6a1b2959bcdac29283cc8c7a616b98ddd5ff83d08e9e25faf5508bae62854118732c41197a9acfd5ac17ee660f34be2f86e6f9a8931a586aee459e05e0b2da2db4b66b61db2fb1b1d9bb4d375c00b9c57a5ac1472b3b33a1ed44dd308053b65fee78309b810627f8b05895fbb9849ed743ed4c59f07d77023be46c65dfc754e7ca31829596438b5f4c56108607a96e53e61a3dcf8733c9f81f2710b42c118c77861c56daf6eea40cf6ae0c1249db40c0828fd688f4a344fd8e71f295003004f6ead0073590dd47a82ab09cbb40e40c589b0d0834a0ddad260cfa13bdbd7131360f71ed35276f2cd6223494b896870dbe21a54ad120de0888bc0775669b78d3d9784c4c4042c7d678885fe0d4a627b86b26eceb4ad2f96e026906b904e98d776d2d67e100, 2, 0x2baaaaaaaa)],
   [(155514730, 0xa00aaa809)]⟩
def blkA022 : Blk := ⟨24, 1998, 16, 0x14f41db914d2b646fe9b10def7a9db517c41950af1f6b01eba4415db21598747f0b2340e5c2f4cfdb5b63b410c8069734626e70b5e8adc98ce6e6fc1bb82c9f15a7dd88f2e4301418b4e51adc1903a6f741e0ff1f40e9ecbc1739d411c9ee89551fa38dea94f4fd98e6107e77966c4bf2112eec3834aa061ec41cd78c7a802683a19a75a23fc906dc5e0bc410c57d7329ad3185e15964615ce2acba1de3d84a71672bdcf4bdd5661f61fc6a500e0cbc9771025519c832b91161d8a64335d95c9dbf73c41cba10777f2713728af2c52c2a24d57b5337e92be1a6f6f3bd3a276be7a48adb8cd16a57fca171d42f3aecd7f0a1f1351ba54f353cc03,
   [(0x5b965332f65b782a54bc47f329b5b67643fa9d31bdc76ffcd03d49ae804563ff7507f7f74c82dcdac3e9619772cdcd1f4c2f0e1b944edf7045bc5d4e343d0c551be4efb617e46b2af49d850d5ca407d22fb79530b09d94486ec628930b42bcc9a70db54f537c67365f7ff8e418d828bbf99fe944c016960a6417d52769b37b25969c665a46b627f726f407e8db31d670e0b4a0fcca987be1368e47475e955b5a586dd8206eccfa0a1979340dd0ffd300a25ba0ef20b34e70a59609c347e298494b91ba71f6f7b6630d976bdd5995f48a05d2ec76fcb093c425ae764ef26ce2cc5c40d7ae95f71319bc3b19072af37c79145488efdab3eabf8, 22, 0x800001dc7f4b4d2f2d361e770705739695c2c6cc5653a6d425cd9167427a5caf9894bcc5d3e1d944b76b35da),
    (0x7feaf8da29904bdfa4aab45343802d6a1e693d033a6067d64823295a8d36f2557425b2f55df266c187f0b189ede8626b21533572f3a839c742fd0163fb8dd622afcdf70295f5dc0b6f0b1492402e4746be581f407243655dfb5c64f1d39c7dc261d5ea34dd411c17b84b3b86fba83d8b4407f3c647c7f968c3d19f036325e13677f7dd5fde9fb0cf19a807877c32f65092eb7a47cfb099f60569ac692845ea1343c9478bbeaff8635ab8b464494cb4312c9a13582f1c7c47bc2c2712cca1f918e33c0883e41ca03c305befc352432a6d95dededd39ec114a1ccd418c0125562215dff784d3ce397cad40914476704035e0d758, 45, 0x80000000000391c5df02159c168317e52d1bbb7e7662488ca49eb694c11024b8faa5cfcc4aece730cdca73288d6e29615517ea64176a8a542f6fb30f559399f25e0cfbe3883538bed19181cbff464f6e9585cc57b00000000000),
    (0x57301380d692d55bcefae09f76145a17a36f7fa62ea2bdbc4decb93c00407efff55e62c927b977b4cdaae000a892ec6fea527441bf207c60082f33496986e5dfcb37849b4276dcafd1228430aaf67b23919206b630d78468e0db4cfc00623ef3fff016d51572ea110d2b3cbfa1b3a85f3d648e73ceb165ab64ee82082cf34364390b7a0d6d36c7d4a9a32e2568cc7d91af0ebfc3033630fe6fb54f744ddd9caa26583fef6258f95f20ce7a2e9bd4a8258c5c6931cf8a72d153aabb4b62f452ffb4ad9890f1dce95e0c59eb2d6c623cd3c96e525fbd8efb0b75f16173e24845cb1323fe09fa8173a196eb6a9c70, 70, 0x80000000000000000212712c7b686966ac55df9d3d563b477a52a198221769b562a8dc6e443d330235f9bb9b6e3a9d26a3d65cd8949bac566dcdac2da59f6ecf47cfa473ebdd9c9d877fb6348d735a257ea1d1d024c1e5d6d203cbbbcd725deb1a1810e248608660997a71f078c9db884547072831385b1a4a1f980000000000000000200000000000000000),
    (0x9d040022b4bda758423d020130937c1e9924b60c51c907476dd3f49e83e2c3a538caf9ec041cb3a1f0ff7869fd9ead387da08de7c915bd0e4e74632d4a45563941b6a9826e593dc8ac6d9582fea17d77db708632296ae6bf96190f4b2bfcf48fdd709e24c6e459dcc9e5b4488a15d89e2f250d578e9bb5c9100d44a2f01c0d3b6e054a94e663e3d0b1d20a1441bcf1aa0577b63ea4be5d8b71c3037e15c0be499622f998f03c42eadef01595f95f5acec55bcf2565781e12c479657b0e0816cfec5e88ee1c047cc5c0967cf2c7c67339d2d5f29411477a13b190dbfa6256ad8c90a1f4129b7d10, 93, 0x800000000000000000000002ebda7adb2729c6610ad2e55e97e91c8333bb006558d52af4ce3ffcc70df0e737db40e925562b1994536ee5edf1cf4347c686a83a4f11602e0059a3bb1bbcbcd2cd42beea4351fcc41a9991809ba9c18251591893f7765d42d1a6aa16adbbdd91e5bc95e4f99004ea4eadc0decd9fee1b6d8850350d87cbf5e711a958167afefb2e3a8cdd97ca3e38e7467dc000000000000000000000020000000000000000000000100000000000000000000000),
    (0x21b8504adf0fcf533f4b2b8990b062e60ef25c672200c5ca88f02cccf93b0e3428ca0802c542b1a591a6dd2334bc8f054fbc5202b2b7d9edf871c5e6e25dd989d227915e1dc3d801abe87a7537e2207ad60210d104d949ca3f5fcb7dc21fc353976b09168f96a771e1059f055a658d8740dd4f10b6f3b0f1ece5090e2f45fb01665bed24ffdd4396c87215052ce9a24ff4e9ca1991c703f63a6cbc17484a830aed0fe523d647cb7ead5749eb97d6ce5ab03dfc60de35d2620e132e0a5ed4a572bbd40174fa613cf7b692a88f1cda514b2eb9ab93aa67a722a4feb977a74e44fd519, 115, 0x80000000000000000000000000000bd83bd6e3e8dd6e2c3b5886079938f05b6a456315cad2bc541655094a23fb1f90f83255b831e1bebb54e3d6a48f80342ff52b9d411cad9a51750a8f358f98d11f4c9a45c5ed8681b4ca98dbe15632cfab8a78e9798b3571c33fdb938a0e83e1fd750b0dfa8881e8fd852e26c9e6cdf5fab07acf051ef083473f6e3c3307530fffb6dca7835b1bcc016e5f53f2377ded664b08ed15c9d0095733dbc756d888000000000000000000000000000100000000000000000000000000002000000000000000000000000000040000000000000000000000000000),
    (0xa67ae4d7e4928b2008880ffebdaa72ca92fd44998b51a8cea5b2ad11c73b60f0bf258fabc02f52062a2401a2421ef6c053133986ec06f0c9148584cfa2f26062cb18429009f109d8fd663089bbee6b16ae6717a2aacab586cd96c6fc38d868b19541948e435048dbe572253e3450c64b3da352fd5fe42be1608511a419844fde0c26caad8bbab9fc19c7d11d02e3b27f7de28c2a8583ea325fb8d5a5c2fb2c6f7a9f8009f141a31e758ee78fa8a46cd08d4c68c6acc427b51eb80d9ceb379fc17f477d105514927fb92452713c5ad6df2917af5f224dea6c0572d23, 139, 0x800000000000000000000000000000000010c8ccf236f9b99fc1d7b78f7416785c2c59eed90ca26bda8c044c5002a71585eaae222959988747aad6a0134af81b38975f0b6bd5f049cec1208e87ddd7a60c3f91397ee344be966519fdf8ea4a42ce961f46d4113177b97e5c2b758c120ceea81fe3d2b95fb29d33c5fa79e2fc4fc82e13ce76f5b11570beaab65fde124d44158b3b951a17e4909fd23accc1701f891724acfb721100a74d8f9f219749d6acd911722cac4441626068fda1ae21400000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000002000000000000000000000000000000000040000000000000000000000000000000000),
    (0x80c8265e4724f26e6019518a79960117e24c267978cd2ed1b65722afd8ff3d810e487d197363b1cfee2974183eccd1b56ee2a419d7b75e7801ed1651b6dc79e27f5dad20ffb39620b7fa7c7df3a0ed13a1b72961eaaeb5b499982ab3e71780ee8f5bc1bf2addc74289e7b6d7a24c0ac06551a0341aaa025e5dad341b941dca87604306a9fe5c0526dbcbb14344105f6883202c304b839f3d770593ccaabefcfa20069e8bdcb106a0757082a89d73257231567ff5f1d644a496d7d3826c051566d5a87a3cb1d93259041ac6af12a0f402a9363dc5ad74, 160, 0x80000000000000000000000000000000000000005fae9577ad70e7a6cafc0889daf31be498e6e0006eacb3e45688c30e3f4787ba0a83def46a06b51843099d25478a56ee38d46c462fad473c136faed18048e509a6317d6d90dca5499036be9920aa12208b8f794938b5ffe69df2d8786f9b697925d78dfc98ca9eb47df68703999097f107662b9acc83b7aeac0952ab31a4432273e6ab97cda24396b4fb7ae6680436a97d98dca631678c9eb81afb2b30ea40deca410180fdcf77728564930c73da28d6f747766d800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000),
    (0x1b7ef9031ab242d300713cd0daa36f11c668b9edcb2555ecd908636be92db3286693923c7151ab503f583b5f15d5d2042c3ffba1ac0186e68e4c1b86201ef920d015518e0b9a7759039b882d85510eeaf61315c3e03e45baed4b3d8c63ec797115bd1d5fb4c3efb91a56aff3c701ca1e46e17c274318e9b4a727159090bd0e64f20258793939bfae74c8807e5b590be7f4258abb6222fafe7e0eac3a262d37300fee1de00f87a29464b69258aea717b15f8512f513f6596dfc0b237ec5e764f78c19c17514238858a8ccd9efd95bb47b0, 183, 0x8000000000000000000000000000000000000000000000a9dd9cabf36ade786ff5fc9c11127f8d13061d0218da2e0e1877f3dce6cc10422cbbee805a8f9d12244823001a8c1c21d1acac997f6854ad957468dcf8f7d4202982df5c16cc50bc42ea7d247ec30acf835ceed4690b54e7a96cb3324225d29da050aa549f1009a99df88360485537d7ea34e47d6ab8a31eca2001fae7ee9f552e460d4b4c21c613c830f5818f71fc9cfe91b288b1867b981a4843207d5a2f67d5d338add50868cdced58ad9ae86bbf83f12865b3a36df00000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000100000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000),
    (0xc271de493df811db0984235b2c5d41b374352032e60dc07752ed9bacc8562f3c8e56582936233376684d3501e68f0b54c5503b19c578cf59b36cab7081ba054bc17d362e27ad6198911e23a8d508fe852783243662d81100a5f135571d1776ab1e533d1b6254d16f7eda1b61a5026888067e01b8465691df1a9eaa2eddf6d629eef8d7b61581908ac3d3f20fbbb5bc32fe1b76a35592e13589ed6df47c307fc307a685616e98a4fbffc34b1b264d28827114c92a33bdc5316fa1de24d8846b99d8ca525a78ce2198ab7670, 202, 0x800000000000000000000000000000000000000000000000002447a68493e8194fc1e3a4e92b67e1541fff84920b8ec4ec76d200ed7a4b8377aa59bfc842020059a0f0754382b1de16a7b3d880776f6f53f163c99618e2d03aba64633109f4e9435131963b5b019b4c722fdf49a2ea72c85f3e4bfbef02cafa04c13762f2b5c7362db36ecacacd9cfafa8f5ca4969bb21b09cb40eaf3cb3d797d9b655709bfdc07ac39ce639b52d3da2cc2b360b899e2bff800edd6c14d2a4a1c44498df86eeb8e7a50e2de9a1c7e36db80000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000),
    (0x723f96655cef58bd631776f4d9b1cfc68113292809012170b9d0fea67b843d6b86850a618ec6f198610b78631ec3b58f8f495cfbc5f3005eeb51123e03c99642ac413dc86b0660758426d78d9847152daa6f9f2a485ad1726202f30387fb29b34d78df2d6dd2956681c2816b85d38c49b96c61894c62d28a16575b1cfe878ad8178eb26c9b420f2c5f52ef6433c9a12990161ecb435af1d5d8a629fab6313d54fb575e62c372f6504be80978d90eecb11a3f22792ce68ca7b428257e303eb5103cae3e30fe70, 224, 0x800000000000000000000000000000000000000000000000000000007bd2faeaf05c1df79372dfc00d72daa88c6a8c2486849ae6c65a6600828cab333f057919d55118ee2619902dc55b081f6f254e015992e70b7247ea5f8221eed3e43cf9ec1abb904cc1e1d347ef070232092da65b823561d7ccf0b60c39801e8852ee5af28858e867caea2f1ff6b4c4f2464f7fcb162c7c57e66fd27ff3d01782ac46fccaa300ce0c72bf25abc908efb7384ffdc2cc8f3ae5bde7ed5a40119ba9784e46d96425e6ef800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000),
    (0x38870b54b77a47052da47ec6aa0e57a58ae505610a8426632fc93a276862910cc6f6356d91462172df20fed1b4e1daf4293495043a7c81fa6a7d787f008e1198c207c253dbc30c3f49c292da86cf9d36a0a67406399624f3fcf1d19a0cc0546842b0ce5244ced454c0b808b70f9fe5e5dfac6d51990b53f5bf93732b528c6d96cbc38ea5fc049396478cccacc7f7ec07a2355b7f8074ff1dce8b3038318e7737b7d6bbeeaa1ade53b7c81f9ce0791111d7ecd30e1b5e6eaea36c75e9d43b9c7ab0, 243, 0x8000000000000000000000000000000000000000000000000000000000000bb2ebb56c9da6d85a4bf73cf3d8bc0b0aec2081f88cb494684ecaaa4645d92679141c7066e311aa9a0d38f68c2a6473041d090400aa360b2f485b331b2cbad34a67fe05f3fe13ba4cf59582038b8c27aa9ed06222fba97621e1b7d924de0c27e6918c52968e6b91c68aba0e2ce6ea6a3ef2982db15c731e4a6bfea96d715dfa09218da49c6070d8220ee98b4ab179f2d91286d5d8a67b35e0000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000),
    (0x1bc940e3bc089a60d9d709a8a99355becfa81207e850e76d04fbbaea6292cf00d7a6ffa7e588fa914b32abec45a4e95695fe78f62c36ac7141550dc61414dbb619ad5a98c9b1f185efe44f66fd77e234f771a765019553f2f1bfe039fa4c2cfd801fb80d43b37bec9ba3e07610c59007041640c95eb3897b33402ad4a1c127a1ca9cf0f5298e41f220b4cccab19017146e0f92abdd916ce04db8a34aeeed17d6c7fa4d3c0d83549b3fc8f4220375169f4f69b575e1d8c151d19cde5c08, 258, 0x80000000000000000000000000000000000000000000000000000000000000000b5a73033a8d7aa34483f21e9c5abab24fe76f589c2b82d22cba8c707e6c142cda9517650e9c47cd52f4aa09ba9d136ee1126c59668da79971e21a68b04311278aa512f688b0166276fa965ba7930f7922bcedf41c99ddec80bbd09ecc087a7351ef6f790e18be8923de4ce4bb7901c868abb1ec85c88c01eda5f1ea64a23231b7a0000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000),
    (0x7bcc8479ac6db45f3323747f0b0cd78c80594b4c799e9135803cc734037a7b95619a6a0a985f0c023dd4ff90812faf9bededd892a031186150d11c061b8847768d1d464922f5f9bd8b77c3474aa29948731e6782b112f1a0dcff485573617d7428662fb7f3608401eb235561ee81d6f83792d3814608682a01f083a3eb20b49e52b7982bc177af55ee31a6e3e3e3c62ac0af91dc77f5b21c056beaa4fe8d99a4f6a51926bbd11ffc7ace70c85d43c3ddde361e6103b79dc8, 278, 0x8000000000000000000000000000000000000000000000000000000000000000000001654e93b04bf4e0065b10e37d0c40c87d7515ea292436204189d8f00b9b7ca11171291410f3662e399fcc09da49cdfdbff1c1ed987555d8feedb5fec57e692b123bc6a312a63967492c425a32cf72e5ca90383c2c70724ccc0609c0e723ec4c775a99ff46d45ca2d7800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000),
    (0xbfeee31f5959f1b07309d57a0dc950d38ee6569f6ced5e2e6cbb7088da90bba05f7f9b3571bdca2ae19cb4b917cc18488b74f70a930da9738037df130b2611ddcf13de9c64e38e9bc1b27850e3ffc78960cb674ef5fdebf47593d98667d9c8aa013b58e605eb0bb4df9b1fd761a25ae319f0e24168f5701762dd1b9fc2e5a66c518796dd64932362ad6b69707eee9665fada8a5eec94112a00358736b457c1e1f6644744a8884510cccf47d4593a6099c9e93fbe4bc9034804212b28a7438a7d1e00ab9efb3c0b70dbaa9ce426e73d902ae922375e8953138b39c5dcffd10b88f0f262424be03ccf12c73c9fc32da888cf32a6ad45db216938042fcdc0, 2, 0x9eaaaaaa)],
   [(210518308, 0x2a808820)]⟩
def blkA121 : Blk := ⟨16, 2510, 10, 0x18c16fa3210cb6f58e7fcae50d85,
   [(0x1fc85bbfcbcadf020363840ed0, 20, 0x800005e14a5e14a284bed12a2d12a2d12a21d435280c8a62a9),
    (0x13d83a48c68763ef0, 38, 0x80000000024c4c8a7819313229e065fe1dc38449205c6b75248171add49205c6b76d2177d3c3e6802e738e000000000),
    (0x74e2590, 56, 0x800000000000006d1f80525331ed6d1f80525331edec53264c0d99ff6879f30519560d6879f30519560d6879f30519560de7ad98fed3be1f8000000000000080000000000000),
    (0x115c7bd002f7f2e0403ba2f857e3a646c0, 4, 0x8663bbb888)],
   []⟩
def blkA222 : Blk := ⟨26, 2710, 16, 0x1,
   [],
   [(62920704, 0xaa828a)]⟩
def oneA : Blk := ⟨0, 0, 14, 0x3c2a21a64ff28ae460d612ccd338d04b796a8c31bc7d62a2502925ab5b58dafec1dba9022dc109fe4a36266262932d37422ba31610df51a257882c3da01801b00377bb4b03e57282dc64dd53cb4c779ec24c7632636c24ec06c013204c9a0d0e63af34fd38f5f7674e4c0440f10635068dd3450d3f,
   [(0x149d2abae383e4a5b9e9e39b713d5393a335ea83aceb9513a6dd2e9fe1cb05213e49207740c78dee69f4c0e2fa680bb1fcc449a0ad2d94dad3e7de7f878a2c88b0168c9fc8c0b57cb26c399eeee3c7dd51b7d2ee86821b0913c6f185d099b5a8406ca42e31c1a740cb33af745977107a78e550e8, 22, 0x8000023f498503a9dd3908afa75a032d0a9cdc292ad47734be8fd0a91bab8805cc2ef7268f036),
    (0x6fc728fd55d3a95979f735668e8a418cd185a53a1b7df1e41dccd21a6b00b2ba62eb35d78e8d207d7d71f6d5296912bf3e7f6978a1ae2b078b543fd36a954cd06b7063cceaaf225e26df2fb0fffd15346405f61cbfb828eaaf3131c887b29c9bd87074b80836082f1d750d2034ab8, 43, 0x20000000000486207bb120979176a8e66c2c9cf38411f5dfb0cb9f37facbedc1c87ea97ae07100bf19adf39d03d56e91ec92ea19493256b6060baf4095e81456e379b0717dd5c0000000000),
    (0x8c87d01a56bdf37a342aeabf55a03c3818769cd49c6b093d7437931fc2511918b110a65df07e3c7a10399b56f3642b8b6bbd1ec87180ea47eb20e99d6556d1502fd55e1466199995099c14a62d87df2cbc3c173ebef8756d7b54fbb96ec604f25f55d73686a2a2879f0, 61, 0x2000000000000001636d1e1ffd675cc6926edea1172b0947c2bc35577a3531a3d29bb7e6f7ec8d093554c7e7af875797a2ac7705b653104492b17ce6a26d0372f7232533cc8c753cd5e89ae3074e337609faa1d6f8e057d4d417859a000000000000001000000000000000),
    (0x729c2b667b4fe04210ed76092da1f66432977958cf2406548a68fc8f79005f8867d04d90f76ff9a8df806f9169e29f0c5b958574e57a205e4aac7b2ac4729797fb67f8c52a2b8d1d10075a02eda8c22feff7c5c1959564b91f42a291bbdb4c91d938cdc3489, 77, 0x20000000000000000000e43fccf9f5f02d6dcbc81809e684f8fe438014c16d2933b27597f762309eb153dfa873964dac96e44e4b6a318f9a1b884c64cf01fd7845b40fad86f8fa0875f0ea31099b2937345de029aecd4ce23a921821a74ba96869cf1bbc02d71a03ba684000000000000000000200000000000000000010000000000000000000),
    (0x6d9850703b408e6cb705489a30d0ab5a8e6f183de64089388268f478afe998fb7e05e36f0b8d2876d9861db422143fe9b239a25b6543f0f5ab8c10f82066b86455593cd55c7dfe7daac021afca247275175eacb406e2ba382d018ef16f2fe6bf9c57, 91, 0x200000000000000000000003857cc021983b665dd386444ddba8f7fe3ce985ad933ef882446696509a8cb4eb38d27fa95d42f7abad37a3708e3a55468264b8304c8f289f89ed3d390a256137de0be876f8107a8648ab78872aecae9dfb7453fd16e4f29c1da254edea7e843609dd6ec5075a8000000000000000000000100000000000000000000002000000000000000000000040000000000000000000000),
    (0x26b565b77bb8a9e9ebcc8099c21c2e728bc229f02671b17ac123d94bc89445d27496da37f6219f20a5457fda813843cb9fd9083397b95f7160d027c832a6adbd2bf79ae9dcab6f2d91ae3502202221be37736b939fe8dfc36510565379870, 106, 0x800000000000000000000000001c9936106f918367c156699a8eca8f2d93fc913b634df649e3bdece6ab25bef9b363d9777bfac67aaa351ece2636861c609b49686f9b102f5cecabb8e783231753e67951a8f67131b430e304da4b437d44f25cda0f1f3b7ad4e63fe803a8f987422843e6344913c67b8f6000000000000000000000000008000000000000000000000000020000000000000000000000000080000000000000000000000000200000000000000000000000000),
    (0x179e5defdb381f289dd9d22cddace6fcfe4aa6e95293558a60dcafc6c3efbfbb99b78061627ab007a21e7a8435858c9307624ea3906d7bb4edd208969a6f751b12dbb4774860a11ef6c2ba3fe0838e5df0ac324adafdc58718bb0, 122, 0x80000000000000000000000000000028e92d6c790cf2c5d13d7d783ac2a2433b33df24dc2f174f88149a8369216b1e72a71651ef09fef1e3571d0d11182f489c1d73ee2ac1013743d784a1e0264e79c051d631f529d810d09a1a64d57a44e0eb9f71560809ba1ebc250f02c2f5dc137036e85e8001c389d2cd81800000000000000000000000000000200000000000000000000000000000080000000000000000000000000000020000000000000000000000000000008000000000000000000000000000002000000000000000000000000000000),
    (0x1d8396352a71bf34eaea95d61018dc97e14940ff7a8df62e983af8b8acc98f3aa014a02d2a31685de585954a2fcaf91bd1cfb7bdea3840dd19c708ebfcff02a00a034228a3369ba78eacda4d3d6325843ad21cc5e842f, 138, 0x800000000000000000000000000000000014ff45f510994316fd53d95df71851453449be02de925db57137bd54c9e8ac40b6db61785f1481c50bbb0eaf9206b51dac8c5f5ec194839e53e52dbcb7971c09209fc79d081bf7480cb5ef52e9d5b15add6bdd8fd6cc9a0ca41cf29f296de5bcb8e04904fe3ce8420000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000),
    (0x88aaca205f52cd9798d3884926faf3426d0bf7e3ccd32cb49922504bafbce7cd135540aa1a3460fa8099dd37fb202d0cc7a2a971d0b764a8dbb9bbf8a3e90c7d5276bb7c3f5cfc4a73c0d033c1249d2b7df71, 152, 0x800000000000000000000000000000000000002ff86a0fbe75c4fed73d7972ee30e5a92cb25ce20ccfec953ac0b9ecb0683ce44d6af0b488482b97b50a086aab042238858d334f93513dbeb280000000000000000000000000000000000000aa1a4df96ca0e88304c3e039b09a9cbf4f301f8000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000),
    (0x9e4f09fab3ebdb2aee2db383e306cc09dea61f0339563219e7f7f1bee268f22b932a726f35ded22c249ccd0ad1eb8bccd809d9b6c05dc773032aa124bbd45f0c806ef1e83fffb088e7b7c0808eb6d0, 166, 0x800000000000000000000000000000000000000001f8e3d3ac00a6d47bdccdef4ecee329efd96f000344a7ee2bbd68664d81ccfc15d7146b950aeb32bb0efc4eb85474984f18d94b12f80a1af22b31162226d48000000000000000000000000000000000000000020000000000000000000000000000000000000000080000000000000000000000000000000000000000200000000000000000000000000000000000000000800000000000000000000000000000000000000002000000000000000000000000000000000000000008000000000000000000000000000000000000000020000000000000000000000000000000000000000080000000000000000000000000000000000000000200000000000000000000000000000000000000000),
    (0x178065a2fee8782025fde583a36e85aee264ab3802b2196078907a65586298d2cf61137206432e8218f3ca181a7aaed05b836083394eeacde13650c5f7d0c35ad2d7751681bc96ed09723584a62baeec7ada2ea53936365636451a292a3eb02b1ae5ca5ff9ce2f9179035b767485d593754f501d5c73e90, 4, 0x84f88888888888)], []⟩
def rowTabA : Nat := 0xc560000098e00000000000000000000000000000a8200000000000000000000000000000000000007820000000004e00000000003200c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004c40000000002f60c360000096e00000000000000000000000000000a82000000000000000000000000000000000000075c0000000004a80000000002cc0c76000009ae00000000000000000000000000000a6e00000000000000000000000000000000000007360000000004e00000000002a20c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0c76000009ae00000000000000000000000000000a82000000000000000000000000000000000000071000000000048c0000000002780c160000094e00000000000000000000000000000a5a00000000000000000000000000000000000006ea0000000004e000000000024e0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004700000000002240bf60000092e00000000000000000000000000000a4600000000000000000000000000000000000006c40000000004540000000001fa0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004380000000001d00c76000009ae00000000000000000000000000000a32000000000000000000000000000000000000069e0000000004e000000000034a0c76000009ae00000000000000000000000000000a1e00000000000000000000000000000000000006780000000004e00000000001a60c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0bd6000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0bb60000090e00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a800000000041c00000000017c0b96000008ee00000000000000000000000000000a8200000000000000000000000000000000000006520000000004e000000000034a0b76000008ce00000000000000000000000000000a82000000000000000000000000000000000000062c0000000004e00000000001520b56000008ae00000000000000000000000000000a8200000000000000000000000000000000000006060000000004000000000001280c760000088e00000000000000000000000000000a0a00000000000000000000000000000000000005e00000000004e00000000000fe0b360000086e000000000000000000000000000009f600000000000000000000000000000000000005ba0000000003e40000000000d40c760000084e00000000000000000000000000000a8200000000000000000000000000000000000005940000000003c80000000000aa0b16000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0af60000082e00000000000000000000000000000a82000000000000000000000000000000000000056e0000000003ac0000000000800ad60000080e000000000000000000000000000009e200000000000000000000000000000000000005480000000003900000000000560ab6000007ee00000000000000000000000000000a8200000000000000000000000000000000000005220000000004e000000000002c0a96000007ce000000000000000000000000000009ce00000000000000000000000000000000000004fc000000000374000000000002
def colTabA : Nat := 0xe0380000000024000000000011001a004de07800000000480000000000240030009340d000000000900000000000400058011781e0000000010000000000007800d0020f03c0000000024000000000012001a0051e078000000004800000000001c0028007b00c00000000070000000000034006800e781e00000000120000000000090009001ab02c000000001800000000000c00100031e0780000000048000000000024001c005bc0f0000000005000000000002c0068014781e0000000008000000000005000d0014f03c0000000024000000000012001a005140780000000048000000000024003400a240a000000000900000000000480068014781e00000000120000000000090006001280240000000024000000000009001a0050e0400000000048000000000010003400418070000000009000000000001c0028007780c0000000006000000000003000d000c5014000000000800000000000500080015e0200000000048000000000008000c002100f000000000900000000000480068014180600000000120000000000018002000620080000000004000000000002000200082008000000004800000000000200340008000000000000000000000000000000000
def valTabA : Nat := 0x80b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080028804902000a20124080028804902000a2012408005406f3c2001501bcf07fface0fc01ffeb383f007fface0fc01ffeb383f007fface0fc01ffeb383f0080046b562820011ad58a08005455864200151561907ffe607ca81fff981f2a080000000002000000000080028804902000a20124080028804902000a2012408005406f3c2001501bcf07fface0fc01ffeb383f007fface0fc01ffeb383f007fface0fc01ffeb383f0080046b562820011ad58a08005455864200151561907ffe607ca81fff981f2a08000000000200000000008005406f3c2001501bcf08005406f3c2001501bcf08011dbc0d4200476f03507ff2ae64cc1ffcab993307ff2ae64cc1ffcab993307ff2ae64cc1ffcab99330800f14473c2003c511cf0800b9832502002e60c9407ffbcda1781ffef3685e08000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f8910208000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f8910208000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f89102080000000002000000000080046b562820011ad58a080046b562820011ad58a0800f14473c2003c511cf07ff2fe4a781ffcbf929e07ff2fe4a781ffcbf929e07ff2fe4a781ffcbf929e080117af00420045ebc010800f1a2d0c2003c68b4307ffb4678941ffed19e250800000000020000000000800545586420015156190800545586420015156190800b9832502002e60c9407ff2a598541ffca9661507ff2a598541ffca9661507ff2a598541ffca966150800f1a2d0c2003c68b4308011ec53ec20047b14fb07ffbca99201ffef2a64808000000000200000000007ffe607ca81fff981f2a07ffe607ca81fff981f2a07ffbcda1781ffef3685e08003e244082000f8910208003e244082000f8910208003e244082000f8910207ffb4678941ffed19e2507ffbca99201ffef2a64808001d38964200074e2590824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e082933ce124200b191a500825adf46101ffd01b38b0825b4054e41ffd19f740082341940ec1ff350324207fede3b0641ffb78ec1907fec314eb81ffb0c53ae07fcb46b7541ff2d1add50827c8b20e820056caa4107fb13abb841fec4eaee10827eca5f842005fc79e807fb031a0fc1fec0c683f07fc886031c1ff22180c70828070e88c2006661c2a07fc805e3bc1ff20178ef07fe53494881ff94d252207fe6e77db81ff9b9df6e0825adf46101ffd01b38b082d62bca90201bd4d4ab0826fe58bb020024344f30827bb1eeec2005365dc207f09ba25541fc26e89550802813ac90200a04eb2407fb66f28c41fed9bca310821d71e4781feda65b2507fd87b447c1ff61ed11f08246ad36201ff7f52f8f07fd9a425041ff66909410800a29d23020028a748c081dc6dfa001fdd65608707fc94809cc1ff252027307ff103dda81ffc40f76a07fe6e77db81ff9b9df6e0825b4054e41ffd19f7400826fe58bb020024344f3082d6a9e6ac201bf45bb20827b99bab820053050b5080290b5534200a42d54d07f089ca0a41fc227282907fb6292b9c1fed8a4ae70821dba29cc1fedb86c7a07fd9ea0d1e1ff67a8347881dba8186c1fdd33e82207fd77c0d7e1ff5df035f87fc94d8f241ff25363c908247ca99201ff83c884f08009c9565c200272559707ff104ecb01ffc413b2c07fe6e77db81ff9b9df6e082341940ec1ff35032420827bb1eeec2005365dc20827b99bab820053050b508296de6b84200c017ce807fa0aec5881fe82bb16207fa18082d01fe86020b407ff7ed73141ffdfb5cc5081d15509cc1fda9f247a0800b53c0fc2002d4f03f081efc9a7a41fe23c4bf00800bf5e3d02002fd78f407ff8d6d9381ffe35b64e081eed431bc1fe1feee7607ff95677341ffe559dcd07fe52fd57c1ff94bf55f0824dbff59c1ff9b9df6e07fede3b0641ffb78ec1907f09ba25541fc26e8955080290b5534200a42d54d07fa0aec5881fe82bb162084b9eeb7282094c58fd1080978b5a2c1f8c2cb8920825ecada401ffdfc9897080526ba4e020149ae938082aeb846c02011f7f3b707f1c4831a81fc7120c6a081cadacc981fd900952d0822fb979e81ff23840810816b766ee4205add9bb90824f5b03681ffa20a2e10824707ea001ff80bdc870824dbff59c1ff9b9df6e07fec314eb81ffb0c53ae0802813ac90200a04eb2407f089ca0a41fc227282907fa18082d01fe86020b4080978b5a2c1f8c2cb892084ba0f58202094cdb80f082607184341ffe66431408050430328201410c0ca081ccbe25141fd9796b4c0816a29b7e0205a8a6df8082b07bdc4c201268d91a082505c51301ffa60f65307f1b2e042c1fc6cb810b082304f65ec1ff25dbb8208246e476481ff802ff990824dbff59c1ff9b9df6e07fcb46b7541ff2d1add507fb66f28c41fed9bca3107fb6292b9c1fed8a4ae707ff7ed73141ffdfb5cc50825ecada401ffdfc9897082607184341ffe6643140829934e890200c971c2b07fa37765201fe8ddd94808279b715642004b7a76007fd45b3a781ff516ce9e0827ae3d00c200502d60a0825453bd401ffb5ed15707fd2a4b2e01ff4a92cb808254fdbc241ffb8951100823eb20d281ff5f6655107fe6e77db81ff9b9df6e0827c8b20e820056caa410821d71e4781feda65b250821dba29cc1fedb86c7a081d15509cc1fda9f247a080526ba4e020149ae93808050430328201410c0ca07fa37765201fe8ddd94808342bd15d82036f9277d07f9610910c1fe5842443082eb69a1802021244a6707f94676f741fe519dbdd07fc47708fc1ff11dc23f082eddfd6c42021c1d7b807fc348568c1ff0d215a307fee56189c1ffb9586270824dbff59c1ff9b9df6e07fb13abb841fec4eaee107fd87b447c1ff61ed11f07fd9ea0d1e1ff67a83478800b53c0fc2002d4f03f082aeb846c02011f7f3b7081ccbe25141fd9796b4c08279b715642004b7a76007f9610910c1fe584244308323db64e4202f40bb4007eda8ee9641fb6a3ba59081e8c471c21fe07afe77882f3abe780202334dbe708081c3b588202070ed62081dc2165681fdd523b610824b562a741ff91f6ca407fe6e77db81ff9b9df6e0827eca5f842005fc79e808246ad36201ff7f52f8f081dba8186c1fdd33e822081efc9a7a41fe23c4bf007f1c4831a81fc7120c6a0816a29b7e0205a8a6df807fd45b3a781ff516ce9e082eb69a1802021244a6707eda8ee9641fb6a3ba590843319f4f42073105f4408082bd56b82020af55ae07f1c3463b01fc70d18ec08174a92f441fc3742dd80806cd239c4201b348e7107fe4a3141c1ff928c5070824dbff59c1ff9b9df6e07fb031a0fc1fec0c683f07fd9a425041ff669094107fd77c0d7e1ff5df035f8800bf5e3d02002fd78f4081cadacc981fd900952d082b07bdc4c201268d91a0827ae3d00c200502d60a07f94676f741fe519dbdd081e8c471c21fe07afe7788082bd56b82020af55ae08326496174202fdc3a64081dbf738901fdd47b02b07ed7cc33701fb5f30cdc082f4d33cf820237eb1450824b3665fc1ff9177b860824dbff59c1ff9b9df6e07fc886031c1ff22180c70800a29d23020028a748c07fc94d8f241ff25363c907ff8d6d9381ffe35b64e0822fb979e81ff2384081082505c51301ffa60f6530825453bd401ffb5ed15707fc47708fc1ff11dc23f082f3abe780202334dbe707f1c3463b01fc70d18ec081dbf738901fdd47b02b083174390c8202c1ac6390806caf7250201b2bdc94081b3501cfc1fd31de94608251b817201ffab7e7cf07fe6e77db81ff9b9df6e0828070e88c2006661c2a081dc6dfa001fdd65608708247ca99201ff83c884f081eed431bc1fe1feee760816b766ee4205add9bb907f1b2e042c1fc6cb810b07fd2a4b2e01ff4a92cb8082eddfd6c42021c1d7b808081c3b588202070ed6208174a92f441fc3742dd807ed7cc33701fb5f30cdc0806caf7250201b2bdc9408435dc80cc2073c1023a07f1abadd501fc6aeb75407fe4cb0bec1ff932c2fb0824dbff59c1ff9b9df6e07fc805e3bc1ff20178ef07fc94809cc1ff252027308009c9565c200272559707ff95677341ffe559dcd0824f5b03681ffa20a2e1082304f65ec1ff25dbb8208254fdbc241ffb89511007fc348568c1ff0d215a3081dc2165681fdd523b610806cd239c4201b348e71082f4d33cf820237eb145081b3501cfc1fd31de94607f1abadd501fc6aeb75408317cc6298202c3cfaad08251a266d01ffab27bbb0824dbff59c1ff9b9df6e07fe53494881ff94d252207ff103dda81ffc40f76a07ff104ecb01ffc413b2c07fe52fd57c1ff94bf55f0824707ea001ff80bdc8708246e476481ff802ff990823eb20d281ff5f6655107fee56189c1ffb9586270824b562a741ff91f6ca407fe4a3141c1ff928c5070824b3665fc1ff9177b8608251b817201ffab7e7cf07fe4cb0bec1ff932c2fb08251a266d01ffab27bbb082565530841ffbdf2e28081b3a96c761ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b07fed76112c1ffb5d844b080d08fbed11ffb5d844b07fed76112c1ffb5d844b0822505c7422017b49afe081a57870ba1ff7d1455c07fd6ede7561ff5bb79d5880106e51e020041b947807fd6ede7561ff5bb79d5880182c23e020060b08f8081bf8969381ffe55837b881acd6d4661ff9a8de470816088bd3e1fe695587d081a92a13b21ff8bdae1a081a57870ba1ff7d1455c081acd6d4661ff9a8de47081d8f8da4e2004b15fc1080106e51e020041b947807fcb1b4eaa1ff2c6d3aa880182c23e020060b08f8081a92a13b21ff8bdae1a080f45dd369200451097107fed76112c1ffb5d844b081a57870ba1ff7d1455c082a6ae744e20381ec64107ffc5812401fff16049007f5e5ba5841fd796e96107ffc5812401fff1604900800e4976602003925d9808171a228861feadbb34f08181104e061feeb73caf081bfa6b7f61ffe5cd72b08145b635e21fdfe0b6a6082655f04462027caea3f0819964645a1ff4cc42440818e265da21ff1fcc09607f44c0ed741fd1303b5d08039701204200e5c048107fe0933d7c1ff824cf5f081a1def67a1ff6eae6cc080c299d8011ff7e00a97081b3a96c761ffb5d844b07fd6ede7561ff5bb79d587ffc5812401fff160490081d987c22a2004d519b8081d69eb11220041ad572081d987c22a2004d519b8081c8774efe200090fced07fda5744981ff695d12607fee8929a81ffba24a6a0800f6e7a7c2003db9e9f07fa7d0a7d81fe9f429f607ffc5812401fff16049007fee8929a81ffba24a6a07fd97d22f81ff65f48be081d69eb11220041ad57208183943c5c1fef583844881c8774efe200090fced07fa7d0a7d81fe9f429f6080b98837b11ff59ba283081b3a96c761ffb5d844b080106e51e020041b947807f5e5ba5841fd796e961081d69eb11220041ad572083563c703e206402453d081d69eb11220041ad572081db7699b6200550cf9b0800c01ced420030073b507fea0ec8681ffa83b21a07fed34f3fc1ffb4d3cff07f5e2f1c981fd78bc72607f44c0ed741fd1303b5d0802a33abec200a8ceafb07ffe1341ec1fff84d07b081ac0845be1ff9753a9d0811bded1521fd56add82081eb2d1e9220093e70d207ffb16f9b01ffec5be6c080cae017851ff9f19a78081b3a96c761ffb5d844b07fd6ede7561ff5bb79d587ffc5812401fff160490081d987c22a2004d519b8081d69eb11220041ad572081d987c22a2004d519b8081c8774efe200090fced07fda5744981ff695d12607fee8929a81ffba24a6a0800f6e7a7c2003db9e9f07fa7d0a7d81fe9f429f607ffc5812401fff16049007fee8929a81ffba24a6a07fd97d22f81ff65f48be081d69eb11220041ad57208183943c5c1fef583844881c8774efe200090fced07fa7d0a7d81fe9f429f6080b98837b11ff59ba283081b3a96c761ffb5d844b080182c23e020060b08f80800e4976602003925d98081c8774efe200090fced081db7699b6200550cf9b081c8774efe200090fced081f9281ec6200cbd30df07fe4c197c81ff93065f207fe2a4f80c1ff8a93e0307fd5bac8281ff56eb20a07f875567e81fe1d559fa07fe0933d7c1ff824cf5f07ff32dbad01ffccb6eb407ff85654c81ffe159532081eb2d1e9220093e70d208174e7137e1febacee0d081cc1e008a20017aa95007fc26dabe01ff09b6af8080d234a50d1ffbc6bdda07fed76112c1ffb5d844b081bf8969381ffe55837b88171a228861feadbb34f07fda5744981ff695d1260800c01ced420030073b507fda5744981ff695d12607fe4c197c81ff93065f2081d179bd2a2002d19878081bf51390a1ffe4777700819cf0208e1ff5af3151081df8ac806200655db2f08171a228861feadbb34f081bf51390a1ffe477770081cd0b30582001b5f5438800c01ced420030073b507fe75ae4e41ff9d6b93907fe4c197c81ff93065f2081df8ac806200655db2f080df2ebe111fff05441b07fed76112c1ffb5d844b081acd6d4661ff9a8de4708181104e061feeb73caf07fee8929a81ffba24a6a07fea0ec8681ffa83b21a07fee8929a81ffba24a6a07fe2a4f80c1ff8a93e03081bf51390a1ffe477770081c86fd05620008f1d43081b8f409e21ffcb02ba6081d61c2baa2003fa34180819964645a1ff4cc4244081b3e3f7921ffb6c2712081bb0729fe1ffd34f3ad0802a33abec200a8ceafb07fd9d250bc1ff674942f07ff32dbad01ffccb6eb40819fd206721ff667aaca080cf8e01411ffb1d14e707fed76112c1ffb5d844b0816088bd3e1fe695587d081bfa6b7f61ffe5cd72b0800f6e7a7c2003db9e9f07fed34f3fc1ffb4d3cff0800f6e7a7c2003db9e9f07fd5bac8281ff56eb20a0819cf0208e1ff5af3151081b8f409e21ffcb02ba608211a4f2722012dc65ca0819c33e66a1ff58022c8081bfa6b7f61ffe5cd72b081b8f409e21ffcb02ba60817f898f961fee558d1307fed34f3fc1ffb4d3cff07fe98390901ffa60e42407fd5bac8281ff56eb20a0819c33e66a1ff58022c8080a83fb10d1ff14980da07fed76112c1ffb5d844b081a92a13b21ff8bdae1a08145b635e21fdfe0b6a607fa7d0a7d81fe9f429f607f5e2f1c981fd78bc72607fa7d0a7d81fe9f429f607f875567e81fe1d559fa081df8ac806200655db2f081d61c2baa2003fa34180819c33e66a1ff58022c8082b7bf497a203c62fb8c081a1def67a1ff6eae6cc0819fd206721ff667aaca081cab1433620011f79fb07ffb16f9b01ffec5be6c08057cc90542015f3241507fc26dabe01ff09b6af808201bb566a200ee1fec8080ee7733ed2002d7619207fed76112c1ffb5d844b081a57870ba1ff7d1455c082655f04462027caea3f07ffc5812401fff16049007f44c0ed741fd1303b5d07ffc5812401fff16049007fe0933d7c1ff824cf5f08171a228861feadbb34f0819964645a1ff4cc4244081bfa6b7f61ffe5cd72b081a1def67a1ff6eae6cc082a6ae744e20381ec64108181104e061feeb73caf0818e265da21ff1fcc09607f5e5ba5841fd796e96108039701204200e5c04810800e4976602003925d9808145b635e21fdfe0b6a6080c299d8011ff7e00a9707fed76112c1ffb5d844b081acd6d4661ff9a8de470819964645a1ff4cc424407fee8929a81ffba24a6a0802a33abec200a8ceafb07fee8929a81ffba24a6a07ff32dbad01ffccb6eb4081bf51390a1ffe477770081b3e3f7921ffb6c2712081b8f409e21ffcb02ba60819fd206721ff667aaca08181104e061feeb73caf081c86fd05620008f1d43081bb0729fe1ffd34f3ad07fea0ec8681ffa83b21a07fd9d250bc1ff674942f07fe2a4f80c1ff8a93e03081d61c2baa2003fa3418080cf8e01411ffb1d14e707fed76112c1ffb5d844b081d8f8da4e2004b15fc10818e265da21ff1fcc09607fd97d22f81ff65f48be07ffe1341ec1fff84d07b07fd97d22f81ff65f48be07ff85654c81ffe159532081cd0b30582001b5f543881bb0729fe1ffd34f3ad0817f898f961fee558d13081cab1433620011f79fb0818e265da21ff1fcc096081bb0729fe1ffd34f3ad081e14a81ea2006c5c9a807ffe1341ec1fff84d07b07fdd3583461ff74d60d187ff85654c81ffe159532081cab1433620011f79fb080e81ab419200140419d081b3a96c761ffb5d844b080106e51e020041b947807f44c0ed741fd1303b5d081d69eb11220041ad572081ac0845be1ff9753a9d081d69eb11220041ad572081eb2d1e9220093e70d20800c01ced420030073b50802a33abec200a8ceafb07fed34f3fc1ffb4d3cff07ffb16f9b01ffec5be6c07f5e5ba5841fd796e96107fea0ec8681ffa83b21a07ffe1341ec1fff84d07b083563c703e206402453d0811bded1521fd56add82081db7699b6200550cf9b07f5e2f1c981fd78bc726080cae017851ff9f19a78081b3a96c761ffb5d844b07fcb1b4eaa1ff2c6d3aa88039701204200e5c048108183943c5c1fef5838448811bded1521fd56add8208183943c5c1fef58384488174e7137e1febacee0d07fe75ae4e41ff9d6b93907fd9d250bc1ff674942f07fe98390901ffa60e42408057cc90542015f3241508039701204200e5c048107fd9d250bc1ff674942f07fdd3583461ff74d60d18811bded1521fd56add82082507cc9f62022925bab08174e7137e1febacee0d08057cc90542015f32415080dcf6d1b51ffe774904081b3a96c761ffb5d844b080182c23e020060b08f807fe0933d7c1ff824cf5f081c8774efe200090fced081eb2d1e9220093e70d2081c8774efe200090fced081cc1e008a20017aa95007fe4c197c81ff93065f207ff32dbad01ffccb6eb407fd5bac8281ff56eb20a07fc26dabe01ff09b6af80800e4976602003925d9807fe2a4f80c1ff8a93e0307ff85654c81ffe159532081db7699b6200550cf9b08174e7137e1febacee0d081f9281ec6200cbd30df07f875567e81fe1d559fa080d234a50d1ffbc6bdda07fed76112c1ffb5d844b081a92a13b21ff8bdae1a081a1def67a1ff6eae6cc07fa7d0a7d81fe9f429f607ffb16f9b01ffec5be6c07fa7d0a7d81fe9f429f607fc26dabe01ff09b6af8081df8ac806200655db2f0819fd206721ff667aaca0819c33e66a1ff58022c808201bb566a200ee1fec808145b635e21fdfe0b6a6081d61c2baa2003fa3418081cab1433620011f79fb07f5e2f1c981fd78bc72608057cc90542015f3241507f875567e81fe1d559fa082b7bf497a203c62fb8c080ee7733ed2002d76192080d08fbed11ffb5d844b080f45dd3692004510971080c299d8011ff7e00a97080b98837b11ff59ba283080cae017851ff9f19a78080b98837b11ff59ba283080d234a50d1ffbc6bdda080df2ebe111fff05441b080cf8e01411ffb1d14e7080a83fb10d1ff14980da080ee7733ed2002d76192080c299d8011ff7e00a97080cf8e01411ffb1d14e7080e81ab419200140419d080cae017851ff9f19a78080dcf6d1b51ffe774904080d234a50d1ffbc6bdda080ee7733ed2002d76192080e554885120008eb6ab0856771d6991ff14852248856771d6991ff14852248856771d6991ff1485224882969567bd1ff14852248856771d6991ff14852248856771d6991ff148522487fc52148921ff148522487fc52148921ff148522488295fdb76e1ff148522488295fdb76e1ff148522487fc52148921ff1485224882969567bd1ff148522487fc52148921ff14852248812ddb58279ff14852248856771d6991ff14852248862868b84d2021860a91885249e35f91fe09369fc88248b7ecb91fddd0f363885ea42fa852011fc9b1f8852455c74d1fe0814e5187f54e9668a1fd53a59a287f6766a40e1fd9d9a903882950c93161ff10c090e88286daba161fed7f92ce87fac4c41da1feb131076883193f4d212011f2cb7d87ff44621221ffd1188488811460f3bb9feae9b9098856771d6991ff1485224885249e35f91fe09369fc8860d9baddd201ad2c7f58821eacec891fd34e3357885156786391fdcc5be0c88594f7ecc11ffca9d7ae87fc42ffae21ff10bfeb887ff18dc06a1ffc63701a88238e09e821fda010be9882a4c7e58a1ff4faddab88097a25c822025e89720882115722fd1fcff8c0f487fa98e6b1a1fea639ac688147c9dc439ff7c3f32b882969567bd1ff148522488248b7ecb91fddd0f3638821eacec891fd34e3357886bbacdc4d2046571391882ac53ca011ff6b7eab588294900c911ff0c6fb598827d3bb3061feb17d10a8824ae04c061fde80f74a880978e925e2025e3a49787fd6b815ea1ff5ae057a881cc2a6cf21fbed37f85884bde15d791fc6e433dc882b437d4e21ff8d6d98188420f691c79ff9d804d58856771d6991ff1485224885ea42fa852011fc9b1f885156786391fdcc5be0c882ac53ca011ff6b7eab5885f5c4a6e92014dd063888533c750411fe45db08e87f674a40be1fd9d2902f87f4e6519641fd3994659082c284576e1ffc69fa248828eca16db1fef7b69ffc7f7a05c9a71fde817269c82dc40c6f52002b329f287fed12177a1ffb4485de8811f80fbff9fedb1bb1a8856771d6991ff14852248852455c74d1fe0814e5188594f7ecc11ffca9d7ae88294900c911ff0c6fb5988533c750411fe45db08e885898225411ff9cc65ce87ff448e7a21ffd1239e887fed0f67f21ffb43d9fc8827a664a621fea6276e1882996408221ff221e65187fe3712a3e1ff8dc4a8f882746bb8c11fe8bde66587faa39da421fea8e769088134deedeb9ff309379587fc52148921ff148522487f54e9668a1fd53a59a287fc42ffae21ff10bfeb88827d3bb3061feb17d10a87f674a40be1fd9d2902f87ff448e7a21ffd1239e888628383829202179ea88885ea426ecb2011fc783108253d615b51fe0987da2882876894411fed7d1d4588519d89e971fdde204240831884fae22011ea2301885246fc8691fe087ce98883e5481f2f9feaec682f87fc52148921ff148522487f6766a40e1fd9d9a90387ff18dc06a1ffc63701a8824ae04c061fde80f74a87f4e6519641fd399465907fed0f67f21ffb43d9fc885ea426ecb2011fc7831085f5c1329d2014dc2925882448fd3591fdcc6ed0b8828f54b2521fef7824c9c857d26d6e81ff6b59238482dbc833722002baf12588533d3ab0d1fe460c741883f05af8939fedb11e8888295fdb76e1ff1485224882950c93161ff10c090e88238e09e821fda010be9880978e925e2025e3a497882c284576e1ffc69fa248827a664a621fea6276e188253d615b51fe0987da2882448fd3591fdcc6ed0b8860d82c4f9201acc8dbc885763fb7051ff4fbca3f8821e89a8491fd345624787f4014a3121fd00528c4882c40e20511ffca6804988147bc48539ff7c08e2f88295fdb76e1ff148522488286daba161fed7f92ce882a4c7e58a1ff4faddab87fd6b815ea1ff5ae057a8828eca16db1fef7b69ffc82996408221ff221e651882876894411fed7d1d458828f54b2521fef7824c9c85763fb7051ff4fbca3f885711742f31ff3b1ad3b082a81d54dd1ff5aa4d6c87f87906c5e1fe1e41b178829a00d7f51ff2232e3288138fd65379ff410d56887fc52148921ff148522487fac4c41da1feb13107688097a25c822025e89720881cc2a6cf21fbed37f8587f7a05c9a71fde817269c7fe3712a3e1ff8dc4a8f88519d89e971fdde204240857d26d6e81ff6b592384821e89a8491fd3456247882a81d54dd1ff5aa4d6c886bb91f14b20465058d1081ec7808ae1fc6e6e6748856556db311ff0c1934a88420f826079ff9d869e5882969567bd1ff1485224883193f4d212011f2cb7d882115722fd1fcff8c0f4884bde15d791fc6e433dc882dc40c6f52002b329f2882746bb8c11fe8bde6658831884fae22011ea2301882dbc833722002baf12587f4014a3121fd00528c487f87906c5e1fe1e41b17881ec7808ae1fc6e6e6748877ff70d292077699fc888273e1089e1fe8c12670883978a6ec39fd77cfc1487fc52148921ff148522487ff44621221ffd11884887fa98e6b1a1fea639ac6882b437d4e21ff8d6d98187fed12177a1ffb4485de87faa39da421fea8e7690885246fc8691fe087ce9888533d3ab0d1fe460c741882c40e20511ffca680498829a00d7f51ff2232e328856556db311ff0c1934a88273e1089e1fe8c126708858972e7a11ff9c8966688405b680a39ff308008c8812ddb58279ff14852248811460f3bb9feae9b90988147c9dc439ff7c3f32b88420f691c79ff9d804d58811f80fbff9fedb1bb1a88134deedeb9ff3093795883e5481f2f9feaec682f883f05af8939fedb11e8888147bc48539ff7c08e2f88138fd65379ff410d56888420f826079ff9d869e5883978a6ec39fd77cfc1488405b680a39ff308008c8841327fd679ff6645fbd880d84675801ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec0080953a79701ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec008039d7f7101ffdb2fec007ff6cbfb001ffdb2fec0080953a79701ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec0080b6c077781ffdb2fec008039d7f7101ffdb2fec0080fdc46ec42007127d1107fd1227a101ff4489e84080227cb1ac1ff7dc2d6707fd1227a101ff4489e84080036a00b82000da802e080227cb1ac1ff7dc2d67080036a00b82000da802e0803c31e92c1ffe497b470806f90f8801ff4489e84080a1d87f282000da802e080a1d87f282000da802e0809b70d6c81fff409616080c0eb301c1ff7dc2d67080036a00b82000da802e080daa0679c1ffe497b47080a1d87f282000da802e07ffd0258581fff409616080daa0679c1ffe497b4707ffd0258581fff4096160801207ead01ffc207b32080953a79701ffdb2fec007fd1227a101ff4489e84081103c4d38200bb074ae080afea060c20045ee1e7080f88982942005c3c205080d6fe30f81ffd60ed9e080abe0d6f020035c9620080deb760401fff4f3970080950c0fb41ffda764510805a1b04242005c3c205080388fb2881ffd60ed9e0800bf9c4d41ff23b72310802231a5d81ff7c96a720800d72588020035c9620080deb760401fff4f397007ff69d91441ffda764510800bf9c4d41ff23b7231080c0a024481ff7c96a7207fee09143c1ffb82450f080f7f77e7820059f40fe080bc84d88c1fff241705080d84675801ffdb2fec0080227cb1ac1ff7dc2d67080afea060c20045ee1e7080fe248df420072a84dd080abe0d6f020035c96200807222357c1ff4ecedc3080e2403cb0200031708c08093db068c1ffd5b2207080daee40101ffe5cf1640800d72588020035c962007fd3b3b70c1ff4ecedc307ffe9bd67c1fffa6f59f07ff84320b41ffe10c82d08043d1be40200031708c08093db068c1ffd5b22070803c7fc1a01ffe5cf16407ffe9bd67c1fffa6f59f08096b19f241ffe10c82d080366665501ffcd69a500807bce08a81ff757e28e080bc204d001fff0af422080953a79701ffdb2fec007fd1227a101ff4489e84080f88982942005c3c205080abe0d6f020035c9620081103c4d38200bb074ae080deb760401fff4f3970080afea060c20045ee1e7080d6fe30f81ffd60ed9e080950c0fb41ffda764510805a1b04242005c3c2050800bf9c4d41ff23b7231080388fb2881ffd60ed9e0802231a5d81ff7c96a720800d72588020035c9620080aa6843441ff23b723107fee09143c1ffb82450f0804048e1d01fff4f3970080f7f77e7820059f40fe07ff69d91441ffda76451080c0a024481ff7c96a72080bc84d88c1fff241705080953a79701ffdb2fec0080036a00b82000da802e080d6fe30f81ffd60ed9e0807222357c1ff4ecedc3080deb760401fff4f397008189db5250202a1835f408093db068c1ffd5b220708157c9de28201d93d8ea0809e0a4f881fffe6f4460800bf9c4d41ff23b72310801806c8741ff53eb31907fea5d39fc1fe9d44f7b07f9d4c8e801fd690249c07ffe9bd67c1fffa6f59f08088cbb86c1fe9d44f7b07feb950de01ffae5437807fea2784e41fe9c6e235081251851542010e775b507ff90836a01ffe420da8081311f35b82013e92ece080b4726a401ffd1f7b72080d84675801ffdb2fec0080227cb1ac1ff7dc2d67080abe0d6f020035c9620080e2403cb0200031708c080afea060c20045ee1e708093db068c1ffd5b2207080fe248df420072a84dd0807222357c1ff4ecedc3080daee40101ffe5cf1640800d72588020035c962007ffe9bd67c1fffa6f59f07fd3b3b70c1ff4ecedc307ff84320b41ffe10c82d08043d1be40200031708c0809d0a54ec1fffa6f59f080366665501ffcd69a5007ff56c881c1ffd5b22070807bce08a81ff757e28e0803c7fc1a01ffe5cf16408096b19f241ffe10c82d080bc204d001fff0af422080953a79701ffdb2fec0080036a00b82000da802e080deb760401fff4f397008093db068c1ffd5b2207080d6fe30f81ffd60ed9e08157c9de28201d93d8ea0807222357c1ff4ecedc308189db5250202a1835f40809e0a4f881fffe6f4460800bf9c4d41ff23b723107fea5d39fc1fe9d44f7b0801806c8741ff53eb31907f9d4c8e801fd690249c07ffe9bd67c1fffa6f59f080889603541fe9c6e23507ff90836a01ffe420da807fea5d39fc1fe9d44f7b081311f35b82013e92ece07feb950de01ffae54378081251851542010e775b5080b4726a401ffd1f7b72080d84675801ffdb2fec00803c31e92c1ffe497b47080950c0fb41ffda76451080daee40101ffe5cf164080950c0fb41ffda764510809e0a4f881fffe6f446080daee40101ffe5cf1640809e0a4f881fffe6f446080e1004c6c1fffe1747b07fee09143c1ffb82450f07feb950de01ffae5437807feb950de01ffae5437807fe1606cb81ff8581b2e080366665501ffcd69a500809776b5101ffe420da8080394521f01ffd8e497807ff90836a01ffe420da80809b9cf6d01fff4b9e18080394521f01ffd8e49780809b9cf6d01fff4b9e18080b78e31481ffde66d3407ff6cbfb001ffdb2fec00806f90f8801ff4489e840805a1b04242005c3c2050800d72588020035c96200805a1b04242005c3c2050800bf9c4d41ff23b72310800d72588020035c96200800bf9c4d41ff23b723107fee09143c1ffb82450f081103c4d38200bb074ae080deb760401fff4f3970080deb760401fff4f3970080f7f77e7820059f40fe080afea060c20045ee1e7080388fb2881ffd60ed9e080950c0fb41ffda76451080d6fe30f81ffd60ed9e0802231a5d81ff7c96a72080950c0fb41ffda764510802231a5d81ff7c96a720801e165a1c1fff24170507ff6cbfb001ffdb2fec0080a1d87f282000da802e080388fb2881ffd60ed9e07fd3b3b70c1ff4ecedc30800bf9c4d41ff23b72310801806c8741ff53eb31907ffe9bd67c1fffa6f59f07fea5d39fc1fe9d44f7b07feb950de01ffae54378080deb760401fff4f397008189db5250202a1835f4080889603541fe9c6e235081251851542010e775b508093db068c1ffd5b2207080b95b5fb8201d93d8ea0809e0a4f881fffe6f44608088cbb86c1fe9d44f7b07f9d4c8e801fd690249c0809776b5101ffe420da808092b0b7482013e92ece0801603ebd01ffd1f7b7207ff6cbfb001ffdb2fec0080a1d87f282000da802e0800bf9c4d41ff23b723107ffe9bd67c1fffa6f59f080388fb2881ffd60ed9e07fea5d39fc1fe9d44f7b07fd3b3b70c1ff4ecedc30801806c8741ff53eb31907feb950de01ffae54378080deb760401fff4f3970080889603541fe9c6e23508189db5250202a1835f4081251851542010e775b508093db068c1ffd5b220707fea5d39fc1fe9d44f7b0809776b5101ffe420da808157c9de28201d93d8ea08092b0b7482013e92ece0809e0a4f881fffe6f44607f9d4c8e801fd690249c0801603ebd01ffd1f7b7207ff6cbfb001ffdb2fec00809b70d6c81fff4096160802231a5d81ff7c96a7207ff84320b41ffe10c82d0802231a5d81ff7c96a7207f9d4c8e801fd690249c07ff84320b41ffe10c82d07f9d4c8e801fd690249c07fe1606cb81ff8581b2e080f7f77e7820059f40fe081251851542010e775b5081251851542010e775b5081a30f69f42030653bdd0807bce08a81ff757e28e08092b0b7482013e92ece0809b9cf6d01fff4b9e18081311f35b82013e92ece07fde2d37041fe6c84ebd0809b9cf6d01fff4b9e1807fde2d37041fe6c84ebd08014f1d92c1ffcdaf6c908039d7f7101ffdb2fec0080c0eb301c1ff7dc2d670800d72588020035c962008043d1be40200031708c0800d72588020035c962007ffe9bd67c1fffa6f59f08043d1be40200031708c07ffe9bd67c1fffa6f59f080366665501ffcd69a50080afea060c20045ee1e708093db068c1ffd5b220708093db068c1ffd5b22070807bce08a81ff757e28e080fe248df420072a84dd07fd3b3b70c1ff4ecedc3080daee40101ffe5cf1640807222357c1ff4ecedc307ff84320b41ffe10c82d080daee40101ffe5cf16407ff84320b41ffe10c82d0801db1ce901fff0af422080953a79701ffdb2fec0080036a00b82000da802e080deb760401fff4f397008093db068c1ffd5b2207080aa6843441ff23b723108088cbb86c1fe9d44f7b0809d0a54ec1fffa6f59f080889603541fe9c6e2350809776b5101ffe420da8080388fb2881ffd60ed9e080b95b5fb8201d93d8ea07fea5d39fc1fe9d44f7b08092b0b7482013e92ece07fd3b3b70c1ff4ecedc308189db5250202a1835f407fff9bd1181fffe6f4460801806c8741ff53eb3190803bbb0cf01fd690249c07feb950de01ffae54378081251851542010e775b5080b4726a401ffd1f7b7208039d7f7101ffdb2fec0080daa0679c1ffe497b4707ff69d91441ffda764510803c7fc1a01ffe5cf16407fee09143c1ffb82450f07feb950de01ffae54378080366665501ffcd69a5007ff90836a01ffe420da8080394521f01ffd8e4978080950c0fb41ffda764510809e0a4f881fffe6f4460809776b5101ffe420da80809b9cf6d01fff4b9e18080daee40101ffe5cf16407fff9bd1181fffe6f446080e1004c6c1fffe1747b0808a038c501ffae5437807fe1606cb81ff8581b2e080d7b3a0601ffd8e497807ffd2e78601fff4b9e18080191fb2d81ffde66d3407ff6cbfb001ffdb2fec0080a1d87f282000da802e0800bf9c4d41ff23b723107ffe9bd67c1fffa6f59f0804048e1d01fff4f397007fea2784e41fe9c6e23507ff56c881c1ffd5b220707fea5d39fc1fe9d44f7b07ff90836a01ffe420da8080d6fe30f81ffd60ed9e08088cbb86c1fe9d44f7b08157c9de28201d93d8ea081311f35b82013e92ece0807222357c1ff4ecedc30801806c8741ff53eb3190808a038c501ffae5437808189db5250202a1835f408086a9d2e42010e775b50809e0a4f881fffe6f44607f9d4c8e801fd690249c0801603ebd01ffd1f7b72080953a79701ffdb2fec007ffd0258581fff409616080c0a024481ff7c96a7208096b19f241ffe10c82d080f7f77e7820059f40fe081251851542010e775b50807bce08a81ff757e28e081311f35b82013e92ece0809b9cf6d01fff4b9e180802231a5d81ff7c96a7207f9d4c8e801fd690249c08092b0b7482013e92ece07fde2d37041fe6c84ebd07ff84320b41ffe10c82d0803bbb0cf01fd690249c07fe1606cb81ff8581b2e08086a9d2e42010e775b5081a30f69f42030653bdd07ffd2e78601fff4b9e180807c9bb5741fe6c84ebd080b360579c1ffcdaf6c908039d7f7101ffdb2fec0080daa0679c1ffe497b4707fee09143c1ffb82450f080366665501ffcd69a5007ff69d91441ffda7645107ff90836a01ffe420da80803c7fc1a01ffe5cf16407feb950de01ffae54378080394521f01ffd8e4978080950c0fb41ffda764510809776b5101ffe420da80809e0a4f881fffe6f4460809b9cf6d01fff4b9e18080daee40101ffe5cf16407feb950de01ffae54378080d7b3a0601ffd8e49780809e0a4f881fffe6f44607ffd2e78601fff4b9e18080e1004c6c1fffe1747b07fe1606cb81ff8581b2e080191fb2d81ffde66d34080953a79701ffdb2fec007ffd0258581fff409616080f7f77e7820059f40fe0807bce08a81ff757e28e080c0a024481ff7c96a72081311f35b82013e92ece08096b19f241ffe10c82d081251851542010e775b50809b9cf6d01fff4b9e180802231a5d81ff7c96a7208092b0b7482013e92ece07f9d4c8e801fd690249c07fde2d37041fe6c84ebd07ff84320b41ffe10c82d081251851542010e775b507ffd2e78601fff4b9e1807f9d4c8e801fd690249c0807c9bb5741fe6c84ebd07fe1606cb81ff8581b2e081a30f69f42030653bdd080b360579c1ffcdaf6c9080b6c077781ffdb2fec00801207ead01ffc207b32080bc84d88c1fff241705080bc204d001fff0af422080bc84d88c1fff241705080b4726a401ffd1f7b72080bc204d001fff0af422080b4726a401ffd1f7b72080b78e31481ffde66d340801e165a1c1fff2417050801603ebd01ffd1f7b720801603ebd01ffd1f7b7208014f1d92c1ffcdaf6c90801db1ce901fff0af422080b4726a401ffd1f7b72080191fb2d81ffde66d340801603ebd01ffd1f7b72080b360579c1ffcdaf6c9080191fb2d81ffde66d34080b360579c1ffcdaf6c9080b8fd15181ffe4226280800000000020000000000
def oneIdxA : Nat := 0x31ab6a4eb391a8321ad3344a28cad08c20
def oneValA : Nat := 0x80000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002001e00c0007ffb480f201fff9f7d480800094cb601fff6347b8080020ef4102000c512dc07fff1b8b702000e2473007ffbf9e0201ffb062f7808004a000d02000c1d118080000000001ffed203c8080176a1c6c1ffd5a467c07ff73aba181fff30ed1507ff8a098c81ffd247dde08000bfcac41ffe819dde07ff491963c20007d0efe08024dfce6c1ffdb6cdf7080000000001fff9f7d4807ff56919f020049542b007ff93a1630200117b4b207ff9b07ed020003480ee080018e1cf01ffe89b9dc080080e7c7020088677c807fefd8b8c81fff77ea880800000000020002532d807ff73aba181ffe4e858c0801643dff01fff249a840801072491820013b7e8c07fff0f1a702002a82c90080043d18101ffa1360ac07fe9979298200247c1f6080000000001fff6347b807ffcc3b454200117b4b207ffc926a10200121630607ffd6b13002000b5e89107fffaf488c1fff90eefc08005c63a3c20031a363a07ff4a9e788200009b9d008000000000200083bd0407ff8a098c81ffe6c1fb4080107249181fff5ac4c00800dd26f44200194483b07ffd0b2f882002cca55c080012834441ff8351cfc07ff34a14f02002001870080000000002000c512dc07ff491f77820003480ee08004edfa302000b5e891080065120ec2002c74d6107ffbb8e1902001ed11ea080043764041ffab93a0607ff059100c2001c13294080000000001fffc6e2dc08000bfcac4200063873c07fff0f1a701fffebd22307ffd0b2f881ffeee386408004407d0c1ffec1d128080022718302004a4f75e07ffba20fd81fff9445ff080000000002000e2473007ffa0677781ffe89b9dc0800aa0b2401fff90eefc0800b3295702001ed11ea07ffb0744a02002f11e2807ffe1350781ff656d94c07ffcfc97482001b86eea080000000001ffefe780807ff491963c2002039f1c080043d18102001718e8f0800128344420010dd901080022718301fff84d41e0800e83d2042006c820c207fdc03ea902000d92f4e080000000001ffb062f7808001f43bf820088677c807fe84d82b020031a363a07fe0d473f01ffab93a060801293dd781ff656d94c0801b2083082029bef31c07fd51afe581ffb691c0c08000000000200128003408024dfce6c1ffbf62e3207fe99792981ffd2a79e207ff34a14f01ffc16440307ffba20fd81fff3f25d207fdc03ea901ff546bf9608063db87e81ffc1f5379080000000002000c1d11807ff6db37dc1fff77ea88080091f07d8200009b9d0080080061c02001c1329407ffe5117fc2001b86eea0800364bd381ffb691c0c07ff07d4de42001b5fa560
def maskA : Nat := 0x57dcbef
def blocksA : List Blk := [blkA000, blkA010, blkA020, blkA022, blkA121, blkA222]
def tabA : Tables := ⟨rowTabA, colTabA, valTabA, oneIdxA, oneValA, 14⟩
theorem blkA000_ok : blkOk tabA 49 blkA000 = true := by decide +kernel
theorem blkA010_ok : blkOk tabA 49 blkA010 = true := by decide +kernel
theorem blkA020_ok : blkOk tabA 49 blkA020 = true := by decide +kernel
theorem blkA022_ok : blkOk tabA 49 blkA022 = true := by decide +kernel
theorem blkA121_ok : blkOk tabA 49 blkA121 = true := by decide +kernel
theorem blkA222_ok : blkOk tabA 49 blkA222 = true := by decide +kernel
theorem oneA_ok : oneOk tabA oneA = true := by decide +kernel
theorem restA_ok : restOk tabA blocksA = true := by decide +kernel
theorem blocksA_ok : ∀ B, B ∈ blocksA → blkOk tabA 49 B = true := by
  intro B hB
  simp only [blocksA, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h <;> rw [h]
  · exact blkA000_ok
  · exact blkA010_ok
  · exact blkA020_ok
  · exact blkA022_ok
  · exact blkA121_ok
  · exact blkA222_ok
/-- The combined row of Theorem A is nonpositive after symmetrization. -/
def bodyA (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.ble (ev (fun C => Sym (hrow tabA C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 240 OFF)
/-- Completeness and sign check in one: all admissible colourings of five points. -/
theorem enumA_ok : enum maskA (sortedLeaf bodyA) = true := by decide +kernel
