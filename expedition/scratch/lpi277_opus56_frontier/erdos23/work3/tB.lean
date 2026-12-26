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

/-! ## Certificate data for Theorem B -/

def blkB000 : Blk := ⟨0, 2, 21, 0x1,
   [(0x1, 15, 0x40007ea513b662bc4ed7493315dd24d4a189dae925d248bd898aee926a50ba4917b152845ec5f1d),
    (0x1, 18, 0x200007481228fe7305a08f984a11d14596241ea6a823e612847f691f1577451658907a9a9fda47c55d9bf3c5c0e0000),
    (0x1, 16, 0x80009eea3935840d87137886b00d46959ccd871378865ae127e1b00d46959ccd5ae127e1d4fd80008000),
    (0x1, 18, 0x2000075cddf425734962e2097011d6a181541f19f83151fc0b81c29d25677069ef4867b2e50fac21520000800020000),
    (0x1, 17, 0x100007c9f33eedcc2f45a4929fc78e1dfecfea37743beb59b35f18c96c51a8091d4bde03b80004000200010000),
    (0x1, 16, 0x80008fe9858c9a014aac54817d239011984a869f5be96b311cb89a1a58a8cd9880008000800080008000),
    (0x1, 17, 0x100007e1f48e7e2cfce96680393ebaa2af908c0735cb1ee1b096fb52660cef79e0001000080004000200010000),
    (0x1, 16, 0x8000927a63ce880163ce65e0880165e0965580928614861429c8eb4c8000800080008000800080008000),
    (0x1, 17, 0x100006b21bb4e596cced39764ab2d99d92a9dbf9ed9d7742bba1df498000400020001000080004000200010000),
    (0x1, 17, 0x100007e17b40add7c4fcea80efb94a53f2af3049c4d44843a5c500008000400020001000080004000200010000),
    (0x1, 17, 0x100007e3fc0411cd94d0414f88bb87a1456f41599f97486e000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000077a5ba471f4dae91c76ba3e9b5dae8f255dbdbc0002000100008000400020001000080004000200010000),
    (0x1, 16, 0x8000796a7d1a7f207d1a59117f205911c26d800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007c74c4d2e1f9af09b65b433bf36f750000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007f0e65d3755d72968378dd9a80008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007b3fbd8dda3870fced800c000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000074a0b8ed5e235ac2480004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007b756ab0dbe180008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007208e9c0a0001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x4000ed2f00020004000800100020004000800100020004000800100020004000800100020004000)],
   [(5609472, 0x4220aa82a1), (1554432, 0x8821008411), (3830784, 0x46920842a1), (10659840, 0x8822008821)]⟩
def blkB010 : Blk := ⟨3, 884, 17, 0x1,
   [(0x1, 16, 0x800071087e8d76b298009c30924f6a0c88d37e8d6a0c76b27bba9c3084eb88d3c2d1),
    (0x1, 17, 0x1000085a62e259a1f12f699a50c4405e074cab5822834a127b1cff0087d9477c381670000),
    (0x1, 18, 0x2000073411ef41745968fbeaba42163970d6217607a03dc62b71c519eb7ac84f3b0e800020000),
    (0x1, 18, 0x200008340164c27e6766a717e72e08c36a66214a27c28e3d417ad7204ead29520000800020000),
    (0x1, 15, 0x40007644ea422e4bac1afb93791640621146be9005b997890800100020004000),
    (0x1, 17, 0x100008f60a4a2137c51e6176b0bdc81dd7cf01d863642587d529000080004000200010000),
    (0x1, 18, 0x200007d795955c7d209dbf566d45f27247d4def61a82170109800020000800020000800020000),
    (0x1, 17, 0x1000066e0cf02132566a473507c491dfb10d9a4f2e1c00020001000080004000200010000),
    (0x1, 17, 0x100008682bf6b6359702726cd5c4d098ea3adab8000400020001000080004000200010000),
    (0x1, 16, 0x80006cca89284b186c124fa14fd5e5a8800080008000800080008000800080008000),
    (0x1, 16, 0x800060e28e0751bf7ce699d2c1508000800080008000800080008000800080008000),
    (0x1, 18, 0x200007c7d1e4b968f8a1fc9c20a20000800020000800020000800020000800020000800020000),
    (0x1, 17, 0x1000072f02bf0de9cb9df4800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x10000876f3280330050000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x800051e1f43680008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x4000f18100020004000800100020004000800100020004000800100020004000)],
   [(1783808, 0x4210a4a9), (1503232, 0x8410a909), (1880064, 0xa8180209), (977920, 0x86a104a4), (999424, 0x2008a201)]⟩
def blkB012 : Blk := ⟨21, 1462, 18, 0x1,
   [(0x1, 17, 0x200011c845dcac2f426218e0f890982df01e41cff158a5f49c69d5231c096a92afbc9f079eef7),
    (0x1, 17, 0x20000d1be57df2665182568529716f49a2d4475b1cd71d865e5ead2efbfe978641dff91d10000),
    (0x1, 18, 0x80001bd186a5757b32a931ed7eb8cd6da60489c6a0ceec80fdf4aa645ed74fbad7af76b4800020000),
    (0x1, 19, 0x200003fe8f703f4f8f0e42374b46780fcf040be00d83d7988508508eb9eac03dc15c5fcb00002000040000),
    (0x1, 18, 0x80002501a864d68e14598a8dfaf7994a25797544e0198269225a108a3aace7a800020000800020000),
    (0x1, 18, 0x800023266807ea44f862fbdc1fb746d23d5371c51ffe43b8e62cadb35ee0000800020000800020000),
    (0x1, 17, 0x20000c63d6008a5e0162041ac482049e4cd7b2fcb60d7a6fefd60001000080004000200010000),
    (0x1, 18, 0x80001adef714c16850925aa1d348df99555e876967f4de33de0000800020000800020000800020000),
    (0x1, 17, 0x20000aef5c25aadf405b54080b76dbcf9657961c87a8000400020001000080004000200010000),
    (0x1, 17, 0x2000129a46a9755f1623d6a2b2aa710693b8a3900008000400020001000080004000200010000),
    (0x1, 18, 0x80001dad27e8cdad8e845c238bd617932c45800020000800020000800020000800020000800020000),
    (0x1, 16, 0x80007809627e7979999174aef25180008000800080008000800080008000800080008000),
    (0x1, 17, 0x20000f4d26321b49fa5025fd50800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x2000106cb60dac32eb10210000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x8000956f3911d02d80008000800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x80004d04cf1d800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x200074fc800100020004000800100020004000800100020004000800100020004000)],
   []⟩
def blkB020 : Blk := ⟨6, 2110, 23, 0x1,
   [(0x1, 17, 0x40001d37d8a6844fe3fb7e06dcac32ccf23323b14d0de2dc3d9e67914c9b3b0444fe61ecdffc7036eacf23323a76097e16),
    (0x1, 18, 0x2000087335f35a936b5ba5c6ca65e5fba257622178051e1c187d3ddabee882897bf06c4ca955c81b55eeb07a0299a99e18be0000),
    (0x1, 17, 0x400026e72772f94d341ffdc0b928ea31dcb5ae9de54bd518072c0bf9ac82ff7298fa18e9a596f0cf544abe8b7200010000),
    (0x1, 18, 0x200006bfedffe86bd12ab8fada45e22b7c77dcbf989031c21a85e62139677bb1e0cc6a1a5f2d9590a2c743e4cb20000800020000),
    (0x1, 18, 0x2000083625359d921425f357d0462f8a6175632a882e39b7f0687fde0cd6d7c5a23c779cd36e2802171815800020000800020000),
    (0x1, 16, 0x800065f6bfb65ec8908e7f628674895680e7c08950675f9f83f6241e6fa85a8d6327caac80008000800080008000),
    (0x1, 18, 0x200007d582453a7d1fdd31f7250ddbcca41fdfd3b8d32e0fce83839eb188a995efbb68db30ee5800020000800020000800020000),
    (0x1, 17, 0x400026e24ac866be43c81e68e919626f3140ce8e5dcdd405d03a2cf1becb42fdd90ec00020001000080004000200010000),
    (0x1, 18, 0x2000086e59dc0275b91c1a073daddcb770345a3098658e1661a657289c6878475a6f800020000800020000800020000800020000),
    (0x1, 17, 0x4000194ff0fa16c062fc452d80c506900a33a670b077b62cdd6e6d5f3c4b00008000400020001000080004000200010000),
    (0x1, 18, 0x200007b84df34d71d45c0c16a8c1d9c26e1a5d117a20525350ae34b1500800020000800020000800020000800020000800020000),
    (0x1, 17, 0x400022e6ae8b67265361b934d6fe416f55bcbee9676d22ffe8340002000100008000400020001000080004000200010000),
    (0x1, 17, 0x40001d16301a488e924c11d8d0f19db4bdb9b8a0107d31d800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x40001bb8af2817141430cd515afe6e8b173c233ce6b0000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80008510770174ae80546feb7a6e7581f7b180008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x40001cd674ed5567748d364eb6dd6de2924000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x10000f9dc37f506d2f29ccb5dff800100020004000800100020004000800100020004000800100020004000),
    (0x1, 17, 0x40001e1390f8359bac4d836291000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80004e8ba01666dfe727800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x800086fc2b0cf7aa8000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x40001ca9bb24f8000400020001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x100031bc4000800100020004000800100020004000800100020004000800100020004000800100020004000)],
   [(46502912, 0x88220008821), (105858048, 0x88210008811)]⟩
def blkB022 : Blk := ⟨24, 3168, 25, 0x1,
   [(0x1, 17, 0x100006f1b4502e0c25140b686341849a18ce0d7cbbfc69f6a3d51a7d5593547a9564d1f2c63f3444a5d7cd11298949baf9a25279744),
    (0x1, 18, 0x20000743fe4b4278ee1fa2f8ad2da6ecad4adf6afa0066241a8fc72304771dce5d0b71001a58b65fb6b98a75a42417a930b590f5e36960000),
    (0x1, 17, 0x100008bae4974e613ebc9671173ae6dd44707576a309a149737f6869a686b8bb17e34fc9886523930d9764dc6567e2e990200010000),
    (0x1, 18, 0x2000076f95efef6c0a24605ab725f1f181865f92e9939617949297e289375c7a2ae0726a1b47e6acc21b5763e82ad31e0d2a0000800020000),
    (0x1, 18, 0x200007fbf136de7092ac0bea5bda35375ef5602f586975c8167866a38078fdea3ed261279e8327b52d14827c73f5376800020000800020000),
    (0x1, 17, 0x100008e4aaf325e5c51fa979df495d1c3070a2669a2cc4f191cc930e6ba3ae55e470cea4980b3340eb2d3f000080004000200010000),
    (0x1, 17, 0x1000082045143622789ebd6b7eb7f7698f909689a9d4358e5748e55c49304172db8fac1e069ae7bc120001000080004000200010000),
    (0x1, 16, 0x8000cc8f18608f84186038888f843888570149f637e3b0ad37e3616cb0ad616cae07fece8000800080008000800080008000),
    (0x1, 18, 0x20000769060bc07a7660bc07bb39e9d97bb39b775904de28909239228908c1d648e48c1d7399f800020000800020000800020000800020000),
    (0x1, 18, 0x20000761ea27a07259217687af7de9bca4ad5f1db7b9b6e5fb83a2d684373585e537cf8020000800020000800020000800020000800020000),
    (0x1, 18, 0x200007a7a1e3e77c715ebaf71319dadb72661e9d5998621f06a631a2c6082dfb1c7a800020000800020000800020000800020000800020000),
    (0x1, 18, 0x200007497e1f25784962cb0a4e7dc66b8150df03179e718a2c7866acf00ce6f20000800020000800020000800020000800020000800020000),
    (0x1, 17, 0x100006ddb5126211f0db7e8f26b410e6630f5d59335adb6a2977d37e800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x100007bfd3cad9bbc4ee7872f942c8da362f5119a85c6dd3dc690000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x10000663e3d50da1333d12a399be8b66f78f2a99876f133200010000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000070b1c2a1e03fd0a87695c407f9a570eecfdc6bc000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007aae865d8654865d5c0786545c07c35e8000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x1000079cc4fc3e2b1ed6dc6163b334776e9000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x400071942c8d558ee35a7d5b6520004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 17, 0x1000077a5bc069a6d32f9cd806c00020001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80006eb264257290fa3780008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x40006437401740ec000800100020004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x800066ebf1e88000800080008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x2000db2600080020008002000800200080020008002000800200080020008002000800200080020008002000)],
   [(27864064, 0x8a2100008020), (87566336, 0x882100008820), (50556928, 0x2289aaaa2289), (3730432, 0x2489aaaa2899), (5331968, 0xa8090000a809)]⟩
def blkB121 : Blk := ⟨16, 4418, 15, 0x1,
   [(0x1, 15, 0x100021283c18782703fd8e33a877830f626653bc13994ed1a1d43f4ae),
    (0x1, 18, 0x20000a6e58ed0bae5725b508745e97b33cfc975bb49596be14450f5e98fb011e0000),
    (0x1, 16, 0x80006a58a8d5734c6ccc7d937437aad7953f6f7474ab6a78cd4580008000),
    (0x1, 17, 0x40001db69210f6f86bb7cdcc38d85092edc61963d26cc74d228c000200010000),
    (0x1, 16, 0x8000b8062264b73794f97b03af1726a9592a43f0e23e8000800080008000),
    (0x1, 17, 0x40001ed2b0dee67ea3c3d1cf4cd04d8e3ac494b5cf5000080004000200010000),
    (0x1, 16, 0x80005b7dc1f2617f544b8036645fcd4ebd28800080008000800080008000),
    (0x1, 16, 0x8000635c8fac52b77e908fd45f93cd018000800080008000800080008000),
    (0x1, 16, 0x800083fc77c77cea7d717c53cd0c80008000800080008000800080008000),
    (0x1, 15, 0x10001f764c5e7daae98f9dc4000800100020004000800100020004000),
    (0x1, 14, 0x200058997e01b7f3b480020008002000800200080020008002000),
    (0x1, 15, 0x100022d02c3cfe0100020004000800100020004000800100020004000),
    (0x1, 15, 0x100016c5f8d0800100020004000800100020004000800100020004000),
    (0x1, 13, 0x4003027000800400200100080040020010008004002001000)],
   [(112502784, 0x8290004)]⟩
def blkB122 : Blk := ⟨25, 4868, 19, 0x1,
   [(0x1, 19, 0x1000021fc5c790d8e4491e436391245b90723387474e14269d1d38509af1205f608c85698b3eb215a62cfac9d14),
    (0x1, 17, 0x400022ab11bd87cd4cd1962bd101726ab613cda7218552481e44beea8714dd279511ba82b33990000),
    (0x1, 17, 0x4000220151c239b10bffda26bd37ee7554a7870d7c48e99b88caeff93c89246a761477dd600010000),
    (0x1, 17, 0x4000224dd32c89011c3899eb5908ac6e569c92dbf066844a50ac6c9e4c70f7e8c949c000200010000),
    (0x1, 17, 0x400021f52fc55846148b5e6faf304074f72309b27849fc129b4b26956397daa780004000200010000),
    (0x1, 16, 0x8000948385488eed85488eed763887560fcea9800fcea980a31ce57c80008000800080008000),
    (0x1, 17, 0x400020919104b76f24412ddbc8c8ff6faa35915f364d6457cd971a420001000080004000200010000),
    (0x1, 17, 0x400020237131eab27354d53f78fa868e574a074bb44ebdbfbf4c00020001000080004000200010000),
    (0x1, 17, 0x40001d38ab8165e58b0e99aa36d34ab41a71a663ce1db458000400020001000080004000200010000),
    (0x1, 17, 0x400020c38e33d6ae43f7f24c80fb36974039e1771b500008000400020001000080004000200010000),
    (0x1, 16, 0x80007b728551910061c25988776592ebd2ac8000800080008000800080008000800080008000),
    (0x1, 16, 0x8000788871669bf771669bf77eb0e51c80008000800080008000800080008000800080008000),
    (0x1, 16, 0x80007bf6839f75a2839f75a2c335800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x800080187d5269247db9d93e8000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x10001d45925a76bbfb620004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x80007fd37a79d623800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x10001912ead0800100020004000800100020004000800100020004000800100020004000),
    (0x1, 13, 0x40033c90008004002001000800400200100080040020010008004002001000)],
   []⟩
def blkB222 : Blk := ⟨26, 5590, 28, 0x1,
   [(0x1, 17, 0x800046b9d9ce5169867394d025bbdb16986ef6cdd399ce534096ef6cd024c7e50ca86ef6c32a1483716986ef6cdd39bbdb0ca8520dcdd394837270d),
    (0x1, 17, 0x800038cea6342da349bd531c1685b0e12ea2d1b137a6f54c705a16c3236f4138eb7b9a843090abbece12ea2d1b137a6a10c242aefb291e37d9b0000),
    (0x1, 16, 0x80008f955d0b8500660a9e1b714e923e66ee9e20660a9e1b714ea1e6247b8d995e48808151b6923e66ee9e205e48808151b6b9f480008000),
    (0x1, 17, 0x80003cc36366cf2d989863988e4f54ea3c8fd5b935a3488e85589e6b98a28deec62b937842fea573ef2948792af84e5490daa8cfbdc000200010000),
    (0x1, 16, 0x80007a468f4d82238fd97cf26fd883056ecd6ea27fe8732383dd73659871706482c170fb9e81676c83b27c2483a2f4018000800080008000),
    (0x1, 17, 0x80003f6ee0beefab5823bbf5add5dcff3e8c6f3d0c603e2fbe48fd3bed461796e6b37a23bd15e3e8eedf77348be6531011000080004000200010000),
    (0x1, 15, 0x80012321958cb14558b463d6a23f0f831d3ca58c6d44f5f234230532c06a7456e69d57d479757e1d8860004000800100020004000),
    (0x1, 17, 0x80003fa0205c4fe4b826dbfd92292afbc876c8bcf16008efce37cc8bf6da0d48ee2b8dc738f3e4658eb10c21dc00020001000080004000200010000),
    (0x1, 15, 0x80011175b33c2426ccf04bd4834242520d0035db449b37f4b26cd4fcc5ea7f4b17a961be22b800100020004000800100020004000),
    (0x1, 17, 0x80003e5621b94f83c86e53c5220e68f83c839a324521472f2d28f1ebcb4a4bf8de888f1eb7a2317a900008000400020001000080004000200010000),
    (0x1, 16, 0x80007ca48b39858a7c5178fb7c4169f47a737eb08a1181c46a1377ff89cb75b78050ef298000800080008000800080008000800080008000),
    (0x1, 17, 0x80003fd52063afc527fdd3fe56268ef13372e8becea00ff00737674bf9120552ed4cc111c0002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007c257dd6696d8b0b781d7d4b8107772b7db88b4b78177afb80c08b5ced17800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x80006c7ca1927580a19f5d21816875d1837d69bea5b1603386b8603be4048000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001fe136898d88d09e0e920225f8571f2d8c89d7788c7eee8002000800200080020008002000800200080020008002000),
    (0x1, 16, 0x80007f81809370ea81257fd9670f76b88e587b3f80bf7ffdfe8e800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001fe186f61f93755de4861594b9429f328d8fed280020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001ca87939e867938cbea6ade86a6adceff10200080020008002000800200080020008002000800200080020008002000),
    (0x1, 15, 0x8000f80e248c2868922ffe965c42865971bb920004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x80007f8180c58196815c801170856da9f8238000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001f77852de6a7d4a1c973a3e3a8002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 16, 0x80007f6c81816daa80f0801ff719800080008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001cf285ca279866775580020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001b6b7ed619cd6ba00080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001fe87d53e00800200080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001b61d69a000800200080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 10, 0x803d580200802008020080200802008020080200802008020080200802008020080200)],
   [(42688512, 0x22020000011010), (2950144, 0x22020000020000), (509952, 0x8a9aaaaa9aaa9)]⟩
def oneB : Blk := ⟨0, 0, 16, 0x1,
   [(0x1, 16, 0x8000904d6c035b3e84c089365e229bed99cc5d5a5e108e1986223685785d98af),
    (0x1, 16, 0x80008816871150c67c398a064be49abc8ef1789770f780ed59f52d7af8fe8000),
    (0x1, 17, 0x80003db5623ab0a7f7991bf76e08d8f50c7570cc63a244ed38f7ae3e333600010000),
    (0x1, 15, 0x80010a7ea950a61a0c4e5fc0d35f2a68526c5de8eb118a96900020004000),
    (0x1, 16, 0x800072037e25c5626bea790bc38c562d7b299cda987d97d08000800080008000),
    (0x1, 16, 0x8000576ac8dab13190584374914759a17dba69daf34280008000800080008000),
    (0x1, 16, 0x80007c0b839d8a696fbc7d8c8b3a79785483d57f800080008000800080008000),
    (0x1, 15, 0x8000f511fd1516a60f2df6ac272f14e4c700020004000800100020004000),
    (0x1, 16, 0x80007e109d4346d77f6e79720dc6c0c380008000800080008000800080008000),
    (0x1, 15, 0x8000fdc4ff56d1b774ee23346a4000800100020004000800100020004000),
    (0x1, 14, 0x8001a3f9302d126857c3f80020008002000800200080020008002000),
    (0x1, 13, 0x8002f4eff4ec6d5fc00200100080040020010008004002001000),
    (0x1, 15, 0x8000c55e740e03b800100020004000800100020004000800100020004000),
    (0x1, 14, 0x8001371e63a000800200080020008002000800200080020008002000),
    (0x1, 10, 0x803b480200802008020080200802008020080200)], []⟩
def rowTabB : Nat := 0x1b86158a10de0000000007f6000000000000000012c80000000000000000000000000000000000000c040000000005720000000003201b4e156410ac0000000007d2000000000000000012aa0000000000000000000000000000000000000bd60000000005500000000002f61b16153e107a0000000007ae0000000000000000128c0000000000000000000000000000000000000ba800000000052e0000000002cc1ade1518104800000000078a0000000000000000126e0000000000000000000000000000000000000b7a00000000050c0000000002a21aa615b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a1a6e15b01016000000000766000000000000000012e60000000000000000000000000000000000000b4c0000000004ea0000000002781a3614f20fe4000000000742000000000000000012500000000000000000000000000000000000000b1e0000000004c800000000024e19fe15b00fb200000000071e000000000000000012e60000000000000000000000000000000000000af00000000004a600000000022419c614cc0f800000000006fa000000000000000012320000000000000000000000000000000000000ac20000000004840000000001fa198e14a60f4e0000000006d6000000000000000012140000000000000000000000000000000000000a940000000004620000000001d0195614800f1c00000000081a000000000000000011f60000000000000000000000000000000000000a6600000000059400000000034a191e145a0eea00000000081a000000000000000011d80000000000000000000000000000000000000a380000000005940000000001a618e614340eb80000000006b2000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a18ae15b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a187615b00e8600000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a183e140e0e5400000000068e000000000000000012e60000000000000000000000000000000000000a0a00000000044000000000017c180615b00e2200000000081a000000000000000012e600000000000000000000000000000000000009dc00000000059400000000034a17ce13e80df000000000081a000000000000000012e600000000000000000000000000000000000009ae000000000594000000000152179613c20dbe00000000066a000000000000000011ba000000000000000000000000000000000000098000000000041e000000000128175e139c0d8c00000000081a0000000000000000119c00000000000000000000000000000000000009520000000005940000000000fe172613760d5a0000000006460000000000000000117e00000000000000000000000000000000000009240000000003fc0000000000d416ee13500d28000000000622000000000000000012e600000000000000000000000000000000000008f60000000003da0000000000aa16b615b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a167e15b00cf60000000005fe000000000000000012e600000000000000000000000000000000000008c80000000003b80000000000801646132a0cc40000000005da00000000000000001160000000000000000000000000000000000000089a000000000396000000000056160e15b00c9200000000081a000000000000000012e6000000000000000000000000000000000000086c00000000059400000000002c15d613040c600000000005b600000000000000001142000000000000000000000000000000000000083e000000000374000000000002
def colTabB : Nat := 0x1a8dc0080000034000000000015001e004f30b000f0000060000000000028003800961f5001c00000b000000000004c0068011bba80034000014000000000009000c00216960008800003800000000001600200052b29800c0000070000000000022002c007d1b200160000090000000000040005000e9ca2002800001c0000000000078009001b2640004800002000000000000e001000322b78008000003800000000001a001c005c14e0022000006000000000003000800147a5a004400000a00000000000580100014e430003800003800000000001600200051b2c0011000007000000000002c004000a324b002200000e0000000000058008001459d4001800001c00000000000500060012a92400880000380000000000090020005126400110000070000000000010004000420a7000a000004000000000001c0028007390c00440000060000000000030010000c6194002000000800000000000500080014a2200030000070000000000008000c0021258002200000e000000000005800800141c86000800001c0000000000018002000620880008000004000000000002000200083208011000007000000000000200400008000000000000000000000000000000000
def valTabB : Nat := 0x803f43f4001ffe9fea0007ffb4230001ffe9fea000803e816c001ffe9fea0007ffb4230001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea0007ffae0ec001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000801aaf1c001ffe9fea000803e816c001ffe9fea000801eb33c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000801eb33c001ffe9fea000803e816c001ffe9fea000803ee2b0001ffe9fea0007ffb4230001ffe9fea0008041d357dadfff43c2f6b7ff5cdc9cf5ffd737273d80419755341fff34c24d07ff5cdc12c9ffd73704b27fff3cc624dfffcf318937ff6be6293dffdaf98a4f804136112f9fff34c24be7ff6be5bae1ffdaf96eb87fff67bce39fffd9ef38e7ff5cdc3dc9ffd7370f727fff3cc673dfffcf319cf7ff6be5d971ffdaf9765c7fff3cc48c5fffcf312317feca3d9701ffb28f65c07ffc65a5571fff196955c7ff6be5ae8dffdaf96ba37ffc65a5201fff19694807ff2b9289a1ffcae4a268802167e02e9fff34c20ba7ff6be62f1dffdaf98bc7801f35efc05fffd9eff017ff6be6717dffdaf99c5f7ffc65b0dbdfff196c36f7ff2b91c519ffcae47146801f35f9659fffd9f25967ff2b91cf3dffcae473cf7ffbe78faedffee192ebb803e816c001ffe9fea0007ff5cdc9cf5ffd737273d8048c375c5e000ffca7177ff6a01795dffda805e5780478d348a2000b23a2288036aa1b49dffc7973d278045fe74f0a0004e8a3c27ff65cac0a5ffd7eda029804616846f6000548e1bd803624efe69ffc5828f9a80478d34962000b23a2588036aa1a865ffc7973a198045fe80d2a0004e8d34a8035d595c15ffc44527058058d959d260050543749803a50a7391ffd6316ce480469b308ee00075b923b803c6273f55ffde789fd5804e1597a060025452e8180162ad8085ffd7ed902180461676e32000548ab8c801656c28b5ffc5829a2d80469b1c53200075b414c803c6267669ffde786d9a804e15a2602002545598080165e7f6c1ffc5a18db0804cf5b67ce0020c5a9f3803cfee6729ffe26f79ca7ffb4230001ffe9fea00080419755341fff34c24d07ff6a01795dffda805e578043b96faedfffbd48ebb7ff5fb62841ffd7ed8a107fff2096d31fffc825b4c7ff48340d9dffd20d03678041046b71dfff2858dc77ff68fc83c1ffda3f20f07fff8193ff1fffe064ffc7ff5fb64939ffd7ed924e7fff2094899fffc8252267ff483454bdffd20d152f7ffe89aa2f9fffa26a8be7fed9943a9dffb6650ea77ffa59b6521ffe966d9487ff662caa01ffd98b2a807ffdc7e9795fff71fa5e57ff2ba7cf9dffcae9f3e780213642815fff285aa057ff68fad855ffda3eb615801f4fc2e9dfffe064ba77ff662da0b9ffd98b682e7ffdc7f22cdfff71fc8b37ff2ba7dd0dffcae9f743801f2f91ac1fffd8586b07ff16dad6b1ffc5b6b5ac7ffbbd7f6e1ffed70edb8803e816c001ffe9fea0007ff5cdc12c9ffd73704b280478d348a2000b23a2287ff5fb62841ffd7ed8a108048c373ca2000ffc9f288036aa18899ffc79732268046168ea7e0005490a9f7ff701517d5ffda8035f58045fe7d4ce0004e8c533803624e628dffc58268a380478d3a822000b23ba088035d59afbdffc4453bef80469b32d0e00075b9b438036aa15c3dffc797270f8058d964d960050546365803c6267189ffde786c628045fe759620004e8a658803a50ba685ffd631b9a1804e15a56ee00254565bb80162acf495ffd7ed6d2580469b3990a00075bb64280165e87405ffc5a1ad018046167a452000548b914803c6275d9dffde78a767804cf5cb50a0020c5fd42801656bbfd1ffc5827ff4804e15974a20025452d28803cfee6729ffe26f79ca803e816c001ffe9fea0007fff3cc624dfffcf318938036aa1b49dffc7973d277fff2096d31fffc825b4c8036aa18899ffc7973226804959a3e420012555f908037d3d2d5dffcc3e1b577fff81d9b3dfffc8256cf8037d3d8c69ffcc3e331a8048ec5d12a0010a0444a8035d59aab5ffc4453aad80483c4e91a000de00a46803805dc031ffcd06400c80483c4eb62000de00ad88024c1a797dff7ff56e5f8042c3c68a1fff7fdea28803805db30dffcd063cc38042c3bbcb1fff7fdbf2c80305217379ffae372cde801eb92cb5dfffa26e2d780382b7aaa1ffcd9cbaa88029114318200106c9c6080382b819a5ffcd9cd6698043f4c82ddfffcc1f0b7802ffa78b11ffacd8b2c48029114334a00106c9cd2802ffa897d1ffacd8f5f48040deb0dd5fff1eea375803e816c001ffe9fea0007ff6be6293dffdaf98a4f8045fe74f0a0004e8a3c27ff48340d9dffd20d03678046168ea7e0005490a9f8037d3d2d5dffcc3e1b57805815f47ea004d46a1fa7ff6f1042f1ffda3f00bc804450eb6f5fffe327dbd8036c6c5c65ffc809e71980469b2c24a00075b8092803805d44e5ffcd0621398042173d405fff54bc50180382b7c449ffcd9cc11280545f9c222003e6d4088803a7fdff65ffd6ee4fd98049617fab2001274ceac803a85b0a41ffd7059290804c3478746001dc0b1d180169239391ffd98b14e480496198072001275301c8015f9fce81ffc40f83a080432054025fff9702009803787abbb9ffcb0d7eee804f4c67ec6002a206fb18016d02ab39ffc7683ace804ec738bde00280bb2f7803d9608025ffe4cc00097ffae0ec001ffe9fea000804136112f9fff34c24be7ff65cac0a5ffd7eda0298041046b71dfff2858dc77ff701517d5ffda8035f57fff81d9b3dfffc8256cf7ff6f1042f1ffda3f00bc804358263b1fffbd478ec7ff4e486235ffd20d088d7fffe2d2411fffe0639047ff65cac76dffd7eda1db7ffeeafa9d9fffa26da767ff6c4112cdffd98b34b37fff81d95d1fffc8255747fedfa8ac05ffb6651b017ffe29295f5fff71f957d7ff4e4a594dffd20d86537ffabaff0d1ffe966ec347ff31bbe8bdffcae9ea2f80213644255fff285b0957ff6c406849ffd98b0a12801f90cbf8dfffd855fe37ff6f0f8a49ffda3ed2927ffe29354fdfff71fc53f7ff1cefbc91ffc5b6df24801fb10c3e1fffe0660f87ff31bb9f79ffcae9d7de7ffbbd7f6e1ffed70edb8803e816c001ffe9fea0007ff6be5bae1ffdaf96eb8804616846f6000548e1bd7ff68fc83c1ffda3f20f08045fe7d4ce0004e8c5338037d3d8c69ffcc3e331a804450eb6f5fffe327dbd7ff4e486235ffd20d088d805815d61de004d4628778036c6c1241ffc809d49080469b3063600075b918d80382b75819ffcd9ca60680496196cbe0012752b2f803805d42c5ffcd0620b180545facafa003e6d82be803a85961fdffd705287f80421747bb5fff54beeed803a7ff6d4dffd6eeab53804c347cf6e001dc0c3db80169239811ffd98b160480432064001fff97060008016d0291edffc768347b804961948ce0012752233803787a8205ffcb0d7081804ec7453fa00280be4fe8015f9f09d9ffc40f5276804f4c7261a002a209986803d9608025ffe4cc0009803e816c001ffe9fea0007fff67bce39fffd9ef38e803624efe69ffc5828f9a7fff8193ff1fffe064ffc803624e628dffc58268a38048ec5d12a0010a0444a8036c6c5c65ffc809e7197fffe2d2411fffe0639048036c6c1241ffc809d490804db6a58ee0023c9663b80362cb9fc9ffc5a1b7f28048df7560e00106ca5838035c81af25ffc40f3bc98048df7265200106c999480234d2fb8dff7a238ee380457f1566a0002eb259a8035c832aedffc40f9abb80457f113060002eb14c180293f5bac9ff91ec3eb2801f90d37e5fffd857df980369e6ade9ffc7687b7a80297009a3e0011e7b68f80369e6e589ffc768896280428d6b679fff7247d9e802f48b6081ffaa11a820802970009520011e79254802f48c1c01ffaa11d7008040fe9c3d9fff26e50f6803e816c001ffe9fea0007ff5cdc3dc9ffd7370f7280478d34962000b23a2587ff5fb64939ffd7ed924e80478d3a822000b23ba088035d59aab5ffc4453aad80469b2c24a00075b80927ff65cac76dffd7eda1db80469b3063600075b918d80362cb9fc9ffc5a1b7f28048c36dd4a000ffc87528036aa16c71ffc7972b1c80461678ee6000548b3b98036aa194ddffc79735378058d95fad20050544eb4803c626b519ffde787d468046166e2120005488884803c6269ba9ffde7876ea804cf5bffae0020c5cfeb8016cf7ddc9ffda8027728045fe8511a0004e8e446801656c0255ffc58290958045fe7cc8a0004e8c322803a50c00d9ffd631d036804e159b4aa0025453d2a801656bbfd1ffc5827ff4804e15974a20025452d28803cfee6729ffe26f79ca803e816c001ffe9fea0007fff3cc673dfffcf319cf8036aa1a865ffc7973a197fff2094899fffc8252268035d59afbdffc4453bef80483c4e91a000de00a46803805d44e5ffcd0621397ffeeafa9d9fffa26da7680382b75819ffcd9ca6068048df7560e00106ca5838036aa16c71ffc7972b1c804959a0ff600125553fd8037d3cb03dffcc3dfc0f80483c4da0e000de006838024c1a9e69ff7ff5779a8042c3d989dfff7fe362780382b77fd5ffcd9caff58043f4b9911fffcc1b644802ffa7f891ffacd8ce24801f5007619fffc824d868037d3dff09ffcc3e4fc280291e35aba0010a066ae803805dc90dffcd0642438042c3d3ee1fff7fe1fb8803051ffb29ffae36ceca8029114334a00106c9cd2802ffa897d1ffacd8f5f48040deb0dd5fff1eea375803e816c001ffe9fea0007ff6be5d971ffdaf9765c8045fe80d2a0004e8d34a7ff483454bdffd20d152f80469b32d0e00075b9b43803805dc031ffcd06400c8042173d405fff54bc5017ff6c4112cdffd98b34b380496196cbe0012752b2f8035c81af25ffc40f3bc980461678ee6000548b3b98037d3cb03dffcc3dfc0f805816061b2004d46e86c80382b76c4dffcd9cab1380545fb5606003e6da581803a7fe898dffd6ee72638043206aab5fff9707aad8037879990dffcb0d3643804f4c7da06002a20c6818016bf2726dffda3ecc9b8044510a2c9fffe32f8b28016f889b39ffc809b6ce80496187f4e001274efd3803a85b2fadffd7059beb804c347460a001dc0a1828016d02ab39ffc7683ace804ec738bde00280bb2f7803d9608025ffe4cc0009803e816c001ffe9fea0007fff3cc48c5fffcf312318035d595c15ffc44527057ffe89aa2f9fffa26a8be8036aa15c3dffc797270f80483c4eb62000de00ad880382b7c449ffcd9cc1127fff81d95d1fffc825574803805d42c5ffcd0620b18048df7265200106c99948036aa194ddffc797353780483c4da0e000de0068380382b76c4dffcd9cab13804959a815e00125570578024c1aa231ff7ff5788c8043f4dbf5dfffcc23fd78037d3dfb59ffcc3e4ed68042c3b8595fff7fdb165802ffa7f9e9ffacd8ce7a801f5008d39fffc82534e803805d46bdffcd0621af802911435d200106c9d748037d3efa3dffcc3e8e8f8042c3c1ba5fff7fdd6e9802ffa7bc85ffacd8bf2180291e3467a0010a0619e8030521c949ffae3742528040deb0dd5fff1eea375803e816c001ffe9fea0007feca3d9701ffb28f65c08058d959d2600505437497fed9943a9dffb6650ea78058d964d9600505463658024c1a797dff7ff56e5f80545f9c222003e6d40887fedfa8ac05ffb6651b0180545facafa003e6d82be80234d2fb8dff7a238ee38058d95fad20050544eb48024c1a9e69ff7ff5779a80545fb5606003e6da5818024c1aa231ff7ff5788c808cc855bb201201026ec8033c9d20f9ffbc16183e80545f8124e003e6cd4938033c9e99f5ffbc16767d806b3256a220099b82a88800dc8a71f5ffb664cc7d80545fa99d2003e6d767480037f077f9ff7a23adfe80545f7eb52003e6ccad48033c9dd631ffbc16458c806b32502360099b8108d80037ef8c61ff7a237318806b3231dca0099b797728038ef2c529ffd230914a803e816c001ffe9fea0007ffc65a5571fff196955c803a50a7391ffd6316ce47ffa59b6521ffe966d948803c6267189ffde786c628042c3c68a1fff7fdea28803a7fdff65ffd6ee4fd97ffe29295f5fff71f957d803a85961fdffd705287f80457f1566a0002eb259a803c626b519ffde787d468042c3d989dfff7fe3627803a7fe898dffd6ee72638043f4dbf5dfffcc23fd78033c9d20f9ffbc16183e8051a5ef3be0033868cef803787a48ddffcb0d6237804101a0931fff0f5524c8032a016cf1ffb76f2b3c801df7664b5fff71fc92d803a859e609ffd70549828025b0f19860002eb566180378791981ffcb0d1660804101abaadfff0f57eab8032a00f165ffb76f0c598022bf4deb1fff724c7ac803a4e684ddffd6287137803f5e3f221ffebecdc88803e816c001ffe9fea0007ff6be5ae8dffdaf96ba380469b308ee00075b923b7ff662caa01ffd98b2a808045fe759620004e8a658803805db30dffcd063cc38049617fab2001274ceac7ff4e4a594dffd20d865380421747bb5fff54beeed8035c832aedffc40f9abb8046166e212000548888480382b77fd5ffcd9caff58043206aab5fff9707aad8037d3dfb59ffcc3e4ed680545f8124e003e6cd493803787a48ddffcb0d6237805815abb0e004d457ec3803a7ff1e15ffd6ee9785804f4c618fa002a20563e8016bf340e5ffda3f00398049616de5200127487948016d03aec5ffc7687bb1804450f430dfffe32a0c3803a85ac885ffd7058221804ec71f8be00280b4e2f8016f89e659ffc80a0996804c345cd9e001dc04367803d9608025ffe4cc0009803e816c001ffe9fea0007ffc65a5201fff1969480803c6273f55ffde789fd57ffdc7e9795fff71fa5e5803a50ba685ffd631b9a18042c3bbcb1fff7fdbf2c803a85b0a41ffd70592907ffabaff0d1ffe966ec34803a7ff6d4dffd6eeab5380457f113060002eb14c1803c6269ba9ffde7876ea8043f4b9911fffcc1b6448037879990dffcb0d36438042c3b8595fff7fdb1658033c9e99f5ffbc16767d804101a0931fff0f5524c803a7ff1e15ffd6ee97858051a605c6a003386e71a8032a02c531ffb76f814c801df755fd9fff71f87f68037879b6c1ffcb0d3db08022bf37ce5fff7246f39803a85beaf9ffd705cabe804101b1541fff0f59550803a4e87be1ffd628eef88025b0e38520002eb1e148032a014249ffb76f2092803f5e3f221ffebecdc88803e816c001ffe9fea0007ff2b9289a1ffcae4a268804e1597a060025452e817ff2ba7cf9dffcae9f3e7804e15a56ee00254565bb80305217379ffae372cde804c3478746001dc0b1d17ff31bbe8bdffcae9ea2f804c347cf6e001dc0c3db80293f5bac9ff91ec3eb2804cf5bffae0020c5cfeb802ffa7f891ffacd8ce24804f4c7da06002a20c681802ffa7f9e9ffacd8ce7a806b3256a220099b82a888032a016cf1ffb76f2b3c804f4c618fa002a20563e8032a02c531ffb76f814c806b106dca6009930872980119d25671ffc5b6c59c804ec7454f600280be53d800f7a7aa15ffaa117a85804ec7259c600280b6671803a4e6c2cdffd62880b38059051dc1a0051034706800f7a7a009ffaa1178028059050f35e0051030cd7803b618c97dffdbfa125f801aaf1c001ffe9fea000802167e02e9fff34c20ba80162ad8085ffd7ed902180213642815fff285aa0580162acf495ffd7ed6d25801eb92cb5dfffa26e2d780169239391ffd98b14e480213644255fff285b09580169239811ffd98b1604801f90d37e5fffd857df98016cf7ddc9ffda802772801f5007619fffc824d868016bf2726dffda3ecc9b801f5008d39fffc82534e800dc8a71f5ffb664cc7d801df7664b5fff71fc92d8016bf340e5ffda3f0039801df755fd9fff71f87f680119d25671ffc5b6c59c80238a0510dfffbd4b4438014b2b1525ffd20cf549801fb11798dfffe068e638014b2b9d21ffd20d1748801a8923d99ffe966bf668012e9d65b1ffcae9896c801fb10c3e1fffe0660f88012e9e9f79ffcae9d7de801b8baf6e1ffed70edb8803e816c001ffe9fea0007ff6be62f1dffdaf98bc780461676e32000548ab8c7ff68fad855ffda3eb61580469b3990a00075bb64280382b7aaa1ffcd9cbaa880496198072001275301c7ff6c406849ffd98b0a1280432064001fff970600080369e6ade9ffc7687b7a8045fe8511a0004e8e4468037d3dff09ffcc3e4fc28044510a2c9fffe32f8b2803805d46bdffcd0621af80545fa99d2003e6d7674803a859e609ffd70549828049616de5200127487948037879b6c1ffcb0d3db0804ec7454f600280be53d8014b2b1525ffd20cf549805815fc136004d46c04d8016f88ef6dffc809cbdb80421747815fff54bee05803a7fe15d9ffd6ee5576804c347aa72001dc0ba9c8015f9f09d9ffc40f5276804f4c7261a002a209986803d9608025ffe4cc0009801eb33c001ffe9fea000801f35efc05fffd9eff01801656c28b5ffc5829a2d801f4fc2e9dfffe064ba780165e87405ffc5a1ad018029114318200106c9c608015f9fce81ffc40f83a0801f90cbf8dfffd855fe38016d0291edffc768347b80297009a3e0011e7b68f801656c0255ffc582909580291e35aba0010a066ae8016f889b39ffc809b6ce802911435d200106c9d7480037f077f9ff7a23adfe8025b0f19860002eb56618016d03aec5ffc7687bb18022bf37ce5fff7246f39800f7a7aa15ffaa117a85801fb11798dfffe068e638016f88ef6dffc809cbdb802de88a24a0023c9b8928015f9fa799ffc40f79e68025b0d94a20002eaf52880097116dbdff91ebeb6f802970009520011e79254800f7a91c01ffaa11d7008021306c3d9fff26e50f6803e816c001ffe9fea0007ff6be6717dffdaf99c5f80469b1c53200075b414c7ff662da0b9ffd98b682e8046167a452000548b91480382b819a5ffcd9cd66980432054025fff97020097ff6f0f8a49ffda3ed292804961948ce001275223380369e6e589ffc76889628045fe7cc8a0004e8c322803805dc90dffcd06424380496187f4e001274efd38037d3efa3dffcc3e8e8f80545f7eb52003e6ccad480378791981ffcb0d1660804450f430dfffe32a0c3803a85beaf9ffd705cabe804ec7259c600280b66718014b2b9d21ffd20d174880421747815fff54bee058015f9fa799ffc40f79e6805815e23b6004d4658ed803a7ff2309ffd6ee98c2804f4c705de002a2091778016f89e659ffc80a0996804c345cd9e001dc04367803d9608025ffe4cc0009803e816c001ffe9fea0007ffc65b0dbdfff196c36f803c6267669ffde786d9a7ffdc7f22cdfff71fc8b3803c6275d9dffde78a7678043f4c82ddfffcc1f0b7803787abbb9ffcb0d7eee7ffe29354fdfff71fc53f803787a8205ffcb0d708180428d6b679fff7247d9e803a50c00d9ffd631d0368042c3d3ee1fff7fe1fb8803a85b2fadffd7059beb8042c3c1ba5fff7fdd6e98033c9dd631ffbc16458c804101abaadfff0f57eab803a85ac885ffd7058221804101b1541fff0f59550803a4e6c2cdffd62880b3801a8923d99ffe966bf66803a7fe15d9ffd6ee55768025b0d94a20002eaf528803a7ff2309ffd6ee98c28051a5f3a1a0033869e868032a01fa49ffb76f4e928025b0e38520002eb1e148032a014249ffb76f2092803f5e3f221ffebecdc88803e816c001ffe9fea0007ff2b91c519ffcae47146804e15a260200254559807ff2ba7dd0dffcae9f743804cf5cb50a0020c5fd42802ffa78b11ffacd8b2c4804f4c67ec6002a206fb17ff1cefbc91ffc5b6df24804ec7453fa00280be4fe802f48b6081ffaa11a820804e159b4aa0025453d2a803051ffb29ffae36ceca804c347460a001dc0a182802ffa7bc85ffacd8bf21806b32502360099b8108d8032a00f165ffb76f0c59804ec71f8be00280b4e2f803a4e87be1ffd628eef88059051dc1a00510347068012e9d65b1ffcae9896c804c347aa72001dc0ba9c80097116dbdff91ebeb6f804f4c705de002a2091778032a01fa49ffb76f4e92806b10716ea00993095ba800f7a7a009ffaa1178028059050f35e0051030cd7803b618c97dffdbfa125f801eb33c001ffe9fea000801f35f9659fffd9f259680165e7f6c1ffc5a18db0801f2f91ac1fffd8586b0801656bbfd1ffc5827ff48029114334a00106c9cd28016d02ab39ffc7683ace801fb10c3e1fffe0660f88015f9f09d9ffc40f5276802970009520011e79254801656bbfd1ffc5827ff48029114334a00106c9cd28016d02ab39ffc7683ace80291e3467a0010a0619e80037ef8c61ff7a2373188022bf4deb1fff724c7ac8016f89e659ffc80a09968025b0e38520002eb1e14800f7a7a009ffaa117802801fb10c3e1fffe0660f88015f9f09d9ffc40f5276802970009520011e792548016f89e659ffc80a09968025b0e38520002eb1e14800f7a7a009ffaa117802802de88d2520023c9c49480097128549ff91ec31528021306c3d9fff26e50f6803e816c001ffe9fea0007ff2b91cf3dffcae473cf804cf5b67ce0020c5a9f37ff16dad6b1ffc5b6b5ac804e15974a20025452d28802ffa897d1ffacd8f5f4804ec738bde00280bb2f77ff31bb9f79ffcae9d7de804f4c7261a002a209986802f48c1c01ffaa11d700804e15974a20025452d28802ffa897d1ffacd8f5f4804ec738bde00280bb2f78030521c949ffae374252806b3231dca0099b79772803a4e684ddffd6287137804c345cd9e001dc043678032a014249ffb76f20928059050f35e0051030cd78012e9e9f79ffcae9d7de804f4c7261a002a209986800f7a91c01ffaa11d700804c345cd9e001dc043678032a014249ffb76f20928059050f35e0051030cd780097128549ff91ec3152806b1056c0a0099302b02803b618c97dffdbfa125f803ee2b0001ffe9fea0007ffbe78faedffee192ebb803cfee6729ffe26f79ca7ffbbd7f6e1ffed70edb8803cfee6729ffe26f79ca8040deb0dd5fff1eea375803d9608025ffe4cc00097ffbbd7f6e1ffed70edb8803d9608025ffe4cc00098040fe9c3d9fff26e50f6803cfee6729ffe26f79ca8040deb0dd5fff1eea375803d9608025ffe4cc00098040deb0dd5fff1eea3758038ef2c529ffd230914a803f5e3f221ffebecdc88803d9608025ffe4cc0009803f5e3f221ffebecdc88803b618c97dffdbfa125f801b8baf6e1ffed70edb8803d9608025ffe4cc00098021306c3d9fff26e50f6803d9608025ffe4cc0009803f5e3f221ffebecdc88803b618c97dffdbfa125f8021306c3d9fff26e50f6803b618c97dffdbfa125f80405fedaa5ffeff396a980000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080069080e02001a420380800ab653afe002ad94ebf8009cd137b20027344dec800ab659596002ad965658009cd1829600273460a58007c2bbd52001f0aef547ff42e6a6e1ffd0b9a9b87fcc9bb4e7dff326ed39f80041d6c456001075b1157fcc9bb0f91ff326ec3e480041daad2e001076ab4b7ffd7ae0aa9fff5eb82aa80002a24b6a0000a892da800b52209fa002d48827e8008c9a232600232688c9800b5225c16002d4897058008c9af49e002326bd278009bf4d7720026fd35dc800000000020000000000800ab653afe002ad94ebf801cfbc7dd20073ef1f7480172334bd2005c8cd2f480115c81d3a004572074e800cf8398ae0033e0e62b800f1d96c36003c765b0d7fe59e88801ff967a22007fa29522485fe8a5489217ff5db9d195ffd76e74657f9e0e79bd9fe7839e6f68011022ff36004408bfcd7ffd4707a21fff51c1e887fff7e50a81fffdf942a0800ea3aa9ba003a8eaa6e801280dfd26004a037f4980155051b1200554146c4800ed0e9a46003b43a6918012919b812004a466e048000000000200000000008009cd137b20027344dec80172334bd2005c8cd2f480279c78012009e71e004800cf834c6e0033e0d31b8005ab41b060016ad06c180107bf42c20041efd0b07feef1b45c9ffbbc6d1727fb0136aab1fec04daaac7fe5f69e3cdff97da78f37fa640c0d41fe990303508020e81ee320083a07b8c7ff2dd838ddffcb760e377ffa3417231ffe8d05c8c8012a093dce004a824f73800d5139f42003544e7d0801ad18edce006b463b738009132d08200244cb4208011823fb42004608fed0800000000020000000000800ab659596002ad9656580115c81d3a004572074e800cf834c6e0033e0d31b801cfbb796e0073eede5b80172315a46005c8c5691800f1d930ca003c764c327fe59ea0119ff967a80467f9e0eae26dfe783ab89b8011021d06600440874197fa29543971fe8a550e5c7ff5dbbae1dffd76eeb877ffd470f5c1fff51c3d707fff7e5fd51fffdf97f548015505d1160055417445800ed0eb20a003b43ac82800ea382ad6003a8e0ab5801280defb6004a037bed8012919b812004a466e048000000000200000000008009cd1829600273460a5800cf8398ae0033e0e62b8005ab41b060016ad06c180172315a46005c8c569180279c88dc2009e72237080107c087c20041f021f07feef1d2629ffbbc7498a7fa640da9adfe99036a6b8020e8123ca0083a048f27fb0137ba19fec04dee867fe5f6c16c5ff97db05b17ff2dd81badffcb7606eb7ffa3419155ffe8d06455801ad19eca6006b467b2980091329e8200244ca7a08012a08af2a004a822bca800d5137552003544dd548011823fb42004608fed08000000000200000000008007c2bbd52001f0aef54800f1d96c36003c765b0d80107bf42c20041efd0b0800f1d930ca003c764c3280107c087c20041f021f0801720b565e005c82d5977ff00a47505ffc0291d417fbbae8d315feeeba34c58000e5f5efa000397d7be7fbbae8a115feeeba28458000e5ca0fa000397283e7fe9b359631ffa6cd658c7ff4a4df2f1ffd2937cbc80181a5aa6a0060696a9a800842b3d6a00210acf5a80181a6092a006069824a800842be6a200210af9a8800e0b9dd0200382e77408000000000200000000007ff42e6a6e1ffd0b9a9b87fe59e88801ff967a22007feef1b45c9ffbbc6d1727fe59ea0119ff967a80467feef1d2629ffbbc7498a7ff00a47505ffc0291d418028c1a69be00a3069a6f806339cc386018ce730e18001bfa99560006fea655806339dff76018ce77fdd8001bf5498a0006fd52627fffff68cadfffffda32b800278baeca0009e2ebb27feddfe81d1ffb77fa0747fefe854f3dffbfa153cf7feddfd25c5ffb77f49717fefe84d171ffbfa1345c7fef11030c1ffbc440c308000000000200000000007fcc9bb4e7dff326ed39f7fa29522485fe8a5489217fb0136aab1fec04daaac7f9e0eae26dfe783ab89b7fa640da9adfe99036a6b7fbbae8d315feeeba34c5806339cc386018ce730e181b63237eea06d8c8dfba7fd8f49ada9ff63d26b6a81b036bd4e206c0daf5387fed436f1fdffb50dbc7f8015255626a005495589a8000fd01f860003f407e17fa2325fc7dfe88c97f1f7fb54db1709fed536c5c27fa5b5725cdfe96d5c9737fb469a3bddfed1a68ef77faa60b2df1fea982cb7c80000000002000000000080041d6c456001075b1157ff5db9d195ffd76e74657fe5f69e3cdff97da78f38011021d06600440874198020e8123ca0083a048f28000e5f5efa000397d7be8001bfa99560006fea6557fd8f49ada9ff63d26b6a806e47ad0da01b91eb4367fed43ce01dffb50f38077fb09858889fec26162228001a667f820006999fe08008bafbc6e0022ebef1b801dd96510e007765944380041b9737a00106e5cde7fe3b479d5dff8ed1e757800c1bbe10600306ef84180062e97c120018ba5f048000000000200000000007fcc9bb0f91ff326ec3e47f9e0e79bd9fe7839e6f67fa640c0d41fe990303507fa29543971fe8a550e5c7fb0137ba19fec04dee867fbbae8a115feeeba2845806339dff76018ce77fdd81b036bd4e206c0daf5387fed43ce01dffb50f380781b6328012a06d8ca004a7fd8f42fa49ff63d0be928015255598a00549556628000fd01b0a0003f406c27fa5b57d3a1fe96d5f4e87fb469ac33dfed1a6b0cf7fa23257381fe88c95ce07fb54da1a7dfed536869f7faa60b2df1fea982cb7c80000000002000000000080041daad2e001076ab4b8011022ff36004408bfcd8020e81ee320083a07b8c7ff5dbbae1dffd76eeb877fe5f6c16c5ff97db05b18000e5ca0fa000397283e8001bf5498a0006fd52627fed436f1fdffb50dbc7f7fb09858889fec26162227fd8f42fa49ff63d0be92806e47981e601b91e60798001a6447ae00069911eb8008bacb5b20022eb2d6c7fe3b4957b9ff8ed255ee800c1bb9c0200306ee700801dd97d74a007765f5d280041bb884600106ee21180062e97c120018ba5f048000000000200000000007ffd7ae0aa9fff5eb82aa7ffd4707a21fff51c1e887ff2dd838ddffcb760e377ffd470f5c1fff51c3d707ff2dd81badffcb7606eb7fe9b359631ffa6cd658c7fffff68cadfffffda32b8015255626a005495589a8001a667f820006999fe08015255598a00549556628001a6447ae00069911eb8035828b20e00d60a2c83801370f5cf2004dc3d73c7fe86293599ffa18a4d668001f113fe20007c44ff87fe8626b10dffa189ac438001f106ab60007c41aad7ff6df9dc51ffdb7e771480000000002000000000080002a24b6a0000a892da7fff7e50a81fffdf942a07ffa3417231ffe8d05c8c7fff7e5fd51fffdf97f547ffa3419155ffe8d064557ff4a4df2f1ffd2937cbc800278baeca0009e2ebb28000fd01f860003f407e18008bafbc6e0022ebef1b8000fd01b0a0003f406c28008bacb5b20022eb2d6c801370f5cf2004dc3d73c801fa0be37a007e82f8de7fe6a0ac151ff9a82b054800864807ae00219201eb7fe6a0801c5ff9a820071800864884f6002192213d7ffcf137951fff3c4de54800000000020000000000800b52209fa002d48827e800ea3aa9ba003a8eaa6e8012a093dce004a824f738015505d1160055417445801ad19eca6006b467b2980181a5aa6a0060696a9a7feddfe81d1ffb77fa0747fa2325fc7dfe88c97f1f801dd96510e00776594437fa5b57d3a1fe96d5f4e87fe3b4957b9ff8ed255ee7fe86293599ffa18a4d667fe6a0ac151ff9a82b05480429d3e05e010a74f81780086bf8e6a0021afe39a801a132242600684c890980067c6e2460019f1b891801476f44d20051dbd1348000000000200000000008008c9a232600232688c9801280dfd26004a037f49800d5139f42003544e7d0800ed0eb20a003b43ac8280091329e8200244ca7a0800842b3d6a00210acf5a7fefe854f3dffbfa153cf7fb54db1709fed536c5c280041b9737a00106e5cde7fb469ac33dfed1a6b0cf800c1bb9c0200306ee7008001f113fe20007c44ff8800864807ae00219201eb80086bf8e6a0021afe39a801f0062fae007c018beb80067c6608e0019f19823800e3b30d760038ecc35d800dcc920920037324824800000000020000000000800b5225c16002d48970580155051b1200554146c4801ad18edce006b463b73800ea382ad6003a8e0ab58012a08af2a004a822bca80181a6092a006069824a7feddfd25c5ffb77f49717fa5b5725cdfe96d5c9737fe3b479d5dff8ed1e7577fa23257381fe88c95ce0801dd97d74a007765f5d27fe8626b10dffa189ac437fe6a0801c5ff9a820071801a132242600684c890980067c6608e0019f1982380429d663ba010a7598ee80086bea1d60021afa875801476f44d20051dbd1348000000000200000000008008c9af49e002326bd27800ed0e9a46003b43a6918009132d08200244cb420801280defb6004a037bed800d5137552003544dd54800842be6a200210af9a87fefe84d171ffbfa1345c7fb469a3bddfed1a68ef7800c1bbe10600306ef8417fb54da1a7dfed536869f80041bb884600106ee2118001f106ab60007c41aad800864884f6002192213d80067c6e2460019f1b891800e3b30d760038ecc35d80086bea1d60021afa875801f006fc26007c01bf09800dcc9209200373248248000000000200000000008009bf4d7720026fd35dc8012919b812004a466e048011823fb42004608fed08012919b812004a466e048011823fb42004608fed0800e0b9dd0200382e77407fef11030c1ffbc440c307faa60b2df1fea982cb7c80062e97c120018ba5f047faa60b2df1fea982cb7c80062e97c120018ba5f047ff6df9dc51ffdb7e77147ffcf137951fff3c4de54801476f44d20051dbd134800dcc920920037324824801476f44d20051dbd134800dcc920920037324824801818626420060618990809a3b18001ffca5ac0007ff296b0001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac0007ff296b0001ffca5ac0007ff296b0001ffca5ac000804668e4001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000804668e4001ffca5ac000809a3b18001ffca5ac0007ff296b0001ffca5ac00080b87431b4200433f26d07fbe35caf29fef8d72bca8015fee697e0057fb9a5f80ab86caff6000f898bfd809e9089491ffdbb0852480639c97e72003f298f9c7fbe35ac2c5fef8d6b0b17fd83727931ff60dc9e4c7fcc50b84f1ff3142e13c8015fee4dd20057fb93747fcc50a7089ff31429c227fed84c0409ffb613010280639ca3b2a003f29beca7ff2b524981ffcad49260809a3b18001ffca5ac0007fbe35caf29fef8d72bca80f7d14bf020140b38fc0805d89b4e35fed795338d7fd38e39b11ff4e38e6c47feaef1d245ffabbc749180141930d11ff011bf34480f3dcfda420130e2569080c8bd6e6ae00846419ab80dd127e93200d5b85a4c805c1c4e7bdfed1df99ef80ddef0cb7a00d92a92de80a361ca139ffeef5884e8012cd3bad5fefbec1eb5809a07a6141ffc98cf850809a3b18001ffca5ac0008015fee697e0057fb9a5f805d89b4e35fed795338d80c9acac90e00882112438006aaeaef6001aababbd7ff8e4fb1bdffe393ec6f806a1f23682005933bda0805c1c33d3dfed1df2f4f807b629e7e9ff4ef8d9fa806662ee8c1fefafa1a3080c3bfd6e4e00706dbb93806a7c5e839ff0b5fda0e80954126661ffb672f99880693c5d2260055a8a489809a07643a9ffc98bf0ea7ff296b0001ffca5ac00080ab86caff6000f898bfd7fd38e39b11ff4e38e6c48006aaeaef6001aababbd80a5fcb52b9fff96134ae809d4354489ffd67bb12280578cceb06000eea6ac17fd38e33431ff4e38cd0c7fe1c0c72d1ff87031cb47fdb15b3a69ff6c56ce9a8006aaf476e001aabd1db7fdb15b27b1ff6c56c9ec7fef208d111ffbc82344480578cdbea6000eea9fa97ff2a3ce549ffca8f39527ff296b0001ffca5ac000809e9089491ffdbb085247feaef1d245ffabbc74917ff8e4fb1bdffe393ec6f809d4354489ffd67bb122809f637f9e1ffdefc5e78804bf2b4ec5ffe08203b17feaef1c761ffabbc71d87fedcb3c859ffb72cf2167fe79cbbf65ff9e72efd97ff8e4fd065ffe393f4197fe79c9d1a5ff9e7274697ff1eddbba1ffc7b76ee8804bf2af32dffe081eccb7ff1db53251ffc76d4c94804668e4001ffca5ac00080639c97e72003f298f9c80141930d11ff011bf344806a1f23682005933bda080578cceb06000eea6ac1804bf2b4ec5ffe08203b1806a8af527e005ae3049f8012cd36d91fefbec0b64802c75b3585ff628dfd61801a12b9f39ff190217ce80693c51a420055a87690801d4b79341ff25e514d0804242022a1ffb9bf38a88062ec7575a003c6905d6804620d0f09ffc93a73c2809a3b18001ffca5ac0007fbe35ac2c5fef8d6b0b180f3dcfda420130e25690805c1c33d3dfed1df2f4f7fd38e33431ff4e38cd0c7feaef1c761ffabbc71d88012cd36d91fefbec0b6480f7d190ef60140b4a3bd80c8bd8314a0084646c5280ddef3120600d92b2481805d89a91ddfed795047780dd127759600d5b83d6580a361d9b85ffeef5c6e180141906319ff011b48c6809a07a6141ffc98cf850809a3b18001ffca5ac0007fd83727931ff60dc9e4c80c8bd6e6ae00846419ab807b629e7e9ff4ef8d9fa7fe1c0c72d1ff87031cb47fedcb3c859ffb72cf216802c75b3585ff628dfd6180c8bd8314a0084646c5280b361d6ab2002ef5baac80bd80c00960057716025807b629f331ff4ef8dccc80bd80b45ae005771316b809ee465c61ffdcfff718802c75bd071ff628e241c809a1aa1c79ffc9d8e71e809a3b18001ffca5ac0007fcc50b84f1ff3142e13c80dd127e93200d5b85a4c806662ee8c1fefafa1a307fdb15b3a69ff6c56ce9a7fe79cbbf65ff9e72efd9801a12b9f39ff190217ce80ddef3120600d92b248180bd80c0096005771602580eb7cbdb9e010f6156e7806a7c5ae05ff0b5fcb8180d1f8d839600a951c0e5809da13ba1dffd7f34e87801d4b5c451ff25e4a114809ae1b9609ffccf54582809a3b18001ffca5ac0008015fee4dd20057fb9374805c1c4e7bdfed1df99ef80c3bfd6e4e00706dbb938006aaf476e001aabd1db7ff8e4fd065ffe393f41980693c51a420055a87690805d89a91ddfed7950477807b629f331ff4ef8dccc806a7c5ae05ff0b5fcb8180c9aca031a008820e0c6806662e3815fefaf9ee05809541297edffb67305fb806a1f30e46005933f391809a07643a9ffc98bf0ea809a3b18001ffca5ac0007fcc50a7089ff31429c2280ddef0cb7a00d92a92de806a7c5e839ff0b5fda0e7fdb15b27b1ff6c56c9ec7fe79c9d1a5ff9e727469801d4b79341ff25e514d080dd127759600d5b83d6580bd80b45ae005771316b80d1f8d839600a951c0e5806662e3815fefaf9ee0580eb7ce156e010f61e55b809da13350dffd7f32d43801a12abbf1ff1901defc809ae1b9609ffccf54582809a3b18001ffca5ac0007fed84c0409ffb613010280a361ca139ffeef5884e80954126661ffb672f9987fef208d111ffbc8234447ff1eddbba1ffc7b76ee8804242022a1ffb9bf38a880a361d9b85ffeef5c6e1809ee465c61ffdcfff718809da13ba1dffd7f34e87809541297edffb67305fb809da13350dffd7f32d4380a0af3f2e9ffe42b5cba80424202605ffb9bf39818099a267ac1ffc7f7feb0804668e4001ffca5ac00080639ca3b2a003f29beca8012cd3bad5fefbec1eb580693c5d2260055a8a48980578cdbea6000eea9fa9804bf2af32dffe081eccb8062ec7575a003c6905d680141906319ff011b48c6802c75bd071ff628e241c801d4b5c451ff25e4a114806a1f30e46005933f391801a12abbf1ff1901defc80424202605ffb9bf3981806a8b05b8a005ae346e2804620d0f09ffc93a73c2809a3b18001ffca5ac0007ff2b524981ffcad49260809a07a6141ffc98cf850809a07643a9ffc98bf0ea7ff2a3ce549ffca8f39527ff1db53251ffc76d4c94804620d0f09ffc93a73c2809a07a6141ffc98cf850809a1aa1c79ffc9d8e71e809ae1b9609ffccf54582809a07643a9ffc98bf0ea809ae1b9609ffccf545828099a267ac1ffc7f7feb0804620d0f09ffc93a73c2809cf0e1911ffd531e64480effa14001ffac87a000803c06e4001ffac87a0008097231c001ffac87a00080393f5e001ffac87a000807b1ed8001ffac87a000809f1518001ffac87a0008043f8e0001ffac87a0008097231c001ffac87a000806d8dfe001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000803c06e4001ffac87a0008097231c001ffac87a000805ffd24001ffac87a00080a4a424001ffac87a000809f1518001ffac87a0008041315a001ffac87a0008097231c001ffac87a00080c38e98001ffac87a000803c06e4001ffac87a0008107fae091e000c8ad2477fdfb10915dff5efc345780fa4a33fe1ffe0e637f88006d35a7d1ff5efc09f47fd4d3fa2f1ff534fe8bc80f51fcd085ffe0e674217fdcc5d28f9ff534f5a3e80725abe935ffbfbaa24d7fc9fd6068dff27f581a37fd3162c27dff4c58b09f7fdbd1eae29ff6f47ab8a7fd3160146dff4c58051b7fe1bff22d5ff86ffc8b57fdbd1f4205ff6f47d0817fe1bfff06dff86fffc1b7fe7e4f1041ff9f93c41081033f1326dfff99b9c9b7fe84021f75ff813897dd80ca733916dffd2bd945b7fe5dd2c1d5ff813880757fd84464b4dff611192d380eece1c63dffd2bdc98f7fe03647175ff61112c5d80128f9c161ff989080588097231c001ffac87a0007fdfb10915dff5efc3457814f8ff45da012adf2176800651820b5ffee60002d8088956e825feeb0e5a0980cc9ec0bc9ff3ee242f27fc8f31a24dff23cc689381393dd331600d1969cc5806ec3b23d9ffb15e70f680f7d478001ffebb9200080f2cab2079ffd792081e80ecb221a19ffbf2fc68680fecdfe28600079f38a180df6eea8a9ff8a22ea2a80da7bf4e61ff765713988103e179aee001bed26bb80e3e7c0245ff9c0640917fdfde5e411ff5fb18904813e05a030e00e4b5d0c3801773409c5ff81b3b27180a0e96d225fea649248980e622b6d81ffa4f21b607feb7f8ff31ffa2e027cc810d909cf6e0022e1c3db80c6848bfb1ffb85f6fec80393f5e001ffac87a00080fa4a33fe1ffe0e637f8800651820b5ffee60002d810784e6f960015d103e57ff53fcb649ff23cbe5927fc4bbf5001ff07d1bc0080e54c8cad1ffacb78ab47ff3cfea981ffa459a26080721ec32b5ffbecab4ad7fdbe6d42d5ff647d38b57fd136f66d9ff39bdc1b67fdc371d205ff65be5c817fed386bcadffa9c3972b7fe83e2cdb1ff95da9b6c7fe0f4e0371ff78b568dc7fe422610cdff856b6c337ff0e690385ffb87c28e180f93b63189ffdcaaf46280003c6a1fdffd60ba07f80c9e8121b9ffc572e06e7fc88d8fc45ff171827117fcb6e1fa65ff229a669980f017fcc11ffd7e54b047feafc217b9ff810a7dee801872f2b21ffb01ddac8807b1ed8001ffac87a0008006d35a7d1ff5efc09f48088956e825feeb0e5a097ff53fcb649ff23cbe592814f9027e0a012adfef82810a29c6a5a00d197ca9680329e1f95dffee5f2e57809d8af8319ff3ee480c6806ec38f951ffb15de65480d0b1ed835ffebb8660d80d7ac08a4a0007a0d29280b359b4ca5ff7657832980cba85a895ffd7921a2580dcbf68122001bee504880c58fdd60dffbf30258380b84cfc1a5ff8a24a06980bcc5a91f1ff9c07547c800700e2665ff5fb229998077645e321fea64a18c87fe8b831d5dffa2e0c75781148070b8200e4b642e080de7c571d20022e20c748014ab8ed75ff81b3035d80b70e9ae71ffa4f30b9c809cff3ffb1ffb85f6fec809f1518001ffac87a0007fd4d3fa2f1ff534fe8bc80cc9ec0bc9ff3ee242f27fc4bbf5001ff07d1bc00810a29c6a5a00d197ca968174dcaca4a01c01202927ff10863699ffa4599da680e247ba24dff95862893806df7eae05ffae2f538180f7b49896dffcb71b25b80e733dbec9ff896ebfb280e0645ea0dff6e30ca83812823df326008d2eccc981256ea8412008259f10480ed951c47dffa2f3c11f80d3e5d0d3dff3c36934f80d4c26510dff3fa8e4437fd0b897a75ff42e25e9d80c8ccc2da5ff2f9a4b698003f198271ff5375009c813cde659de00f65516778135791518600c283a4617fed3f7e8adff8a17f22b80f7fc99025ffec59a40980bc94a7a61ff909fde988043f8e0001ffac87a00080f51fcd085ffe0e674217fc8f31a24dff23cc689380e54c8cad1ffacb78ab480329e1f95dffee5f2e577ff10863699ffa4599da6810a4c68b6e0015d0f2db7fc1f45d8fdff07d1763f80721ec0d21ffbecaab487fe1114d55dff647d45577ff262a8f65ffa9c2b3d97fe61f8924dff78b634937fd6619c38dff39be80e37fe94cf6e19ff856beb867fe161e197dff65bf965f7fed6893009ff95da5c027ff6112b1ddffb87cbc7780f41102c75ffdcab4b1d7fc5c6566f1ff171959bc80c3cb3035dffd7e560d7800303c4ff1ffd60af3fc7fe8346770dff8109adc380f36d46b21ffc57282c87fc8a6bc9c9ff229af272801872f2b21ffb01ddac88097231c001ffac87a0007fdcc5d28f9ff534f5a3e81393dd331600d1969cc57ff3cfea981ffa459a260809d8af8319ff3ee480c680e247ba24dff958628937fc1f45d8fdff07d1763f8174dc83d8601c0115f61806df817ef1ffae3007bc80efc2dc48dffcb72b123812031a548e008d2dd52380e5a309965ffa2f3665980df41dce15ff896eb38580cbf3cab81ff3c366ae080d8723c0fdff6e30303f811d7c8a9d20082596a7480ccd02da59ff3fa7f6967fd8aa63da1ff42e19f6881426cf7f5200f6532fd480198c3aa89ff8a179aa280c33e2b7e9ff2f9c1dfa80f7fcf49a9ffec5b126a7fd7a4b632dff5374c0cb813578e45a600c282e16980bc94a7a61ff909fde98806d8dfe001ffac87a00080725abe935ffbfbaa24d806ec3b23d9ffb15e70f680721ec32b5ffbecab4ad806ec38f951ffb15de654806df7eae05ffae2f538180721ec0d21ffbecaab48806df817ef1ffae3007bc807bb169685ffe5154da1805e2e363a1ff6f0880e880677aa53f5ff943a3cfd805c5af5b61ff67bb7ed880677a5edf9ff9439237e8069a597d51ff9ce60754805c5ad812dff67bb084b8069a5d16ddff9ce6edb78054fe12e9dff4a47f3a7806b5659e89ffa3a90fa2806c0257549ffa659055280705e60e35ffb7c92b8d806c021f391ffa65824e480695f049ddff9bcbba7780705e46d95ffb7c8c36580695f24d01ff9bcc3b408068f3a0871ff9a1e2a1c809f1518001ffac87a0007fc9fd6068dff27f581a380f7d478001ffebb920007fdbe6d42d5ff647d38b580d0b1ed835ffebb8660d80f7b49896dffcb71b25b7fe1114d55dff647d455780efc2dc48dffcb72b123805e2e363a1ff6f0880e8816192386b20172e831ac810eb954f8a002784a3e2813119885ea00b105717a810eb91b29a002783bca680d1fec0a95ff349a52a58131194971600b10475c580d1feeeef5ff349b0bbd80f0a10b4bdffaf237d2f7fc35d04b71ff0d7412dc810e1516d2e0044bb9b4b800243ee729ff4cbe59ca811077ef0e60044bb3c39812477d8ca6007e7eb3297fdde8ffd1dff4cbdf747811c85e842a007e7ee10a80d9efa1af200060bc6bc809f1518001ffac87a0007fd3162c27dff4c58b09f80f2cab2079ffd792081e7fd136f66d9ff39bdc1b680d7ac08a4a0007a0d29280e733dbec9ff896ebfb27ff262a8f65ffa9c2b3d9812031a548e008d2dd52380677aa53f5ff943a3cfd810eb954f8a002784a3e28183285f26201f940cc98810fc71ea7a002bbbca9e809a3607365fe55776cd980ad8742bc5fea2bc5af180f5fb1eb65ffc48bcad98147807bfa6010aa13fe980f4fc40b3dffc09052cf7fd9c30fd01ff670c3f4081015e0986e0011df661b80256872601ffd950698080e3e57f4edff92717d3b810334608edfff970d23b7fd8cbe82c1ff384998b080f687fda25ffe687368980c778490d1ffbc2e6434809f1518001ffac87a0007fdbd1eae29ff6f47ab8a80ecb221a19ffbf2fc6867fdc371d205ff65be5c8180b359b4ca5ff7657832980e0645ea0dff6e30ca837fe61f8924dff78b6349380e5a309965ffa2f36659805c5af5b61ff67bb7ed8813119885ea00b105717a810fc71ea7a002bbbca9e81619a255c6017307e57180f5fad73d9ffc48aacf680d2c2e64e9ff37aae93a81351ee502200c11ae40880ecbf324b9ff9f9c192e80ff628b05dffea297c177fddcf0c0f1ff773c303c810c70fd0e2003e2b34388009cb19a29ff6adb068a80f4c52f961ffd5f03e588115982caee00430002bb7fe1ffdf721ff5d1975c88102063d9aa001480366a80cfa84a0a1ffdcee6828809f1518001ffac87a0007fd3160146dff4c58051b80fecdfe28600079f38a17fed386bcadffa9c3972b80cba85a895ffd7921a25812823df326008d2eccc97fd6619c38dff39be80e380df41dce15ff896eb38580677a5edf9ff9439237e810eb91b29a002783bca6809a3607365fe55776cd980f5fad73d9ffc48aacf6818328df83e01f942ce0f814780bb3c6010aa23cf1810fc6d77ee002bbaadfb80ad8704b59fea2bb62d680f4fc330f1ffc0901c3c7fd9c3110e1ff670c443880e18230595ff927001657ffd26b41edff3849707b8103c1152960011dfd4a580fe7a04e35ffe687638d80010da1e05ffd9507f8180fb4266229fff970d88a80c778490d1ffbc2e6434809f1518001ffac87a0007fe1bff22d5ff86ffc8b580df6eea8a9ff8a22ea2a7fe83e2cdb1ff95da9b6c80dcbf68122001bee504881256ea8412008259f1047fe94cf6e19ff856beb8680cbf3cab81ff3c366ae08069a597d51ff9ce6075480d1fec0a95ff349a52a580ad8742bc5fea2bc5af180d2c2e64e9ff37aae93a814780bb3c6010aa23cf18178cf9fcb601cfddcf2d80ecbf67545ff9f9ced5180e5d59c415ff83f5c1058108a72b89e000f3bfe277ff9a4a7ffdffe6929fff80b2efa6eddfed825dbb78017d8e3175ffa3122c5d80f0d448ffdffc62ca3ff80d723b32d9ff492e1cb6800a2a241cdfffdc2887380d0884dbc5ff4e8876f180b705d0061ff7a648018809f1518001ffac87a0007fdbd1f4205ff6f47d08180da7bf4e61ff765713987fe0f4e0371ff78b568dc80c58fdd60dffbf30258380ed951c47dffa2f3c11f7fe161e197dff65bf965f80d8723c0fdff6e30303f805c5ad812dff67bb084b8131194971600b10475c580f5fb1eb65ffc48bcad981351ee502200c11ae408810fc6d77ee002bbaadfb80ecbf67545ff9f9ced51816199a42a6017305e0a980d2c2e30a5ff37aadc2980ff62a096dffea29d25b7fddcf23fd5ff773c8ff580f261fdf49ffd5ef37d280065ad6d6dff5d19fb5b810ed3f8602003e2b61808109f8392a600148034a97fe5704330dff6adb04c3810da5f91d60042ff247580cfa84a0a1ffdcee6828809f1518001ffac87a0007fe1bfff06dff86fffc1b8103e179aee001bed26bb7fe422610cdff856b6c3380b84cfc1a5ff8a24a06980d3e5d0d3dff3c36934f7fed6893009ff95da5c02811d7c8a9d20082596a748069a5d16ddff9ce6edb780d1feeeef5ff349b0bbd8147807bfa6010aa13fe980ecbf324b9ff9f9c192e80ad8704b59fea2bb62d680e5d59c415ff83f5c10580d2c2e30a5ff37aadc298178cfa490a01cfdde2428108a731ae6000f3c16b97ff9a4ab339ffe692acce80ee712c621ffc62bf188802e84f4cd1fffdc2733480b552ac151fed826305480d87a43991ff4e885e647ff37e21291ffa3127ca480cf3169b49ff492ce6d280b705d0061ff7a648018809f1518001ffac87a0007fe7e4f1041ff9f93c41080e3e7c0245ff9c0640917ff0e690385ffb87c28e180bcc5a91f1ff9c07547c80d4c26510dff3fa8e4437ff6112b1ddffb87cbc7780ccd02da59ff3fa7f6968054fe12e9dff4a47f3a780f0a10b4bdffaf237d2f80f4fc40b3dffc09052cf80ff628b05dffea297c1780f4fc330f1ffc0901c3c8108a72b89e000f3bfe2780ff62a096dffea29d25b8108a731ae6000f3c16b98165667b3520182393cd48001a4b0856000692c21580ce39b0009ff454e00028022db4afb5ffcf1bcbed80d09cdc1b1ff454ef06c80cd6a66c5dff2248eb177ffe805863dffcf1b598f80c57867f6dff2248dfdb80c82966ec1ffbef2dbb0803c06e4001ffac87a00081033f1326dfff99b9c9b7fdfde5e411ff5fb1890480f93b63189ffdcaaf462800700e2665ff5fb229997fd0b897a75ff42e25e9d80f41102c75ffdcab4b1d7fd8aa63da1ff42e19f68806b5659e89ffa3a90fa27fc35d04b71ff0d7412dc7fd9c30fd01ff670c3f407fddcf0c0f1ff773c303c7fd9c3110e1ff670c44387ff9a4a7ffdffe6929fff7fddcf23fd5ff773c8ff57ff9a4ab339ffe692acce8001a4b0856000692c2158116cd0d63a0047d3858e7fd67f2c5d9ff3a34c17680cf563fbedffe649aefb7fd41c600f9ff3a35503e7fc1b341f3dff06cd07cf80f3b10e5d5ffe64991757fc9a53e74dff06cd09d3800f43d4c61ff8b6163188097231c001ffac87a0007fe84021f75ff813897dd813e05a030e00e4b5d0c380003c6a1fdffd60ba07f8077645e321fea64a18c880c8ccc2da5ff2f9a4b697fc5c6566f1ff171959bc81426cf7f5200f6532fd4806c0257549ffa6590552810e1516d2e0044bb9b4b81015e0986e0011df661b810c70fd0e2003e2b343880e18230595ff9270016580b2efa6eddfed825dbb780f261fdf49ffd5ef37d280ee712c621ffc62bf18880ce39b0009ff454e00027fd67f2c5d9ff3a34c1768183831091e01faab92478014f097a41ff77a90e9080a620e4f5dfebb2703d78101c4b540a00137a15027fd508666a1ff490381a8813856691f600cdf8f47d80c61787791ffb6ab5de4805ffd24001ffac87a00080ca733916dffd2bd945b801773409c5ff81b3b27180c9e8121b9ffc572e06e7fe8b831d5dffa2e0c7578003f198271ff5375009c80c3cb3035dffd7e560d780198c3aa89ff8a179aa280705e60e35ffb7c92b8d800243ee729ff4cbe59ca80256872601ffd95069808009cb19a29ff6adb068a7ffd26b41edff3849707b8017d8e3175ffa3122c5d80065ad6d6dff5d19fb5b802e84f4cd1fffdc273348022db4afb5ffcf1bcbed80cf563fbedffe649aefb8014f097a41ff77a90e908117675ee2a004a3ccb8a7ffbc64cee9ff490403ba7feeba0aa71fefe96ca9c80b820b6bd1ff9e1d62f48011b38af89ff6ab4dbe2803e1a84c61ffa0a6f31880a4a424001ffac87a0007fe5dd2c1d5ff8138807580a0e96d225fea64924897fc88d8fc45ff1718271181148070b8200e4b642e0813cde659de00f6551677800303c4ff1ffd60af3fc80c33e2b7e9ff2f9c1dfa806c021f391ffa65824e4811077ef0e60044bb3c3980e3e57f4edff92717d3b80f4c52f961ffd5f03e588103c1152960011dfd4a580f0d448ffdffc62ca3ff810ed3f8602003e2b618080b552ac151fed826305480d09cdc1b1ff454ef06c7fd41c600f9ff3a35503e80a620e4f5dfebb2703d77ffbc64cee9ff490403ba818383ad14e01faae04538132c7bfb8200cdfa7ee07fe8a3a5b61ff77a88ed880fc35d48b600137ac22d80c61787791ffb6ab5de4809f1518001ffac87a0007fd84464b4dff611192d380e622b6d81ffa4f21b607fcb6e1fa65ff229a669980de7c571d20022e20c748135791518600c283a4617fe8346770dff8109adc380f7fcf49a9ffec5b126a80695f049ddff9bcbba77812477d8ca6007e7eb329810334608edfff970d23b8115982caee00430002bb80fe7a04e35ffe687638d80d723b32d9ff492e1cb68109f8392a600148034a980d87a43991ff4e885e6480cd6a66c5dff2248eb177fc1b341f3dff06cd07cf8101c4b540a00137a15027feeba0aa71fefe96ca9c8132c7bfb8200cdfa7ee0818abac3d3e02178a5f4f7fe566cbd8dff6ab527638105f3109aa002433826a80c64d01031ffb781440c8041315a001ffac87a00080eece1c63dffd2bdc98f7feb7f8ff31ffa2e027cc80f017fcc11ffd7e54b048014ab8ed75ff81b3035d7fed3f7e8adff8a17f22b80f36d46b21ffc57282c87fd7a4b632dff5374c0cb80705e46d95ffb7c8c3657fdde8ffd1dff4cbdf7477fd8cbe82c1ff384998b07fe1ffdf721ff5d1975c880010da1e05ffd9507f81800a2a241cdfffdc288737fe5704330dff6adb04c37ff37e21291ffa3127ca47ffe805863dffcf1b598f80f3b10e5d5ffe64991757fd508666a1ff490381a880b820b6bd1ff9e1d62f47fe8a3a5b61ff77a88ed87fe566cbd8dff6ab5276381149ff9476004a3d4d1d7fc26d2dfedfefe969ffb80149538c61ffa0a6f3188097231c001ffac87a0007fe03647175ff61112c5d810d909cf6e0022e1c3db7feafc217b9ff810a7dee80b70e9ae71ffa4f30b9c80f7fc99025ffec59a4097fc8a6bc9c9ff229af272813578e45a600c282e16980695f24d01ff9bcc3b40811c85e842a007e7ee10a80f687fda25ffe68736898102063d9aa001480366a80fb4266229fff970d88a80d0884dbc5ff4e8876f1810da5f91d60042ff247580cf3169b49ff492ce6d280c57867f6dff2248dfdb7fc9a53e74dff06cd09d3813856691f600cdf8f47d8011b38af89ff6ab4dbe280fc35d48b600137ac22d8105f3109aa002433826a7fc26d2dfedfefe969ffb818aba9f30a021789ccc280c64d01031ffb781440c80c38e98001ffac87a00080128f9c161ff9890805880c6848bfb1ffb85f6fec801872f2b21ffb01ddac8809cff3ffb1ffb85f6fec80bc94a7a61ff909fde98801872f2b21ffb01ddac880bc94a7a61ff909fde988068f3a0871ff9a1e2a1c80d9efa1af200060bc6bc80c778490d1ffbc2e643480cfa84a0a1ffdcee682880c778490d1ffbc2e643480b705d0061ff7a64801880cfa84a0a1ffdcee682880b705d0061ff7a64801880c82966ec1ffbef2dbb0800f43d4c61ff8b61631880c61787791ffb6ab5de4803e1a84c61ffa0a6f31880c61787791ffb6ab5de480c64d01031ffb781440c80149538c61ffa0a6f31880c64d01031ffb781440c80d9e6ea8420005e8ea1080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb7594000803cb522001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb759400080d0df68001ffb7594000803cb522001ffb759400080d0df68001ffb7594000805f5adc001ffb75940007fedd650001ffb759400080eba7affd600227a5ff57fcece46ff1ff3b391bfc80e5cef97d6000b1785f57fdcf44b2d9ff73d12cb67fe21aa8749ff886aa1d280dbb671cc9ffe2b567327fd6ed4a3b5ff5bb528ed80890d10565ffd38b29597fceceae2ddff3b3ab8b77fe1aeac1edff86bab07b7fe2f32bce1ff8bccaf387fd6edbbbb1ff5bb6eeec7fe8bfd6355ffa2ff58d57ff7875f039ffde1d7c0e80e5cee7fb2000b173fec7fe2f2e6a2dff8bcb9a8b80ddc3d81ddffeaeb00777fe21afc83dff886bf20f7fc54e022f5ff153808bd80890d1db95ffd38b5ee57ff7875226dffde1d489b805c9d42951ffac62da5480d0df68001ffb75940007fcece46ff1ff3b391bfc815d556c6da01e93151b67fb9d58a361fee75628d880c5a528421ff8a70410880db46d2639ffe0f6e98e7fce32ac601ff38cab1808131985c412013a3d11048032f31d4f5ff90512d3d80f14fb766a00391a7d9a80e57ecb4be0009d6cd2f80ef6303e3e003167af8f80eeebc7a5a002f8abe9680d9ba4dd4dffdac4d75380d955dd6d1ffd93315b47fc7b73794dff1edcde53812e875a1a2012df908687fec5213f31ffb1484fcc809871bf891fed5a29e2480ed22be7f600286699fd80213f3b379ff4981a4de80d407a2c99ffc3fa2b26807065a13c1fffb8454f07fedd650001ffb759400080e5cef97d6000b1785f57fb9d58a361fee75628d881184960e9600d50123a57fe2f1c1365ff8bc704d97fd52f4c629ff54bd318a80e6f9f0ff6000fc363fd7fcf7fe29bdff3dff8a6f8097ae127be000e0f31ef7fc7b743d99ff1edd0f667fee3e83721ffb8fa0dc87fbb5ab4625feed6ad1897fbbdd9c119feef7670467ff2bcfd6fdffcaf3f5bf7fc90212a15ff24084a8580da52de129ffdd27184a7fd3e53b56dff4f94ed5b80dd1fbf67dffe85a9d9f7ff0b9621c9ffc2e588727fbd0bee931fef42fba4c8086dd01b55ffcacaeed58004a2132ce0012884cb38050d2d4ea1ff7d3923a880d0df68001ffb75940007fdcf44b2d9ff73d12cb680c5a528421ff8a7041087fe2f1c1365ff8bc704d98122e64843e00ff74c10f810d928514e00aa25b4537ff9c497651ffe7125d9480b60bfea45ff4c0b9a918044eea31c9ffd83f447280c5a5342f5ff8a7070bd809963a0e91fed96a23a480a41a47dddff0444bf7780b60c047a1ff4c0bb1e880b33d975e9ff40d1fd7a80b6457db29ff4cf196ca7fe2f1bf04dff8bc6fc1380a41a646d5ff044531b57fd4de1bb6dff53786edb810d927678e00aa2579e3811505e55c600c7f335718044eea4749ffd83f49d280b64597d81ff4cf1ff60805f37464a9ffb6cae92a80d0df68001ffb75940007fe21aa8749ff886aa1d280db46d2639ffe0f6e98e7fd52f4c629ff54bd318a810d928514e00aa25b4538144b96d1d60186c154757ff5b632865ffd6d8ca1980ce200a35dffac5bc8d780404f5c259ffc5c22896809871d23bdfed5a2e8ef80afaf41511ff3298a54480934123e99fec0e02fa680a8ec966ddff178df9b780b4cc91dedff470de77b80ca7972fc9ff9dc16bf27ff0b993d61ffc2e64f5880bc676d159ff657954567fd01a47bc1ff40691ef080f20de3b62003c132ed8811e882b48a00edfc4d22803f2af9615ffc1309d8580b393b9f3dff422a87cf805fc6f7dd1ffb909af747fedd650001ffb759400080dbb671cc9ffe2b567327fce32ac601ff38cab18080e6f9f0ff6000fc363fd7ff9c497651ffe7125d947ff5b632865ffd6d8ca1980e760af6de00115e5db77fc74f65265ff1d3d9499808f4beca49ffec869a927fce32ba7b1ff38cae9ec7fdc16975a5ff705a5d697fc5f9f9b45ff17e7e6d17fc74f69f99ff1d3da7e67fe32d19a6dff8cb4669b7fdf178e4fdff7c5e393f80e6f9c73d6000fc2bcf57fc5f9f5555ff17e7d55580d787a1335ffd1fa24cd7ff5b637a45ffd6d8de917fd69a49101ff5a692440808f4bd875dffec8649d77fdf17c4775ff7c5f11dd80550936131ff8e12a84c80d0df68001ffb75940007fd6ed4a3b5ff5bb528ed8131985c412013a3d11047fcf7fe29bdff3dff8a6f80b60bfea45ff4c0b9a9180ce200a35dffac5bc8d77fc74f65265ff1d3d94998173068e95a023ff5da56803dc6e854dffbba0595380eeebd9166002f8b045980fa055e3d2005bf118f480d8c7e3015ffd6fb2c0580c9a301915ff9a67a64580e0bf28879fff6d8421e80b9b5599c1ff5ab106707fbbdd90081feef764020814f4d3ce5201b11093947feaae7bc55ffaab9ef1580a8ec81b2dff178da6cb80e7b6c73960012b6bce5800e84d9025fefe981c09810e151e68e00ac3019a380724db8662000324b198803cb522001ffb759400080890d10565ffd38b29598032f31d4f5ff90512d3d8097ae127be000e0f31ef8044eea31c9ffd83f447280404f5c259ffc5c22896808f4beca49ffec869a92803dc6e854dffbba0595380a887ccfe60051761bf980213f35f49ff49818fd2803104e8a1dff88985a87800e3bc2addfefd73c2b7800e84c478dfefe97c9e3803757aac8dffa1e3632380131ad1149ff10effc528086dd14f61ffcacb3bd880372019e0dffa1051f8380887157d9dffd11c4767803f2afe725ffc130b1c98027b133981ff63498660807aa59a16dff99ed505b8046bb701c5ffdf7278718059053a0d1ff9e02b83480d0df68001ffb75940007fceceae2ddff3b3ab8b780f14fb766a00391a7d9a7fc7b743d99ff1edd0f6680c5a5342f5ff8a7070bd809871d23bdfed5a2e8ef7fce32ba7b1ff38cae9ec80eeebd9166002f8b045980213f35f49ff49818fd2815d55130d201e92fec3480e57ec50820009d6b420812e8730fd6012df863f5813197f4e66013a3b739980d9ba2bcadffdac44f2b80d40752841ffc3f8ea107fb9d56d82dfee755b60b80ef6302dda003167ab767fec523100dffb148c40380db46c51f1ffe0f6b47c80ed22d22f2002866e8bc8032f330cddff90517b3780d95609ea5ffd933c7a9807065a13c1fffb8454f080d0df68001ffb75940007fe1aeac1edff86bab07b80e57ecb4be0009d6cd2f7fee3e83721ffb8fa0dc8809963a0e91fed96a23a480afaf41511ff3298a5447fdc16975a5ff705a5d6980fa055e3d2005bf118f4803104e8a1dff88985a8780e57ec50820009d6b4208127428274a0110e5a9d280ef23e418600306b306180fa052b332005bf04ccc80f8678ad96005579cb6580d9a09f27dffda5e1c9f7fee3e58635ffb8f9618d80ef23dd1fa00306b147e7ff107872e9ffc41e1cba80afaf74b65ff329972d980bc9a3e00dff66449803803104f3ba9ff889886ea80d9a0cc071ffda5ed01c805b30ab779ffa6b07dde80d0df68001ffb75940007fe2f32bce1ff8bccaf3880ef6303e3e003167af8f7fbb5ab4625feed6ad18980a41a47dddff0444bf7780934123e99fec0e02fa67fc5f9f9b45ff17e7e6d180d8c7e3015ffd6fb2c05800e3bc2addfefd73c2b7812e8730fd6012df863f580ef23e418600306b30618180a8dbaae02767f0eab814f4d378e201b1107e3880ece503a0600276fae8181119abf66e00ba469d9b7fd3e526f85ff4f949be180f7e62e08200537458207fe7c9ba7f9ff9f26e9fe80bc678c659ff6579d19680e63a94416000cc5f105803720076d5ffa104d5b580d47d10c95ffc5cfe3258070104cd89fffa2f036280d0df68001ffb75940007fd6edbbbb1ff5bb6eeec80eeebc7a5a002f8abe967fbbdd9c119feef76704680b60c047a1ff4c0bb1e880a8ec966ddff178df9b77fc74f69f99ff1d3da7e680c9a301915ff9a67a645800e84c478dfefe97c9e3813197f4e66013a3b739980fa052b332005bf04ccc814f4d378e201b1107e388173066b73a023ff54dce80e0bf62a91fff6d92aa4810e15629fa00ac312a7e7fcf7fcd02dff3dff340b80d8c7d8ae9ffd6fb02ba7feaae9d3f5ffaaba74fd80ce2002f05ffac5babc180e7b6b31da0012b66c76803dc6f3ff9ffbba087fe80b9b52e109ff5ab0584280724db8662000324b19880d0df68001ffb75940007fe8bfd6355ffa2ff58d580d9ba4dd4dffdac4d7537ff2bcfd6fdffcaf3f5bf80b33d975e9ff40d1fd7a80b4cc91dedff470de77b7fe32d19a6dff8cb4669b80e0bf28879fff6d8421e803757aac8dffa1e3632380d9ba2bcadffdac44f2b80f8678ad96005579cb6580ece503a0600276fae8180e0bf62a91fff6d92aa481063da613e008cd2384f80d823694e5ffd46945397ff2bd39019ffcaf4e40680ece4c9fba00276ec7ee7fea89caf15ffaa272bc580b4cc9c0d1ff470e103480c00c8163dff740da58f803757d6591ffa1e4116480d823307c9ffd46861f280544f68279ff8b2b709e80d0df68001ffb75940007ff7875f039ffde1d7c0e80d955dd6d1ffd93315b47fc90212a15ff24084a8580b6457db29ff4cf196ca80ca7972fc9ff9dc16bf27fdf178e4fdff7c5e393f80b9b5599c1ff5ab1067080131ad1149ff10effc5280d40752841ffc3f8ea1080d9a09f27dffda5e1c9f81119abf66e00ba469d9b810e15629fa00ac312a7e80d823694e5ffd46945398168f298dde0217a603778004a22b0b6001288ac2d80d47d182edffc5d000bb7ff06f4be99ffc1bd2fa680b393e1489ff422b252280ccec20ef9ffa78c23be8046bb64281ffdf7248a080a1f3f6481fefbab792080669f1e961ffd46a4a587fedd650001ffb759400080e5cee7fb2000b173fec7fc7b73794dff1edcde5380da52de129ffdd27184a7fe2f1bf04dff8bc6fc137ff0b993d61ffc2e64f5880e6f9c73d6000fc2bcf57fbbdd90081feef7640208086dd14f61ffcacb3bd87fb9d56d82dfee755b60b7fee3e58635ffb8f9618d7fd3e526f85ff4f949be17fcf7fcd02dff3dff340b7ff2bd39019ffcaf4e4068004a22b0b6001288ac2d8118497be8200d5018fa07fbb5ace009feed6b380280dd1faf575ffe85a5d5d7fd52f71459ff54bdc5167fbd0bf1d71fef42fc75c8097ae0096a000e0eea5a7fc9020c079ff2408301e8050d2d4ea1ff7d3923a880d0df68001ffb75940007fe2f2e6a2dff8bcb9a8b812e875a1a2012df908687fd3e53b56dff4f94ed5b80a41a646d5ff044531b580bc676d159ff657954567fc5f9f5555ff17e7d555814f4d3ce5201b110939480372019e0dffa1051f8380ef6302dda003167ab7680ef23dd1fa00306b147e80f7e62e082005374582080d8c7d8ae9ffd6fb02ba80ece4c9fba00276ec7ee80d47d182edffc5d000bb7fbb5ace009feed6b38028180a8c507202767eb41c7fe7c98bdd5ff9f262f7580934154d75fec0e0f35d80e63abdeea000cc697ba800e3baefb9fefd7373ee81119ae4ec200ba4733b08070104cd89fffa2f03627fedd650001ffb759400080ddc3d81ddffeaeb00777fec5213f31ffb1484fcc80dd1fbf67dffe85a9d9f7fd4de1bb6dff53786edb7fd01a47bc1ff40691ef080d787a1335ffd1fa24cd7feaae7bc55ffaab9ef1580887157d9dffd11c47677fec523100dffb148c4037ff107872e9ffc41e1cba7fe7c9ba7f9ff9f26e9fe7feaae9d3f5ffaaba74fd7fea89caf15ffaa272bc57ff06f4be99ffc1bd2fa680dd1faf575ffe85a5d5d7fe7c98bdd5ff9f262f7580f008ca8f20033feca3c7fd01a715f9ff4069c57e7fab206b63dfeac81ad8f808871679edffd11c867b7ff06f13e9dffc1bc4fa7805f5749e09ffb74af78280d0df68001ffb75940007fe21afc83dff886bf20f809871bf891fed5a29e247ff0b9621c9ffc2e58872810d927678e00aa2579e380f20de3b62003c132ed87ff5b637a45ffd6d8de9180a8ec81b2dff178da6cb803f2afe725ffc130b1c980db46c51f1ffe0f6b47c80afaf74b65ff329972d980bc678c659ff6579d19680ce2002f05ffac5babc180b4cc9c0d1ff470e103480b393e1489ff422b25227fd52f71459ff54bdc51680934154d75fec0e0f35d7fd01a715f9ff4069c57e8144b90affe0186bfcbff811e87fee7e00edfb9b9f80404f72b01ffc5c282c080ca793e821ff9dc09a08805fc6f7dd1ffb909af7480d0df68001ffb75940007fc54e022f5ff153808bd80ed22be7f600286699fd7fbd0bee931fef42fba4c811505e55c600c7f33571811e882b48a00edfc4d227fd69a49101ff5a69244080e7b6c73960012b6bce58027b133981ff6349866080ed22d22f2002866e8bc80bc9a3e00dff6644980380e63a94416000cc5f10580e7b6b31da0012b66c7680c00c8163dff740da58f80ccec20ef9ffa78c23be7fbd0bf1d71fef42fc75c80e63abdeea000cc697ba7fab206b63dfeac81ad8f811e87fee7e00edfb9b9f8185cff7a56028b1b7e958027b136cd9ff6349933680ccec5a599ffa78d0966806a6c58661ffe39f3198803cb522001ffb759400080890d1db95ffd38b5ee580213f3b379ff4981a4de8086dd01b55ffcacaeed58044eea4749ffd83f49d2803f2af9615ffc1309d85808f4bd875dffec8649d7800e84d9025fefe981c09807aa59a16dff99ed505b8032f330cddff90517b37803104f3ba9ff889886ea803720076d5ffa104d5b5803dc6f3ff9ffbba087fe803757d6591ffa1e411648046bb64281ffdf7248a08097ae0096a000e0eea5a800e3baefb9fefd7373ee808871679edffd11c867b80404f72b01ffc5c282c08027b136cd9ff6349933680a887a4d160051757b4580131abb13dff10efa44f8059053a0d1ff9e02b83480d0df68001ffb75940007ff7875226dffde1d489b80d407a2c99ffc3fa2b268004a2132ce0012884cb380b64597d81ff4cf1ff6080b393b9f3dff422a87cf7fdf17c4775ff7c5f11dd810e151e68e00ac3019a38046bb701c5ffdf72787180d95609ea5ffd933c7a980d9a0cc071ffda5ed01c80d47d10c95ffc5cfe32580b9b52e109ff5ab0584280d823307c9ffd46861f280a1f3f6481fefbab79207fc9020c079ff2408301e81119ae4ec200ba4733b07ff06f13e9dffc1bc4fa780ca793e821ff9dc09a0880ccec5a599ffa78d096680131abb13dff10efa44f8168f2ed2c60217a754b180669f1e961ffd46a4a58805f5adc001ffb7594000805c9d42951ffac62da54807065a13c1fffb8454f08050d2d4ea1ff7d3923a8805f37464a9ffb6cae92a805fc6f7dd1ffb909af7480550936131ff8e12a84c80724db8662000324b1988059053a0d1ff9e02b834807065a13c1fffb8454f0805b30ab779ffa6b07dde8070104cd89fffa2f036280724db8662000324b19880544f68279ff8b2b709e80669f1e961ffd46a4a588050d2d4ea1ff7d3923a88070104cd89fffa2f0362805f5749e09ffb74af782805fc6f7dd1ffb909af74806a6c58661ffe39f31988059053a0d1ff9e02b83480669f1e961ffd46a4a58806ee146791fff572e9e4800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000802940fe70e00a503f9c38000efc295a0003bf0a56803cd17ec6e00f345fb1b7ff71605f35ffdc5817cd7ff266754f9ffc999d53e7ffe5272731fff949c9cc8004279a33e00109e68cf8009d81bd420027606f507fd1bbb5bfdff46eed6ff7f9bceae559fe6f3ab9567ff5f684a2dffd7da128b8010160ee920040583ba4801a3f3e73e0068fcf9cf7ff001cb7bdffc0072def7fe55e0c3a9ff957830ea7ff6b544c81ffdad513208006a78ed72001a9e3b5c8000000000200000000008000efc295a0003bf0a56804fa3654fa013e8d953e8018af2946e0062bca51b7fb8bb92b5dfee2ee4ad77fbe235db59fef88d76d67fee0af7475ffb82bdd1d802aab5f44a00aaad7d127ff513a45a9ffd44e916a7ffc04059ddfff01016777fb869b1231fee1a6c48c7fe0a586da5ff82961b69800aa15c6da002a8571b68013b4ba6d2004ed2e9b47faae0e61c9feab8398727fe40e8f601ff903a3d807ff0c5c0c71ffc317031c7ff008a0b0dffc02282c3800000000020000000000803cd17ec6e00f345fb1b8018af2946e0062bca51b80719ffbd3201c67fef4c7fdc8f34141ff723cd0507fcb9127805ff2e449e017ffeb658e59fffad963968006a3a0d26001a8e834980125641e1200495907847fb81cadb21fee072b6c87f4bcffdcf1fd2f3ff73c7fe79155a09ff9e455682801a1d1f04a0068747c128030648a6d600c19229b57fd3c447d55ff4f111f557fcde75c8d1ff379d72347febd0c4b81ffaf4312e08002c1b16c2000b06c5b08000000000200000000007ff71605f35ffdc5817cd7fb8bb92b5dfee2ee4ad77fdc8f34141ff723cd05080a191e36b60286478dad80c2245e07e030891781f801f7b0e7d2007dec39f47fd3a8f2cd1ff4ea3cb348031054146a00c415051a7fc1eee98bdff07bba62f809a07726d202681dc9b47fd554da631ff5553698c7fc4f154bfdff13c552ff7fc78dddcf5ff1e37773d8060be28f4e0182f8a3d38038b83726600e2e0dc997ff34cf1721ffcd33c5c8800b721ea52002dc87a948000000000200000000007ff266754f9ffc999d53e7fbe235db59fef88d76d67fcb9127805ff2e449e0180c2245e07e030891781f816c8bcc57e05b22f315f800e194bc460038652f11800ef551c52003bd547148031cc8492600c73212497f8b6c25295fe2db094a580a0046f37a028011bcde7f9c0efc649fe703bf1927fbf818b67dfefe062d9f7fa1dad16a1fe876b45a88084a71168202129c45a0805014c300e0140530c037fe8226bd21ffa089af487ff8c227d21ffe3089f488000000000200000000007ffe5272731fff949c9cc7fee0af7475ffb82bdd1d7ffeb658e59fffad96396801f7b0e7d2007dec39f4800e194bc460038652f11802d0806c7600b4201b1d7fb2a7e8aadfeca9fa2ab801abccf4d6006af33d357fff62570f1fffd895c3c803bf4247da00efd091f67ff96032e8dffe580cba37feca7aaf2dffb29eabcb7ff4986b0d1ffd261ac34800ab785a12002ade16848010786adfa0041e1ab7e7ffa08541c1ffe82150708007bea9542001efaa5508000000000200000000008004279a33e00109e68cf802aab5f44a00aaad7d128006a3a0d26001a8e83497fd3a8f2cd1ff4ea3cb34800ef551c52003bd547147fb2a7e8aadfeca9fa2ab80d14d560fe034535583f7fc88e2e641ff2238b9907fe1415750dff85055d437f6e110f2d9fdb8443cb67fe94f6ce35ffa53db38d801b9d54a92006e7552a48011136106e00444d841b7ffda83dbedfff6a0f6fb7fe3f1ec915ff8fc7b24580081c25be200207096f87fef23b2901ffbc8eca408000000000200000000008009d81bd420027606f507ff513a45a9ffd44e916a80125641e1200495907848031054146a00c415051a8031cc8492600c7321249801abccf4d6006af33d357fc88e2e641ff2238b990803ec4a77fe00fb129dff7fd96a025f5ff65a8097d802bb877dd200aee1df747fda9cc22f5ff6a7308bd7fe6ef50e71ff9bbd439c7ff1f64d419ffc7d93506800424ff032001093fc0c800e81f012a003a07c04a7fedb527f61ffb6d49fd87ffcbee3e09fff2fb8f828000000000200000000007fd1bbb5bfdff46eed6ff7ffc04059ddfff01016777fb81cadb21fee072b6c87fc1eee98bdff07bba62f7f8b6c25295fe2db094a57fff62570f1fffd895c3c7fe1415750dff85055d437fd96a025f5ff65a8097d8080198580e02006616038050c1333de014304ccf7804ae943b76012ba50edd800f609ba9a003d826ea67fff4324d95fffd0c93657ff4694dc5dffd1a5371780061754b9600185d52e58022e41aad2008b906ab47fffc928d0dffff24a3438000000000200000000007f9bceae559fe6f3ab9567fb869b1231fee1a6c48c7f4bcffdcf1fd2f3ff73c809a07726d202681dc9b480a0046f37a028011bcde803bf4247da00efd091f67f6e110f2d9fdb8443cb6802bb877dd200aee1df748050c1333de014304ccf781d1fba1bd20747ee86f47ffa8a00e11ffea2803847f97291c399fe5ca470e67f900128335fe4004a0cd80470d15e56011c3457958067f3468e2019fcd1a387ffa49b1021ffe926c4088004d729d4a00135ca7528000000000200000000007ff5f684a2dffd7da128b7fe0a586da5ff82961b697fe79155a09ff9e4556827fd554da631ff5553698c7f9c0efc649fe703bf1927ff96032e8dffe580cba37fe94f6ce35ffa53db38d7fda9cc22f5ff6a7308bd804ae943b76012ba50edd7ffa8a00e11ffea28038480612adecfe0184ab7b3f80184e554e200613955388012ecb6142004bb2d8508016d2b0e2a005b4ac38a7ffa7a3ec15ffe9e8fb05801d71ecbc20075c7b2f080091ff985a00247fe6168000000000200000000008010160ee920040583ba4800aa15c6da002a8571b6801a1d1f04a0068747c127fc4f154bfdff13c552ff7fbf818b67dfefe062d9f7feca7aaf2dffb29eabcb801b9d54a92006e7552a47fe6ef50e71ff9bbd439c800f609ba9a003d826ea67f97291c399fe5ca470e680184e554e200613955388040548cd2201015233488017d1b0222005f46c0887fda00d49c9ff680352727fd98ddb5ddff66376d77801126b8b5200449ae2d47ffaff87f9dffebfe1fe7800000000020000000000801a3f3e73e0068fcf9cf8013b4ba6d2004ed2e9b48030648a6d600c19229b57fc78dddcf5ff1e37773d7fa1dad16a1fe876b45a87ff4986b0d1ffd261ac348011136106e00444d841b7ff1f64d419ffc7d935067fff4324d95fffd0c93657f900128335fe4004a0cd8012ecb6142004bb2d8508017d1b0222005f46c088803e8cc892e00fa33224b7fd24e63d9dff49398f677fcb51c5801ff2d4716007fff0046131fffc01184c80068adaabe001a2b6aaf8000000000200000000007ff001cb7bdffc0072def7faae0e61c9feab8398727fd3c447d55ff4f111f558060be28f4e0182f8a3d38084a71168202129c45a0800ab785a12002ade16847ffda83dbedfff6a0f6fb800424ff032001093fc0c7ff4694dc5dffd1a5371780470d15e56011c3457958016d2b0e2a005b4ac38a7fda00d49c9ff680352727fd24e63d9dff49398f67815668821ee0559a2087b8045a2764aa011689d92a80098e33e32002638cf8c7ff5ffc32cdffd7ff0cb38000000000200000000007fe55e0c3a9ff957830ea7fe40e8f601ff903a3d807fcde75c8d1ff379d72348038b83726600e2e0dc99805014c300e0140530c038010786adfa0041e1ab7e7fe3f1ec915ff8fc7b245800e81f012a003a07c04a80061754b9600185d52e58067f3468e2019fcd1a387ffa7a3ec15ffe9e8fb057fd98ddb5ddff66376d777fcb51c5801ff2d4716008045a2764aa011689d92a808d4caf156023532bc558001f6ccf420007db33d07ff0d18ddf9ffc346377e8000000000200000000007ff6b544c81ffdad513207ff0c5c0c71ffc317031c7febd0c4b81ffaf4312e07ff34cf1721ffcd33c5c87fe8226bd21ffa089af487ffa08541c1ffe821507080081c25be200207096f87fedb527f61ffb6d49fd88022e41aad2008b906ab47ffa49b1021ffe926c408801d71ecbc20075c7b2f0801126b8b5200449ae2d47fff0046131fffc01184c80098e33e32002638cf8c8001f6ccf420007db33d0802779e8142009de7a0507ffe3012791fff8c049e48000000000200000000008006a78ed72001a9e3b5c7ff008a0b0dffc02282c38002c1b16c2000b06c5b0800b721ea52002dc87a947ff8c227d21ffe3089f488007bea9542001efaa5507fef23b2901ffbc8eca407ffcbee3e09fff2fb8f827fffc928d0dffff24a3438004d729d4a00135ca75280091ff985a00247fe6167ffaff87f9dffebfe1fe780068adaabe001a2b6aaf7ff5ffc32cdffd7ff0cb37ff0d18ddf9ffc346377e7ffe3012791fff8c049e48037c40c94600df1032518009cb5c001fffc97e0008001f774001fffc97e000800580ec001fffc97e000800524ee001fffc97e0008005add8001fffc97e00080085650001fffc97e00080047cc4001fffc97e000800580ec001fffc97e000800910d6001fffc97e00080036834001fffc97e00080036834001fffc97e00080057f2a001fffc97e00080046234001fffc97e0008005add8001fffc97e0008005add8001fffc97e00080015dbe001fffc97e00080053330001fffc97e0008001f774001fffc97e0008016cb134560035e7ad157ff7fedd9e5ffcf75c6798011174265a00267d6196800276ac495fff8c091257ffe832fe39ffe8f29f8e8002effea35fff0909a8d8004a23ec8a0002034b228004b1136ce00049445b37ff76f1fda9ffcf75cf6a8004125a632000202b98c800f68ca10200267d60408009166db32000f5926cc7ffe8328e91ffe8f283a47ff3feedf41ffbee197d08009bbcdef2000494afbc8002c419e21fff8afb788800580ec001fffc97e0007ff7fedd9e5ffcf75c6798058458fa6a013680ae9a800b760644a00109c81127fd5ddf2c0dff4e820b037ffaf3fc995ffd83852658003df7c36a000017c0da8033419e08600a270e82180059305fb1ffffca5fec800017ff249fff496cc927fe155e0dd5ff798e53757fe7f4bbf29ff9797e7ca80094bb8cf5ffff14333d7fcb43400ddff241740377ffa2426a75ffdf9ada9d7ff53a1fc65ffc6c9a71980051afac75fffc370b1d800524ee001fffc97e0008011174265a00267d6196800b760644a00109c811280451fb9b4e00f14e4ed38001fc70f8dfffa97cbe37ff5463e56dffbd1d215b80028200835fff1c2ba0d80084a8feb60003eea7ad8010a5c968a002a9b4da27fe7bf24e99ff97979ba680019361c25fffee88f097fecceb4a39ffa08fea8e800b4207c66000fcc87197ff7581cf4dffd0067bd37ff2ba341b1ffbd8ed86c7ffc5b66879ffd8dee21e8003dd3cd49fffa2a2b528005add8001fffc97e000800276ac495fff8c091257fd5ddf2c0dff4e820b038001fc70f8dfffa97cbe3805da2d95be014bf5d56f8043db2b16e00ef78fc5b8009727235e000a9a68d77ff463fa6e5ffc89a29b9800f891d51200211add447fd9163a739ff4e8249ce7ff79c6ef79ffc89b1bde8004ff3f1e1fffa9834787ff2afc7eb1ffc6443fac804683db0c200ef79dc308037855d75200b37fe5d4800d27219ae00211b8e6b80054f0a0020002db780080085650001fffc97e0007ffe832fe39ffe8f29f8e7ffaf3fc995ffd83852657ff5463e56dffbd1d215b8043db2b16e00ef78fc5b8094559422e0226c0c08b800d6686862001a6aba18800c72656fa001e31f5be800c4317bea000960e6fa7fcbd2fe20dff241738837fdaaeab9d5ff5f85ee757ffa5adcfb9ffd006abee7ff3760f879ffbebb7e1e802512b64fa007457293e803e849ff8200da1ecfe0800b835008e00252e2823800594fccc20003f3433080047cc4001fffc97e0008002effea35fff0909a8d8003df7c36a000017c0da80028200835fff1c2ba0d8009727235e000a9a68d7800d6686862001a6aba18800ead1c97a001f85125e7ffd4154599ffe59f2166800892e7082000a0654208003df7bafa000017bebe7ffd4184d51ffe59fe354800281df031fff1c2340c80019a6828dfff70370a3800d666eae6001a6a5ab9800d5deca4e001a485293800892d6b42000a0612d08004eff81fe00015f307f800580ec001fffc97e0008004a23ec8a0002034b228033419e08600a270e82180084a8feb60003eea7ad7ff463fa6e5ffc89a29b9800c72656fa001e31f5be7ffd4154599ffe59f2166805495f390a0127c23e427ffc06a9b29ffd998eeca7fe1561642dff798f290b7fc98085d05ff1a38e7418001c8f1b71fffee8bedc800d0d61e42000e1ad7907fda1ee17f1ff5f85c5fc7fee28da0d1ffafada8347fff855e1c9ffeff6a0728003c47af31fff6dd0bcc800910d6001fffc97e0008004b1136ce00049445b380059305fb1ffffca5fec8010a5c968a002a9b4da2800f891d51200211add44800c4317bea000960e6fa800892e7082000a0654207ffc06a9b29ffd998eeca802d67a836a008df328da7ff53a555a5ffc6ca7d697fff85853c5ffeff73cf17ffc90c4ba9ffd8de4aea80036e22249fffbb1b09280108df56ca00252e3db2800c1573e8600134c37a17ff769d49e1ffd4c83a7880050c1090dfffee57a4380036834001fffc97e0007ff76f1fda9ffcf75cf6a800017ff249fff496cc927fe7bf24e99ff97979ba67fd9163a739ff4e8249ce7fcbd2fe20dff241738838003df7bafa000017bebe7fe1561642dff798f290b7ff53a555a5ffc6ca7d698058458f71a013680adc6803341722f200a27038bc800b408d8a200109cae288003d609265ffff1414997ffb83c42a5ffd83870a97ffd5c68105ffdf9b0041800592f489dffffca1a2780051afac75fffc370b1d80036834001fffc97e0008004125a632000202b98c7fe155e0dd5ff798e537580019361c25fffee88f097ff79c6ef79ffc89b1bde7fdaaeab9d5ff5f85ee757ffd4184d51ffe59fe3547fc98085d05ff1a38e7417fff85853c5ffeff73cf1803341722f200a27038bc805495e6db60127c20b6d8008150463a0003ee898e800797ba5be000e1ad96f800d0253236001e32ac8d7ff16126079ffafadf81e7ffc06c48c1ffd9995a308003c47af31fff6dd0bcc80057f2a001fffc97e000800f68ca10200267d60407fe7f4bbf29ff9797e7ca7fecceb4a39ffa08fea8e8004ff3f1e1fffa9834787ffa5adcfb9ffd006abee800281df031fff1c2340c8001c8f1b71fffee8bedc7ffc90c4ba9ffd8de4aea800b408d8a200109cae288008150463a0003ee898e8044ea211f200f14dfc7c8007208cb62000fcc4ad87ff5a080321ffbd1d38c87ff5bd0be79ffbd8f679e80107045c02002a9b4f008003dd3cd49fffa2a2b5280046234001fffc97e0008009166db32000f5926cc80094bb8cf5ffff14333d800b4207c66000fcc87197ff2afc7eb1ffc6443fac7ff3760f879ffbebb7e1e80019a6828dfff70370a3800d0d61e42000e1ad79080036e22249fffbb1b0928003d609265ffff141499800797ba5be000e1ad96f8007208cb62000fcc4ad88015156c366002e3b00d97ff0cd77cf5ffbebaff3d7fe24969b01ff84aac6c0800392cbd39fffbb1774e8004ebcdb69fffb7a56da8005add8001fffc97e0007ffe8328e91ffe8f283a47fcb43400ddff241740377ff7581cf4dffd0067bd3804683db0c200ef79dc30802512b64fa007457293e800d666eae6001a6a5ab97fda1ee17f1ff5f85c5fc80108df56ca00252e3db27ffb83c42a5ffd83870a9800d0253236001e32ac8d7ff5a080321ffbd1d38c87ff0cd77cf5ffbebaff3d8094565a6f60226c3d9bd80412d43bea00da1f7efa8007388341a0009611506800594fccc20003f343308005add8001fffc97e0007ff3feedf41ffbee197d07ffa2426a75ffdf9ada9d7ff2ba341b1ffbd8ed86c8037855d75200b37fe5d4803e849ff8200da1ecfe0800d5deca4e001a4852937fee28da0d1ffafada834800c1573e8600134c37a17ffd5c68105ffdf9b00417ff16126079ffafadf81e7ff5bd0be79ffbd8f679e7fe24969b01ff84aac6c080412d43bea00da1f7efa806ba0555f60183ebc57d8009b34b20600134c34818004104a76dfffde079db80015dbe001fffc97e0008009bbcdef2000494afbc7ff53a1fc65ffc6c9a7197ffc5b66879ffd8dee21e800d27219ae00211b8e6b800b835008e00252e2823800892d6b42000a0612d07fff855e1c9ffeff6a0727ff769d49e1ffd4c83a78800592f489dffffca1a277ffc06c48c1ffd9995a3080107045c02002a9b4f00800392cbd39fffbb1774e8007388341a00096115068009b34b20600134c3481802d678cc4a008df2bb1280050c1090dfffee57a4380053330001fffc97e0008002c419e21fff8afb78880051afac75fffc370b1d8003dd3cd49fffa2a2b5280054f0a0020002db7800800594fccc20003f343308004eff81fe00015f307f8003c47af31fff6dd0bcc80050c1090dfffee57a4380051afac75fffc370b1d8003c47af31fff6dd0bcc8003dd3cd49fffa2a2b528004ebcdb69fffb7a56da800594fccc20003f343308004104a76dfffde079db80050c1090dfffee57a4380098f4ba86000e084ea1801dafb4001fff5aca000800473be001fff5aca000801dafb4001fff5aca0008008a1aa001fff5aca000800f9e88001fff5aca0008017fa60001fff5aca000800045d2001fff5aca000801dafb4001fff5aca0008006ef7c001fff5aca000801553dc001fff5aca000801553dc001fff5aca000800f9e88001fff5aca000801553dc001fff5aca000800045d2001fff5aca000801dafb4001fff5aca000800ca4d0001fff5aca000800f9e88001fff5aca000800f9e88001fff5aca0007ffe93a4001fff5aca000801dafb4001fff5aca000800d8d6e001fff5aca000800473be001fff5aca00080224b0b54200243c55507ffe306f431ffdc9f650c801e6a553c20014b97cf07ffe3074b95ffdc9f7ae57ffebc5cbb5ffdecf1aed801e6a5dc3a0014b99f0e7ffebc6f761ffdecf65d8801c8a1cf220011da8bc87ffe3051b35ffdc9eeecd7ffebc5f035ffdecf240d7ffebc6c175ffdecf585d7ff7f52f475ffc3b2651d801e6a54f520014b97bd47ffebc5bb79ffdecf16de801c8a331560011dae4557ffebc75671ffdecf7d9c7ff7f4ed909ffc3b15e42801c8a276820011dab5a07ff7f50f4f1ffc3b1e53c800d8824929fff5977a4a801dafb4001fff5aca0007ffe306f431ffdc9f650c8049646372e00a47f5dcb800a5ce0dfdfffc997b7f800781131e1ffd536cc788014d29c995ffe90d92657ff8caeb099ffd7c10426803047393a200400ab4e88006bec52e5fff4e9c4b9800d366b80dffd536de0380122bd0db1ffe90c736c80068e61ba1ffd16c06e880178572f7dfffe72fbdf7ff8caca1b1ffd7c0806c8030475a56e00400b395b800c740a32dfff4e988cb80068e6a075ffd16c281d8011d03880dfffe7362037ff4cb93621ffce8c5d8880289accfca00215903f2800db3be765fff645e1d98008a1aa001fff5aca000801e6a553c20014b97cf0800a5ce0dfdfffc997b7f8030adce18e004d0fb0637ff8caedf85ffd7c10fe17ffb78399f1ffc106de7c801852531ba000d11246e800a461bebdfffc3e67af802279f54020018e23d007ff8cac5245ffd7c06c917ff31c64685ffc106e9a17ff67b45049ffce826c127ff2e96b6f9ffc03b05be8018525610e000d113043800a4606ef9fffc3e13be802279f42760018e2389d7ff67b3b70dffce8245c37ff2e9509cdffc03a9a738016f8ed9ca000c4d7e727ff9db9b2a9ffba9464aa800ded69b6dfff72c8edb800f9e88001fff5aca0007ffe3074b95ffdc9f7ae5800781131e1ffd536cc787ff8caedf85ffd7c10fe18049647cd9a00a47fc3668027eb7cbce00400b22f3800a5cf03ddfffc99b8f7800c769aac9ffe90ceab280041843ca9fff4e9cf2a800fdce2069ffd536a81a800eea2dc89ffd16bd722801a87a77c9ffe90c6df2801a2bfe52dfffe73194b800126b4b85ffd7c0cae180068e66eb9ffd16c1bae7ff4cb87059ffce8c2c168030475ef6200400b4bd880289ac6f2a002158ebca800c74178bdfff4e9be2f8011d02c38dfffe7330e3800db3be765fff645e1d98017fa60001fff5aca0007ffebc5cbb5ffdecf1aed8014d29c995ffe90d92657ffb78399f1ffc106de7c8027eb7cbce00400b22f3805692be2a200d938c8a88001ea3796dfffc3e365b801186fa509ffdbdf09428009ada89bdffe9d0026f80068e7a821ffd16c6a087ffb37361fdffa40f587f80142504795fff0f141e5800f447ab09fff4446ac27ff67b56dc9ffce82b3728016cb95245fff0f174917ff966ed715ffbf8a65c580250531252003471f494802dbfce22a00575c688a8001bd83e8dffeb7ecfa3801d5069092000b04c424800d60fa515fff4fad145800045d2001fff5aca000801e6a5dc3a0014b99f0e7ff8caeb099ffd7c10426801852531ba000d11246e800a5cf03ddfffc99b8f78001ea3796dfffc3e365b8030ada8362004d0f18d87ff31c722f1ffc10720bc801a1e191460018e22c51800126a369dffd7c085a77ffed730e95ffce82bba57ffb78425a5ffc10701697ffb4535141ffc03acc508020ae2e226000d1130897ff67b3d5d9ffce824d768016f8ec6d6000c4d79b5800a4624649fffc3e89927ff9db93471ffba94451c802279fcc3e0018e25b0f7ff2e9554ddffc03aad37800ded69b6dfff72c8edb801dafb4001fff5aca0007ffebc6f761ffdecf65d8803047393a200400ab4e8800a461bebdfffc3e67af800c769aac9ffe90ceab2801186fa509ffdbdf09427ff31c722f1ffc10720bc805692dc27e00d939409f8003f8384f5ffe9cf913d800c43cfff1ffd16c6ffc80142515895fff0f186257ffb371e3fdffa40ef8ff8014f9f73c1fff4450cf07ff67b3f921ffce825648802d6106eba003471ebae800a194bad9ffeb7e8eb6800e6fbf761fff0f17dd88014f474ef6000b0453bd7ff10b04769ffbf8a21da80361bb692200575caa48800d60fa515fff4fad1458006ef7c001fff5aca000801c8a1cf220011da8bc88006bec52e5fff4e9c4b9802279f54020018e23d0080041843ca9fff4e9cf2a8009ada89bdffe9d0026f801a1e191460018e22c518003f8384f5ffe9cf913d802dc5d8186003aa720617ff4cb7d105ffce8c04417ff10b1226dffbf8a589b7ff6c08499dffbf8ad2677fe243ddffdff846d87ff8016f8f7086000c4da421800463f0d39ffeb7e734e801bbc1d0b6000955842d8001bd70355ffeb7e80d57ffd5a6c8ddffd9f272378019159e1e20009559878800000d2059ffd9f1f816800e2de34f5fff82e753d801553dc001fff5aca0007ffe3051b35ffdc9eeecd800d366b80dffd536de037ff8cac5245ffd7c06c91800fdce2069ffd536a81a80068e7a821ffd16c6a08800126a369dffd7c085a7800c43cfff1ffd16c6ffc7ff4cb7d105ffce8c04418049648037200a47fd0dc8030474183a00400ad60e802a91eb72e00400acdcb80289acfc9a0021590f26800a5cd02adfffc9938ab80122bf4a5dffe90d029780041839fd1fff4e9a7f48014d27dbc5ffe90d16f1801a2c15369fffe7374da8006bec38bdfff4e9be2f8017858038dfffe7330e3800db3be765fff645e1d9801553dc001fff5aca0007ffebc5f035ffdecf240d80122bd0db1ffe90c736c7ff31c64685ffc106e9a1800eea2dc89ffd16bd7227ffb37361fdffa40f587f7ffed730e95ffce82bba580142515895fff0f186257ff10b1226dffbf8a589b8030474183a00400ad60e805692b7c7200d938af1c8027aba4442003471b11080361b92d2a00575c1b4a800a461048dfffc3e3923800ee094cbdffdbdf832f800151bfa11ffe9cfbe848016cb694ddfff0f0c5378017a040b59fff44422d680046407e8dffeb7ecfa3801aa9e5092000b04c424800d60fa515fff4fad145800f9e88001fff5aca0007ffebc6c175ffdecf585d80068e61ba1ffd16c06e87ff67b45049ffce826c12801a87a77c9ffe90c6df280142504795fff0f141e57ffb78425a5ffc10701697ffb371e3fdffa40ef8ff7ff6c08499dffbf8ad267802a91eb72e00400acdcb8027aba4442003471b110805692e945600d93975158030663381a00575bee06800a460b479fffc3e251e800e6fb211dfff0f148477ffc0820d19ffeb7e934680173c53aedffdbdf1ebb802305cf576000b050d5d8009ada3bc9ffe9cfeef2800f4479611fff4446584800d60fa515fff4fad145801553dc001fff5aca0007ff7f52f475ffc3b2651d80178572f7dfffe72fbdf7ff2e96b6f9ffc03b05be801a2bfe52dfffe73194b800f447ab09fff4446ac27ffb4535141ffc03acc508014f9f73c1fff4450cf07fe243ddffdff846d87ff80289acfc9a0021590f2680361b92d2a00575c1b4a8030663381a00575bee06806c5ddc77201306541dc7ff9db7e845ffba93f211801aa9f76be000b050daf7ffd5a6252dffd9f2494b801d504b192000b044c648016a3ee729fff052d9ca800000e0b29ffd9f232ca8013fd56d15fff0528b45800bf7bdde1ffef55df78800045d2001fff5aca000801e6a54f520014b97bd47ff8caca1b1ffd7c0806c8018525610e000d113043800126b4b85ffd7c0cae17ff67b56dc9ffce82b3728020ae2e226000d1130897ff67b3f921ffce8256488016f8f7086000c4da421800a5cd02adfffc9938ab800a461048dfffc3e3923800a460b479fffc3e251e7ff9db7e845ffba93f2118030adbe396004d0f70e57ff31c5b02dffc106c40b801a1e1d66a0018e23d9a7ffb7854195ffc10748657ffb4538341ffc03ad8d0802279fcc3e0018e25b0f7ff2e9554ddffc03aad37800ded69b6dfff72c8edb801dafb4001fff5aca0007ffebc5bb79ffdecf16de8030475a56e00400b395b800a4606ef9fffc3e13be80068e66eb9ffd16c1bae8016cb95245fff0f174917ff67b3d5d9ffce824d76802d6106eba003471ebae800463f0d39ffeb7e734e80122bf4a5dffe90d0297800ee094cbdffdbdf832f800e6fb211dfff0f14847801aa9f76be000b050daf7ff31c5b02dffc106c40b805692bea2e00d938ca8b8009ad81fa9ffe9cf67ea7ffb3735289ffa40f54a2800f4496475fff444d91d7ff10b04769ffbf8a21da80361bb692200575caa48800d60fa515fff4fad145800ca4d0001fff5aca000801c8a331560011dae455800c740a32dfff4e988cb802279f42760018e2389d7ff4cb87059ffce8c2c167ff966ed715ffbf8a65c58016f8ec6d6000c4d79b5800a194bad9ffeb7e8eb6801bbc1d0b6000955842d80041839fd1fff4e9a7f4800151bfa11ffe9cfbe847ffc0820d19ffeb7e93467ffd5a6252dffd9f2494b801a1e1d66a0018e23d9a8009ad81fa9ffe9cf67ea802dc5f5c2e003aa7970b7ff10b10799ffbf8a51e67fe243a529dff846ca4a78013604a1e200095598788005b626059ffd9f1f816800e2de34f5fff82e753d800f9e88001fff5aca0007ffebc75671ffdecf7d9c80068e6a075ffd16c281d7ff67b3b70dffce8245c38030475ef6200400b4bd880250531252003471f494800a4624649fffc3e8992800e6fbf761fff0f17dd88001bd70355ffeb7e80d58014d27dbc5ffe90d16f18016cb694ddfff0f0c53780173c53aedffdbdf1ebb801d504b192000b044c647ffb7854195ffc10748657ffb3735289ffa40f54a27ff10b10799ffbf8a51e6805692e157e00d939555f80361bc007600575cd01d8009ada3bc9ffe9cfeef2800f4479611fff4446584800d60fa515fff4fad145800f9e88001fff5aca0007ff7f4ed909ffc3b15e428011d03880dfffe7362037ff2e9509cdffc03a9a7380289ac6f2a002158ebca802dbfce22a00575c688a7ff9db93471ffba94451c8014f474ef6000b0453bd7ffd5a6c8ddffd9f27237801a2c15369fffe7374da8017a040b59fff44422d6802305cf576000b050d5d8016a3ee729fff052d9ca7ffb4538341ffc03ad8d0800f4496475fff444d91d7fe243a529dff846ca4a780361bc007600575cd01d806c5e2c48a01306681228005b634b29ffd9f232ca800e4802d15fff0528b45800bf7bdde1ffef55df787ffe93a4001fff5aca000801c8a276820011dab5a07ff4cb93621ffce8c5d888016f8ed9ca000c4d7e72800c74178bdfff4e9be2f8001bd83e8dffeb7ecfa3802279fcc3e0018e25b0f7ff10b04769ffbf8a21da8019159e1e200095598788006bec38bdfff4e9be2f80046407e8dffeb7ecfa38009ada3bc9ffe9cfeef2800000e0b29ffd9f232ca802279fcc3e0018e25b0f7ff10b04769ffbf8a21da8013604a1e200095598788009ada3bc9ffe9cfeef28005b634b29ffd9f232ca802dc5e5fce003aa757f37fe243d2ec5ff846d5bb1800e2de34f5fff82e753d801dafb4001fff5aca0007ff7f50f4f1ffc3b1e53c80289accfca00215903f27ff9db9b2a9ffba9464aa8011d02c38dfffe7330e3801d5069092000b04c4247ff2e9554ddffc03aad3780361bb692200575caa48800000d2059ffd9f1f8168017858038dfffe7330e3801aa9e5092000b04c424800f4479611fff44465848013fd56d15fff0528b457ff2e9554ddffc03aad3780361bb692200575caa488005b626059ffd9f1f816800f4479611fff4446584800e4802d15fff0528b457fe243d2ec5ff846d5bb1806c5da81260130647049800bf7bdde1ffef55df78800d8d6e001fff5aca000800d8824929fff5977a4a800db3be765fff645e1d9800ded69b6dfff72c8edb800db3be765fff645e1d9800d60fa515fff4fad145800ded69b6dfff72c8edb800d60fa515fff4fad145800e2de34f5fff82e753d800db3be765fff645e1d9800d60fa515fff4fad145800d60fa515fff4fad145800bf7bdde1ffef55df78800ded69b6dfff72c8edb800d60fa515fff4fad145800e2de34f5fff82e753d800d60fa515fff4fad145800bf7bdde1ffef55df78800e2de34f5fff82e753d800bf7bdde1ffef55df78800e7f70525fff974a949800000000020000000000
def oneIdxB : Nat := 0x39ab6a4eb39188321ef33c4a28caf08c20
def oneValB : Nat := 0x80000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000a9e31ca7ffc238f9cdffed854db77fffed3b8e2000a72cd5c7ffd540a3f2000b7e805c8000e08d4a9fffc053ec27ffa44b592e0001108f367ffff115e9dfff3ac130e8000d5767360001925ca380000000001fff08e3e73800927ac99e000153655c800151bfa49ffee6070527ffbaf1e771fffd16d5077ffea99d289fffd98880a8008f87ec45fffa6c9d037fffde1d71a000d445e3a8000fbe7fd5fffe129e0d80000000001ffed854db7800054d95720050f5312f7ffdc2ba3a9fff1857286801509befe5ffcd7f0cfc7ffec418fee0017252b04800971e6af200058f16058000587269e001f8c23457ffab1aa7e9fffc74af6280000000001ffffb4ee38800151bfa49fff70ae8ea8001c629b49fffc8881a87ffd46b7b2a0004cc1d2c8000203721dfff18122cf8000fbab181ffffa8a0628000a0e04a9fff8c786f17fff84ac93a0000753f4080000000002000a72cd5c7ffb981c149fff18572867fff22206a20013334df47ffe4e26aca000a81a1e180005e46df600029eef037ff88beb8c60000a5b9017fff929c1cdfff8f20e4980011d9aa4a0000e35bea80000000001fff55028fc7ffbaf1e772005426fbf97ffd46b7b29fff9389ab2801b6788295ffc2ab66937fff60b30620019ce1bb68005b3a3822000717af0a80006da7992001cf36cce7ffa1873a49fffcbc093e80000000002000b7e805c7fff45b541dffcd7f0cfc800133074b2000a81a1e17ff0aad9a4e00285a70708000afd0dc5fff14207987ff914b0515fffdd4bb657fffe9d7d09ffe95794558002f358e860002b14f0380000000002000382352a7ffea99d289fffb1063fb8000203721e0001791b7d7fff60b30620002bf43718005cb69b29ffead275a77ffe36868b200056165e07fff92255e1ffe8298d03800192b28ea00027cc27480000000001fffc053ec27fff662202a0017252b047ffc6048b3e00029eef0380067386ed9fff14207987ffab49d69e003589ffd380006fc7cd1fffa4b9e2f7ffed3ab416002796d56e7fff6201e11fffca8c08680000000001ffe912d64b8008f87ec460025c79abc8000fbab181ffe22fae318005b3a3821ffe452c1457ffe36868b20001bf1f34800f3bec261fffd5f154c80001da14e20018925c417ffe7a02389fffcba4cf0800000000020001108f367ffe9b2740e00058f16057fffea2818a0000a5b9018001c5ebc29fffdd4bb6580015859781fffa4b9e2f7fff57c5532000b93defb8000313c4b1ffe3365072800001168ee00015bfb1780000000001ffffc457a77fffde1d71a000161c9a78000a0e04a9fffe4a707380006da7991ffffa75f427fff92255e1fffb4ead0580001da14e20000c4f12c8001f8800fa0004e16fc77ffb7590dc2000097613e80000000001fff3ac130e800351178ea001f8c23457ffe31e1bc5fff8f20e4980073cdb339ffe95794557ffa0a6340e002796d56e80062497105ffe33650728001385bf1e007d225b667ff6cc1d575fff8ea3ceb80000000002000355d9cd8000fbe7fd5ffeac6a9fa7fff84ac93a0004766a927ffa1873a4a000bcd63a1800192b28e9fffd8807847ffe7a0238a0000045a3b7ffb7590dc1ffdb30755d800e5a5b735ffff437f93800000000020001925ca37fff84a7835fffc74af6280001d4fd020000e35bea7fff2f024fa0002b14f0380009f309d1fffca8c0867fff2e933c200015bfb17800025d84f9fff8ea3ceb7fffd0dfe4e00026147a1
def maskB : Nat := 0x7ffcbef
def blocksB : List Blk := [blkB000, blkB010, blkB012, blkB020, blkB022, blkB121, blkB122, blkB222]
def tabB : Tables := ⟨rowTabB, colTabB, valTabB, oneIdxB, oneValB, 16⟩
def tauB : Nat := 509138944
theorem blkB000_ok : blkOk tabB 25 blkB000 = true := by decide +kernel
theorem blkB010_ok : blkOk tabB 25 blkB010 = true := by decide +kernel
theorem blkB012_ok : blkOk tabB 25 blkB012 = true := by decide +kernel
theorem blkB020_ok : blkOk tabB 25 blkB020 = true := by decide +kernel
theorem blkB022_ok : blkOk tabB 25 blkB022 = true := by decide +kernel
theorem blkB121_ok : blkOk tabB 25 blkB121 = true := by decide +kernel
theorem blkB122_ok : blkOk tabB 25 blkB122 = true := by decide +kernel
theorem blkB222_ok : blkOk tabB 25 blkB222 = true := by decide +kernel
theorem oneB_ok : oneOk tabB oneB = true := by decide +kernel
theorem restB_ok : restOk tabB blocksB = true := by decide +kernel
theorem blocksB_ok : ∀ B, B ∈ blocksB → blkOk tabB 25 B = true := by
  intro B hB
  simp only [blocksB, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h | h | h <;> rw [h]
  · exact blkB000_ok
  · exact blkB010_ok
  · exact blkB012_ok
  · exact blkB020_ok
  · exact blkB022_ok
  · exact blkB121_ok
  · exact blkB122_ok
  · exact blkB222_ok
/-- The combined row of Theorem B, with the five-cycle row, is negative after symmetrization. -/
def bodyB (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.blt (Nat.add (ev (fun C => Sym (hrow tabB C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 4 tauB))
    (Nat.add (Nat.mul 240 OFF)
      (Nat.mul (Nat.mul 200 tauB) (ev (fun C => Sym (walk C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34)))
theorem enumB_ok : enum maskB (sortedLeaf bodyB) = true := by decide +kernel
