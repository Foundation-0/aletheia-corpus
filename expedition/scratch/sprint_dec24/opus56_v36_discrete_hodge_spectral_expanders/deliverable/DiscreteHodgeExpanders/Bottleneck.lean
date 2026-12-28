import DiscreteHodgeExpanders.GraphTools

/-!
# Bottleneck graphs

Two 4-cliques joined by two bridges (3-regular) or by one bridge (not regular).
-/

namespace DiscreteHodgeExpanders

open Graph

/-- Membership of an unordered pair in an edge list. -/
def inEdges (l : List (Nat × Nat)) (u v : Nat) : Bool :=
  l.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Two 4-cliques, each missing one edge, joined by two bridges. This graph is 3-regular. -/
def twoBridge : Graph 8 where
  adj u v := inEdges [(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(4,7),(5,6),(5,7),(2,6),(3,7)]
    u.val v.val
  symm := by decide +kernel
  irrefl := by decide +kernel

/-- Two full 4-cliques joined by one bridge. This graph is not regular. -/
def oneBridge : Graph 8 where
  adj u v := inEdges [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(3,7)]
    u.val v.val
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem twoBridge_regular : twoBridge.Regular 3 := by decide +kernel

theorem oneBridge_degrees : card (oneBridge.adj 0) = 3 ∧ card (oneBridge.adj 3) = 4 := by
  decide +kernel

/-- Joining two full 4-cliques by one bridge breaks regularity for every degree. -/
theorem oneBridge_not_regular (d : Nat) : ¬ oneBridge.Regular d := fun h => by
  have h0 := h 0
  have h3 := h 3
  rw [oneBridge_degrees.1] at h0
  rw [oneBridge_degrees.2] at h3
  omega

/-! ## Generated certificates: joined cliques -/

theorem twoBridge_square : FormUpper (mm twoBridge.A twoBridge.A) 5 :=
  SosCert.upper (k := 5) (c := 1 / 2) (D := vec [1 / 10, 2 / 5, 2, 2, 2])
    (N := (mat 1 [[5, -3, -1, -1, 1, 1, -1, -1], [0, 2, -1, -1, 1, 1, -1, -1], [0, 0, 1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, -1]])) (by decide +kernel)

theorem oneBridge_gap : FormLower oneBridge.L (7 / 20) :=
  SosCert.lower (k := 7) (c := 7 / 160) (D := vec [1 / 68960, 73 / 2396360, 73 / 695000, 1 / 1140000, 73 / 2799840, 73 / 970120, 657 / 3160])
    (N := (mat 1 [[431, -153, -153, -153, 7, 7, 7, 7], [0, 278, -153, -153, 7, 7, 7, 7], [0, 0, 125, -153, 7, 7, 7, 7], [0, 0, 0, 456, 511, 511, 511, -1989], [0, 0, 0, 0, 307, -149, -149, -9], [0, 0, 0, 0, 0, 158, -149, -9], [0, 0, 0, 0, 0, 0, 1, -1]])) (by decide +kernel)

/-! ## Joined cliques -/

/-- The first clique. -/
def half : VSet 8 := fun v => decide (v.val < 4)

/-- The two-bridge cut has conductance `2 / 12 = 1/6`, half the Petersen minimum. -/
theorem twoBridge_cut : card half = 4 ∧ twoBridge.boundary half = 2 ∧
    (twoBridge.boundary half : Rat) / (((3 : Nat) : Rat) * (card half : Rat)) = 1 / 6 := by
  decide +kernel

theorem twoBridge_normBound : NormBound twoBridge.A 5 :=
  (normBound_iff_square twoBridge.symm_A).mpr twoBridge_square

/-- Antisymmetric test vector with entries `a, a, b, b, -a, -a, -b, -b`. -/
def anti (a b : Rat) : Vec 8
  | 0 | 1 => a
  | 2 | 3 => b
  | 4 | 5 => -a
  | 6 | 7 => -b

theorem fsum8 (f : Fin 8 → Rat) :
    fsum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  show f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) = _
  grind

theorem anti_mean0 (a b : Rat) : Mean0 (anti a b) := by
  unfold Mean0; rw [ip_one, fsum8]
  show a + a + b + b + -a + -a + -b + -b = 0
  grind

theorem anti_norm (a b : Rat) : ip (anti a b) (anti a b) = 4 * (a * a + b * b) := by
  unfold ip; rw [fsum8]
  show a * a + a * a + b * b + b * b + -a * -a + -a * -a + -b * -b + -b * -b = _
  grind

theorem anti_form (a b : Rat) :
    ip (anti a b) (mv twoBridge.A (anti a b)) = 4 * (a * a + 4 * (a * b) - b * b) := by
  have e : mv twoBridge.A (anti a b) = anti (a + 2 * b) (2 * a - b) := by
    have hr : ∀ i, mv twoBridge.A (anti a b) i
        = twoBridge.A i 0 * a + twoBridge.A i 1 * a + twoBridge.A i 2 * b + twoBridge.A i 3 * b
          + twoBridge.A i 4 * -a + twoBridge.A i 5 * -a + twoBridge.A i 6 * -b
          + twoBridge.A i 7 * -b := fun i => fsum8 _
    have g : ∀ i j, twoBridge.A i j =
        nth (row [[0,1,1,1,0,0,0,0],[1,0,1,1,0,0,0,0],[1,1,0,0,0,0,1,0],[1,1,0,0,0,0,0,1],
          [0,0,0,0,0,1,1,1],[0,0,0,0,1,0,1,1],[0,0,1,0,1,1,0,0],[0,0,0,1,1,1,0,0]] i.val) j.val := by
      decide +kernel
    funext i; rw [hr i]; simp only [g]
    match i with
    | 0 => show 0*a+1*a+1*b+1*b+0*(-a)+0*(-a)+0*(-b)+0*(-b) = a + 2*b; grind
    | 1 => show 1*a+0*a+1*b+1*b+0*(-a)+0*(-a)+0*(-b)+0*(-b) = a + 2*b; grind
    | 2 => show 1*a+1*a+0*b+0*b+0*(-a)+0*(-a)+1*(-b)+0*(-b) = 2*a - b; grind
    | 3 => show 1*a+1*a+0*b+0*b+0*(-a)+0*(-a)+0*(-b)+1*(-b) = 2*a - b; grind
    | 4 => show 0*a+0*a+0*b+0*b+0*(-a)+1*(-a)+1*(-b)+1*(-b) = -(a + 2*b); grind
    | 5 => show 0*a+0*a+0*b+0*b+1*(-a)+0*(-a)+1*(-b)+1*(-b) = -(a + 2*b); grind
    | 6 => show 0*a+0*a+1*b+0*b+1*(-a)+1*(-a)+0*(-b)+0*(-b) = -(2*a - b); grind
    | 7 => show 0*a+0*a+0*b+1*b+1*(-a)+1*(-a)+0*(-b)+0*(-b) = -(2*a - b); grind
  rw [e]; unfold ip; rw [fsum8]
  show a*(a+2*b) + a*(a+2*b) + b*(2*a-b) + b*(2*a-b) + -a*-(a+2*b) + -a*-(a+2*b)
    + -b*-(2*a-b) + -b*-(2*a-b) = _
  grind

/-- The two-bridge graph has squared second eigenvalue exactly `5`. -/
theorem twoBridge_normBound_iff (q : Rat) : NormBound twoBridge.A q ↔ 5 ≤ q := by
  constructor
  · intro h
    have h1 := h (vec [1, 1, 0, 0, -1, -1, 0, 0]) (by unfold Mean0; decide +kernel)
    have e1 : ip (mv twoBridge.A (vec [1, 1, 0, 0, -1, -1, 0, 0]))
        (mv twoBridge.A (vec [1, 1, 0, 0, -1, -1, 0, 0])) = 20 := by decide +kernel
    have e2 : ip (vec [1, 1, 0, 0, -1, -1, 0, 0] : Vec 8) (vec [1, 1, 0, 0, -1, -1, 0, 0]) = 4 := by
      decide +kernel
    rw [e1, e2] at h1; grind
  · intro h x hx
    have h1 := twoBridge_normBound x hx
    have h2 := Rat.mul_nonneg (a := q - 5) (by grind) (ip_self_nonneg x)
    grind

/-- The two-bridge graph still passes the Ramanujan test, since `5 ≤ 8`. At this size the
test does not separate it from the Petersen graph. -/
theorem twoBridge_ramanujan : twoBridge.Ramanujan 3 :=
  ⟨twoBridge_regular, (twoBridge_normBound_iff _).mpr (by decide +kernel)⟩

/-- The gap of the two-bridge graph is the irrational number `3 - √5`: a rational `a` is a
valid gap exactly when `a ≤ 3` and `(3 - a)² ≥ 5`. -/
theorem twoBridge_gap_iff (a : Rat) :
    FormLower twoBridge.L a ↔ a ≤ 3 ∧ 5 ≤ (3 - a) * (3 - a) := by
  have e3 : ((3 : Nat) : Rat) = 3 := rfl
  constructor
  · intro h
    have key : ∀ x y : Rat, 4 * (x * x + 4 * (x * y) - y * y) ≤ (3 - a) * (4 * (x * x + y * y)) := by
      intro x y
      have h1 := twoBridge.upper_of_gap twoBridge_regular h _ (anti_mean0 x y)
      rwa [anti_form, anti_norm, e3] at h1
    have h1 := key 1 0
    have ht : 1 ≤ 3 - a := by grind
    have h2 := key ((3 - a) + 1) 2
    refine ⟨by grind, ?_⟩
    have h3 : 0 ≤ ((3 - a) + 1) * ((3 - a) * (3 - a) - 5) := by grind
    have := nonneg_of_mul (by grind) h3
    grind
  · rintro ⟨h1, h2⟩ x hx
    have h3 := (forms_of_normBound twoBridge_normBound (t := 3 - a) (by grind) h2).1 x hx
    rw [twoBridge.L_form twoBridge_regular, e3]; grind

/-- Rational bracket for the two-bridge gap. -/
theorem twoBridge_gap_bracket :
    FormLower twoBridge.L (7639 / 10000) ∧ ¬ FormLower twoBridge.L (764 / 1000) := by
  rw [twoBridge_gap_iff, twoBridge_gap_iff]; decide +kernel

theorem oneBridge_cut : card half = 4 ∧ oneBridge.boundary half = 1 := by decide +kernel

/-- The cut alone shows that no gap above `1/2` is valid for the one-bridge graph. -/
theorem oneBridge_gap_le_cut {a : Rat} (h : FormLower oneBridge.L a) : a ≤ 1 / 2 := by
  have h1 := oneBridge.cut_bound (by decide) h half
  have e : (card half : Rat) * (1 - (card half : Rat) / ((8 : Nat) : Rat)) = 2 := by decide +kernel
  have e2 : (oneBridge.boundary half : Rat) = 1 := by decide +kernel
  rw [e, e2] at h1; grind

/-- A better test vector lowers the bound to `11/31`. -/
theorem oneBridge_gap_le {a : Rat} (h : FormLower oneBridge.L a) : a ≤ 11 / 31 := by
  have h1 := h (vec [3, 3, 3, 2, -3, -3, -3, -2]) (by unfold Mean0; decide +kernel)
  have e1 : ip (vec [3, 3, 3, 2, -3, -3, -3, -2])
      (mv oneBridge.L (vec [3, 3, 3, 2, -3, -3, -3, -2])) = 22 := by decide +kernel
  have e2 : ip (vec [3, 3, 3, 2, -3, -3, -3, -2] : Vec 8) (vec [3, 3, 3, 2, -3, -3, -3, -2]) = 62 := by
    decide +kernel
  rw [e1, e2] at h1; grind

end DiscreteHodgeExpanders
