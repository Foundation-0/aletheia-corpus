import DA6
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

/-! ### Abstract values: an interval together with an affine form

`form = (c, [a0, a1, ...])` stands for `c + a0 e0 + a1 e1 + ...` with every noise symbol in `[-1, 1]`.
A missing endpoint is infinite. -/

namespace IR

structure AVal where
  lo : Option Rat
  hi : Option Rat
  form : Option (Rat × List Rat)

def rabs (a : Rat) : Rat := if 0 ≤ a then a else -a
def radius : List Rat → Rat
  | [] => 0
  | a :: l => rabs a + radius l
def addL : List Rat → List Rat → List Rat
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m
def scaleL (c : Rat) : List Rat → List Rat
  | [] => []
  | a :: l => c * a :: scaleL c l
/-- One new symbol, number `N`, with coefficient `r`. -/
def fresh : Nat → Rat → List Rat
  | 0, r => [r]
  | N + 1, r => 0 :: fresh N r

def maxO : Option Rat → Rat → Rat
  | none, b => b
  | some a, b => if a ≤ b then b else a
def minO : Option Rat → Rat → Rat
  | none, b => b
  | some a, b => if a ≤ b then a else b
/-- Intersect the interval with the range of the form. -/
def tight (lo hi : Option Rat) : Option (Rat × List Rat) → AVal
  | none => ⟨lo, hi, none⟩
  | some (c, l) => ⟨some (maxO lo (c - radius l)), some (minO hi (c + radius l)), some (c, l)⟩

def con (c : Rat) : AVal := ⟨some c, some c, some (c, [])⟩

/-- An unknown of the given range. `N` counts the symbols in use. An empty range is refused. -/
def var (N : Nat) : Option Rat → Option Rat → Option AVal
  | some a, some b =>
    if a < b then some ⟨some a, some b, some ((a + b) / 2, fresh N ((b - a) / 2))⟩
    else if a = b then some (con a) else none
  | lo, hi => some ⟨lo, hi, none⟩

def add2 : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a + b)
  | _, _ => none
def addF : Option (Rat × List Rat) → Option (Rat × List Rat) → Option (Rat × List Rat)
  | some (c, l), some (d, m) => some (c + d, addL l m)
  | _, _ => none
def add (u v : AVal) : AVal := tight (add2 u.lo v.lo) (add2 u.hi v.hi) (addF u.form v.form)

def scaleO (c : Rat) : Option Rat → Option Rat
  | some a => some (c * a)
  | none => none
def scale (c : Rat) (v : AVal) : AVal :=
  if c = 0 then con 0 else
  let f := match v.form with
    | some (d, l) => some (c * d, scaleL c l)
    | none => none
  if 0 < c then tight (scaleO c v.lo) (scaleO c v.hi) f else tight (scaleO c v.hi) (scaleO c v.lo) f
def neg (v : AVal) : AVal := scale (-1) v
def sub (u v : AVal) : AVal := add u (neg v)

/-- Half the squares and the radius of what is left of a product of two noise parts. -/
def halfDiag : List Rat → List Rat → Rat
  | a :: l, b :: m => a * b / 2 + halfDiag l m
  | _, _ => 0
def crossRad : List Rat → List Rat → Rat
  | a :: l, b :: m => rabs (a * b) / 2 + radius (addL (scaleL a m) (scaleL b l)) + crossRad l m
  | _, _ => 0

def min4 (a b c d : Rat) : Rat := minO (some (minO (some a) b)) (minO (some c) d)
def max4 (a b c d : Rat) : Rat := maxO (some (maxO (some a) b)) (maxO (some c) d)

def IsPoint (v : AVal) : Option Rat :=
  match v.lo, v.hi with
  | some a, some b => if a = b then some a else none
  | _, _ => none

/-- Product of two bounded forms. `same` marks a register times itself. -/
def mulForms (N : Nat) (same : Bool) (u v : AVal) : AVal :=
  match u.lo, u.hi, u.form, v.lo, v.hi, v.form with
  | some a, some b, some (p, l), some c, some d, some (q, m) =>
    let low := min4 (a * c) (a * d) (b * c) (b * d)
    tight (some (if same then maxO (some low) 0 else low)) (some (max4 (a * c) (a * d) (b * c) (b * d)))
      (some (p * q + halfDiag l m, addL (addL (scaleL p m) (scaleL q l)) (fresh N (crossRad l m))))
  | _, _, _, _, _, _ => ⟨none, none, none⟩
def mul (N : Nat) (same : Bool) (u v : AVal) : AVal :=
  match IsPoint u, IsPoint v with
  | some a, _ => scale a v
  | none, some b => scale b u
  | none, none => mulForms N same u v

/-- The range excludes zero. -/
def apart (v : AVal) : Bool :=
  (match v.lo with | some a => decide (0 < a) | none => false) ||
    (match v.hi with | some b => decide (b < 0) | none => false)

/-- Reciprocal. `1/x + s x` is monotone on the range when `s` is the least `1/x²`. -/
def inv (N : Nat) (v : AVal) : Option AVal :=
  if apart v then
    match v.lo, v.hi, v.form with
    | some a, some b, some (c, l) =>
      let s := 1 / maxO (some (a * a)) (b * b)
      let g := 1 / b + s * b
      let h := 1 / a + s * a
      some (tight (some (1 / b)) (some (1 / a))
        (some ((g + h) / 2 - s * c, addL (scaleL (-s) l) (fresh N ((h - g) / 2)))))
    | lo, hi, _ => some ⟨some (match hi with | some b => 1 / b | none => 0),
        some (match lo with | some a => 1 / a | none => 0), none⟩
  else none

/-- `x ≤ y` cuts the noise symbols that occur in `x - y`. For coefficient `a` with sign `σ` it gives
`σ e ≤ top`, and the symbol is rescaled to that range. -/
def topOf (s a : Rat) : Rat := minO (some 1) (s / rabs a - 1)
def cutL (s : Rat) : List Rat → List Rat → List Rat
  | _, [] => []
  | [], v :: l => v :: l
  | a :: f, v :: l => (if a = 0 then v else v * (topOf s a + 1) / 2) :: cutL s f l
def shiftL (s : Rat) : List Rat → List Rat → Rat
  | a :: f, v :: l => (if a = 0 then 0 else v * (topOf s a - 1) / 2 * (if 0 < a then 1 else -1)) + shiftL s f l
  | _, _ => 0
def cutV (s : Rat) (f : List Rat) (v : AVal) : AVal :=
  match v.form with
  | some (c, l) => tight v.lo v.hi (some (c + shiftL s f l, cutL s f l))
  | none => v
/-- `none` means the guard cannot hold. -/
def assumeLe (strict : Bool) (x y : AVal) (vs : List AVal) : Option (List AVal) :=
  let d := sub x y
  match d.lo, d.form with
  | some a, some (c, f) =>
    if 0 < a ∨ (strict = true ∧ a = 0) then none else some (vs.map (cutV (radius f - c) f))
  | _, _ => some vs

/-! ### What an abstract value means -/

section Meaning
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The noise part under the assignment `ε`. -/
def noise (ε : Nat → K) : List Rat → K
  | [] => 0
  | a :: l => inj a * ε 0 + noise (fun k => ε (k + 1)) l
def Small (ε : Nat → K) : Prop := ∀ k, -1 ≤ ε k ∧ ε k ≤ 1

/-- `x` lies in the interval and, when there is a form, equals its value under `ε`. -/
def Has (ε : Nat → K) (N : Nat) (v : AVal) (x : K) : Prop :=
  (∀ a, v.lo = some a → inj a ≤ x) ∧ (∀ b, v.hi = some b → x ≤ inj b) ∧
    ∀ c l, v.form = some (c, l) → x = inj c + noise ε l ∧ l.length ≤ N

theorem inj_ofNat2 : inj (K := K) 2 = 2 := by
  have h := inj_add (K := K) 1 1
  rw [inj_one] at h
  have : (1 : Rat) + 1 = 2 := by grind
  rw [this] at h; rw [h]; grind
theorem inj_half (a : Rat) : inj (K := K) (a / 2) = inj a / 2 := by rw [inj_div, inj_ofNat2]

theorem noise_congr {ε ε' : Nat → K} : ∀ {l : List Rat}, (∀ k, k < l.length → ε k = ε' k) →
    noise ε l = noise ε' l
  | [], _ => rfl
  | a :: l, h => by
    show inj a * ε 0 + noise _ l = inj a * ε' 0 + noise _ l
    rw [h 0 (Nat.succ_pos _), noise_congr (l := l) fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]

theorem noise_addL (ε : Nat → K) (l m : List Rat) : noise ε (addL l m) = noise ε l + noise ε m := by
  induction l generalizing m ε with
  | nil => show noise ε m = 0 + noise ε m; grind
  | cons a l ih =>
    cases m with
    | nil => show noise ε (a :: l) = noise ε (a :: l) + 0; grind
    | cons b m =>
      show inj (a + b) * ε 0 + noise _ (addL l m) = (inj a * ε 0 + noise _ l) + (inj b * ε 0 + noise _ m)
      rw [ih, inj_add]; grind

theorem noise_scaleL (ε : Nat → K) (c : Rat) (l : List Rat) : noise ε (scaleL c l) = inj c * noise ε l := by
  induction l generalizing ε with
  | nil => show (0 : K) = inj c * 0; grind
  | cons a l ih =>
    show inj (c * a) * ε 0 + noise _ (scaleL c l) = inj c * (inj a * ε 0 + noise _ l)
    rw [ih, inj_mul]; grind

theorem noise_fresh (ε : Nat → K) (N : Nat) (r : Rat) : noise ε (fresh N r) = inj r * ε N := by
  induction N generalizing ε with
  | zero => show inj r * ε 0 + 0 = _; grind
  | succ N ih => show inj 0 * ε 0 + noise _ (fresh N r) = _; rw [ih, inj_zero]; grind

theorem length_addL : ∀ l m : List Rat, (addL l m).length = max l.length m.length
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by simp only [addL, List.length_cons, length_addL l m]; omega
theorem length_scaleL (c : Rat) : ∀ l : List Rat, (scaleL c l).length = l.length
  | [] => rfl
  | a :: l => by simp only [scaleL, List.length_cons, length_scaleL c l]
theorem length_fresh (r : Rat) : ∀ N, (fresh N r).length = N + 1
  | 0 => rfl
  | N + 1 => by simp only [fresh, List.length_cons, length_fresh r N]

theorem rabs_nonneg (a : Rat) : 0 ≤ rabs a := by simp only [rabs]; split <;> grind
theorem radius_nonneg : ∀ l : List Rat, 0 ≤ radius l
  | [] => Std.le_refl _
  | a :: l => by
    have := rabs_nonneg a
    have := radius_nonneg l
    show 0 ≤ rabs a + radius l; grind

/-- A coefficient times something of size at most one. -/
theorem abs_bound (a : Rat) {t : K} (h : -1 ≤ t ∧ t ≤ 1) :
    -inj (rabs a) ≤ inj a * t ∧ inj a * t ≤ inj (rabs a) := by
  simp only [rabs]; split
  · rename_i k
    have k' : 0 ≤ inj (K := K) a := by have := inj_le (K := K) (a := 0) (b := a); rw [inj_zero] at this; exact this.2 k
    have p := mul_nonneg k' (show 0 ≤ 1 - t by grind)
    have q := mul_nonneg k' (show 0 ≤ 1 + t by grind)
    grind
  · rename_i k
    have k' : inj (K := K) a ≤ 0 := by
      have := inj_le (K := K) (a := a) (b := 0); rw [inj_zero] at this; exact this.2 (by grind)
    have p := mul_nonneg (show 0 ≤ -inj (K := K) a by grind) (show 0 ≤ 1 - t by grind)
    have q := mul_nonneg (show 0 ≤ -inj (K := K) a by grind) (show 0 ≤ 1 + t by grind)
    rw [inj_neg]; grind

theorem noise_bound {ε : Nat → K} (h : Small ε) (l : List Rat) :
    -inj (radius l) ≤ noise ε l ∧ noise ε l ≤ inj (radius l) := by
  induction l generalizing ε with
  | nil => show -inj 0 ≤ (0 : K) ∧ (0 : K) ≤ inj 0; rw [inj_zero]; grind
  | cons a l ih =>
    have p := abs_bound (K := K) a (h 0)
    have q := ih (ε := fun k => ε (k + 1)) fun k => h (k + 1)
    show -inj (rabs a + radius l) ≤ inj a * ε 0 + noise _ l ∧ inj a * ε 0 + noise _ l ≤ inj (rabs a + radius l)
    rw [inj_add]; grind

theorem maxO_le {o : Option Rat} {b : Rat} {x : K} (h : ∀ a, o = some a → inj a ≤ x) (k : inj b ≤ x) :
    inj (maxO o b) ≤ x := by
  cases o with
  | none => exact k
  | some a =>
    simp only [maxO]; split
    · exact k
    · exact h a rfl
theorem le_minO {o : Option Rat} {b : Rat} {x : K} (h : ∀ a, o = some a → x ≤ inj a) (k : x ≤ inj b) :
    x ≤ inj (minO o b) := by
  cases o with
  | none => exact k
  | some a =>
    simp only [minO]; split
    · exact h a rfl
    · exact k

theorem tight_sound {ε : Nat → K} {N : Nat} {lo hi : Option Rat} {f : Option (Rat × List Rat)} {x : K}
    (hε : Small ε) (h : Has ε N ⟨lo, hi, f⟩ x) : Has ε N (tight lo hi f) x := by
  obtain ⟨h1, h2, h3⟩ := h
  cases f with
  | none => exact ⟨h1, h2, h3⟩
  | some f =>
    obtain ⟨c, l⟩ := f
    have e := (h3 c l rfl).1
    have b := noise_bound hε l
    refine ⟨fun a ha => ?_, fun a ha => ?_, h3⟩
    · cases ha; exact maxO_le h1 (by rw [inj_sub]; grind)
    · cases ha; exact le_minO h2 (by rw [inj_add]; grind)

theorem con_sound (ε : Nat → K) (N : Nat) (c : Rat) : Has ε N (con c) (inj c) := by
  refine ⟨fun a h => ?_, fun a h => ?_, fun d l h => ?_⟩
  · cases h; exact Std.le_refl _
  · cases h; exact Std.le_refl _
  · cases h; exact ⟨by show inj c = inj c + (0 : K); grind, Nat.zero_le _⟩

theorem has_mono {ε ε' : Nat → K} {N M : Nat} {v : AVal} {x : K} (h : Has ε N v x) (hN : N ≤ M)
    (e : ∀ k, k < N → ε k = ε' k) : Has ε' M v x :=
  ⟨h.1, h.2.1, fun c l k => by
    obtain ⟨p, q⟩ := h.2.2 c l k
    exact ⟨by rw [p, noise_congr fun k hk => e k (by omega)], by omega⟩⟩

/-- Give symbol `N` the value `t`. -/
def put (ε : Nat → K) (N : Nat) (t : K) : Nat → K := fun k => if k = N then t else ε k
theorem put_below (ε : Nat → K) (N : Nat) (t : K) : ∀ k, k < N → ε k = put ε N t k := fun k hk => by
  have : k ≠ N := by omega
  simp only [put, this, ite_false]
theorem put_unit {ε : Nat → K} {N : Nat} {t : K} (h : Small ε) (ht : -1 ≤ t ∧ t ≤ 1) : Small (put ε N t) :=
  fun k => by
    simp only [put]; split
    · exact ht
    · exact h k
theorem put_at (ε : Nat → K) (N : Nat) (t : K) : put ε N t N = t := by simp only [put, ite_true]

/-- A quantity of size at most `r` is `r` times a value in `[-1, 1]`. -/
theorem as_symbol {r y : K} (h : -r ≤ y ∧ y ≤ r) : ∃ t, (-1 ≤ t ∧ t ≤ 1) ∧ r * t = y := by
  by_cases k : r = 0
  · exact ⟨0, by grind, by grind⟩
  · have p : 0 < r := by grind
    have e : r * (y / r) = y := by grind
    refine ⟨y / r, ?_, e⟩
    generalize y / r = t at e
    constructor
    · have := nonneg_of_mul_nonneg (b := t + 1) p (by grind); grind
    · have := nonneg_of_mul_nonneg (b := 1 - t) p (by grind); grind

theorem add2_eq {a b : Option Rat} {c : Rat} (h : add2 a b = some c) :
    ∃ x y, a = some x ∧ b = some y ∧ c = x + y := by
  cases a <;> cases b <;> simp [add2] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem add_sound {ε : Nat → K} {N : Nat} {u v : AVal} {x y : K} (hε : Small ε) (hu : Has ε N u x)
    (hv : Has ε N v y) : Has ε N (add u v) (x + y) := by
  refine tight_sound hε ⟨fun a h => ?_, fun a h => ?_, fun c l h => ?_⟩
  · obtain ⟨p, q, hp, hq, rfl⟩ := add2_eq h
    have := hu.1 p hp; have := hv.1 q hq; rw [inj_add]; grind
  · obtain ⟨p, q, hp, hq, rfl⟩ := add2_eq h
    have := hu.2.1 p hp; have := hv.2.1 q hq; rw [inj_add]; grind
  · cases hf : u.form with
    | none => simp [hf, addF] at h
    | some f => cases hg : v.form with
      | none => simp [hf, hg, addF] at h
      | some g =>
        simp only [hf, hg, addF, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨p1, p2⟩ := hu.2.2 _ _ hf
        obtain ⟨q1, q2⟩ := hv.2.2 _ _ hg
        refine ⟨by rw [noise_addL, inj_add]; grind, by rw [length_addL]; omega⟩

theorem inj_pos {a : Rat} (h : 0 < a) : 0 < inj (K := K) a := by
  have := inj_lt (K := K) (a := 0) (b := a); rw [inj_zero] at this; exact this.2 h
theorem inj_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ inj (K := K) a := by
  have := inj_le (K := K) (a := 0) (b := a); rw [inj_zero] at this; exact this.2 h

theorem scale_sound {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (c : Rat) (hε : Small ε)
    (h : Has ε N v x) : Has ε N (scale c v) (inj c * x) := by
  have form : ∀ d l, (match v.form with | some (d, l) => some (c * d, scaleL c l) | none => none) = some (d, l) →
      inj c * x = inj d + noise ε l ∧ l.length ≤ N := fun d l k => by
    cases hf : v.form with
    | none => simp [hf] at k
    | some f =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      obtain ⟨p1, p2⟩ := h.2.2 _ _ hf
      exact ⟨by rw [noise_scaleL, inj_mul]; grind, by rw [length_scaleL]; exact p2⟩
  have ends : ∀ {o : Option Rat} {a : Rat}, scaleO c o = some a → ∃ b, o = some b ∧ a = c * b := fun {o a} k => by
    cases o <;> simp [scaleO] at k
    exact ⟨_, rfl, k.symm⟩
  simp only [scale]; split
  · rename_i z; rw [z, inj_zero]
    have := con_sound ε N 0
    rw [inj_zero] at this
    have e : (0 : K) * x = 0 := by grind
    rw [e]; exact this
  · split
    · rename_i pos
      have p := inj_pos (K := K) pos
      refine tight_sound hε ⟨fun a k => ?_, fun a k => ?_, form⟩
      · obtain ⟨b, hb, rfl⟩ := ends k
        have := mul_nonneg (show 0 ≤ inj (K := K) c by grind) (show 0 ≤ x - inj b by have := h.1 b hb; grind)
        rw [inj_mul]; grind
      · obtain ⟨b, hb, rfl⟩ := ends k
        have := mul_nonneg (show 0 ≤ inj (K := K) c by grind) (show 0 ≤ inj b - x by have := h.2.1 b hb; grind)
        rw [inj_mul]; grind
    · rename_i nz np
      have p := inj_nonneg (K := K) (a := -c) (by grind)
      rw [inj_neg] at p
      refine tight_sound hε ⟨fun a k => ?_, fun a k => ?_, form⟩
      · obtain ⟨b, hb, rfl⟩ := ends k
        have := mul_nonneg p (show 0 ≤ inj b - x by have := h.2.1 b hb; grind)
        rw [inj_mul]; grind
      · obtain ⟨b, hb, rfl⟩ := ends k
        have := mul_nonneg p (show 0 ≤ x - inj b by have := h.1 b hb; grind)
        rw [inj_mul]; grind

theorem neg_sound {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (hε : Small ε) (h : Has ε N v x) :
    Has ε N (neg v) (-x) := by
  have := scale_sound (-1) hε h
  rw [inj_neg, inj_one] at this
  have e : -(1 : K) * x = -x := by grind
  rw [e] at this; exact this

theorem sub_sound {ε : Nat → K} {N : Nat} {u v : AVal} {x y : K} (hε : Small ε) (hu : Has ε N u x)
    (hv : Has ε N v y) : Has ε N (sub u v) (x - y) := by
  have := add_sound hε hu (neg_sound hε hv)
  have e : x + -y = x - y := by grind
  rw [e] at this; exact this
end Meaning
end IR
end UniversalCertUnification
