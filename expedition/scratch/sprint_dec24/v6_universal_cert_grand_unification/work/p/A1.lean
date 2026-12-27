open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace UniversalCertUnification

/-! ## 0. Finite sums and order facts over any linearly ordered field -/

section Toolkit
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

theorem sq_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact mul_nonneg h h
  · have := mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by grind

theorem pos_of_mul_pos {a b : K} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  rcases Std.le_total (a := b) (b := 0) with k | k
  · have := mul_nonneg (a := a) (b := -b) (by grind) (by grind)
    grind
  · grind

theorem nonneg_of_mul_nonneg {a b : K} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  rcases Std.le_total (a := 0) (b := b) with k | k
  · exact k
  · by_cases q : b = 0
    · grind
    · have := mul_pos (a := a) (b := -b) ha (by grind)
      grind

/-- `f 0 + ... + f (n-1)`. -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    show sum n f + f n = sum n g + g n
    rw [sum_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sum_zero (n : Nat) : sum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sum n _ + 0 = 0; rw [ih]; grind

theorem sum_add (f g : Nat → K) (n : Nat) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => show (0 : K) = 0 + 0; grind
  | succ n ih => show sum n _ + (f n + g n) = (sum n f + f n) + (sum n g + g n); rw [ih]; grind

theorem sum_mul (a : K) (f : Nat → K) (n : Nat) : sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => show (0 : K) = a * 0; grind
  | succ n ih => show sum n _ + a * f n = a * (sum n f + f n); rw [ih]; grind

theorem sum_comm (f : Nat → Nat → K) (m n : Nat) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m fun i => f i j) := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    show sum m _ + sum n (f m) = sum n (fun j => sum m (fun i => f i j) + f m j)
    rw [ih, sum_add]

theorem sum_append (f : Nat → K) (m n : Nat) :
    sum (m + n) f = sum m f + sum n (fun j => f (m + j)) := by
  induction n with
  | zero => show sum m f = sum m f + 0; grind
  | succ n ih => show sum (m + n) f + f (m + n) = _ + (sum n _ + f (m + n)); rw [ih]; grind

theorem sum_nonneg {f : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sum n f
  | 0, _ => Std.le_refl 0
  | n + 1, h => by
    have a := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    show 0 ≤ sum n f + f n
    grind

theorem sum_eq_zero {f : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ f i) → sum n f = 0 →
    ∀ i, i < n → f i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, e, i, hi => by
    have a := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    have e' : sum n f + f n = 0 := e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | k
    · exact sum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)) (by grind) i k
    · rw [k]; grind

theorem sum_pos {f : Nat → K} {n i : Nat} (h : ∀ j, j < n → 0 ≤ f j) (hi : i < n) (k : 0 < f i) :
    0 < sum n f := by
  have a := sum_nonneg h
  by_cases e : sum n f = 0
  · have := sum_eq_zero h e _ hi; grind
  · grind

/-- Euclidean pairing of two coordinate vectors. -/
def dot (n : Nat) (x y : Nat → K) : K := sum n fun i => x i * y i
/-- Matrix times vector. -/
def app (n : Nat) (M : Nat → Nat → K) (x : Nat → K) : Nat → K := fun i => sum n fun j => M i j * x j
/-- Zero on the coordinates that count. -/
def Null (n : Nat) (x : Nat → K) : Prop := ∀ i, i < n → x i = 0

theorem dot_congr {n : Nat} {x y x' y' : Nat → K} (h : ∀ i, i < n → x i = x' i)
    (k : ∀ i, i < n → y i = y' i) : dot n x y = dot n x' y' :=
  sum_congr fun i hi => by rw [h i hi, k i hi]

theorem dot_comm (n : Nat) (x y : Nat → K) : dot n x y = dot n y x :=
  sum_congr fun i _ => by grind

theorem dot_comb (n : Nat) (a b : K) (x y z : Nat → K) :
    dot n (fun i => a * x i + b * y i) z = a * dot n x z + b * dot n y z := by
  show sum n _ = a * sum n _ + b * sum n _
  rw [← sum_mul, ← sum_mul, ← sum_add]
  exact sum_congr fun i _ => by grind

theorem dot_comb_right (n : Nat) (a b : K) (x y z : Nat → K) :
    dot n z (fun i => a * x i + b * y i) = a * dot n z x + b * dot n z y := by
  rw [dot_comm, dot_comb, dot_comm n x, dot_comm n y]

theorem dot_smul (n : Nat) (a : K) (x z : Nat → K) :
    dot n (fun i => a * x i) z = a * dot n x z := by
  show sum n _ = a * sum n _
  rw [← sum_mul]; exact sum_congr fun i _ => by grind

theorem dot_null {n : Nat} {x : Nat → K} (h : Null n x) (y : Nat → K) : dot n x y = 0 := by
  rw [← sum_zero n]; exact sum_congr fun i hi => by rw [h i hi]; grind

theorem dot_self_nonneg (n : Nat) (x : Nat → K) : 0 ≤ dot n x x := sum_nonneg fun _ _ => sq_nonneg _

theorem null_of_dot_self {n : Nat} {x : Nat → K} (h : dot n x x = 0) : Null n x := fun i hi => by
  have := sum_eq_zero (fun i _ => sq_nonneg (x i)) h i hi
  grind

theorem app_congr {n : Nat} (M : Nat → Nat → K) {x y : Nat → K} (h : ∀ i, i < n → x i = y i)
    (i : Nat) : app n M x i = app n M y i := sum_congr fun j hj => by rw [h j hj]

theorem app_comb (n : Nat) (M : Nat → Nat → K) (a b : K) (x y : Nat → K) (i : Nat) :
    app n M (fun j => a * x j + b * y j) i = a * app n M x i + b * app n M y i := by
  show sum n _ = a * sum n _ + b * sum n _
  rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun j _ => by grind

theorem app_smul (n : Nat) (M : Nat → Nat → K) (a : K) (x : Nat → K) (i : Nat) :
    app n M (fun j => a * x j) i = a * app n M x i := by
  show sum n _ = a * sum n _
  rw [← sum_mul]; exact sum_congr fun j _ => by grind

theorem app_null {n : Nat} (M : Nat → Nat → K) {x : Nat → K} (h : Null n x) (i : Nat) :
    app n M x i = 0 := by
  rw [← sum_zero n]; exact sum_congr fun j hj => by rw [h j hj]; grind

theorem adjoint (n : Nat) (M : Nat → Nat → K) (x y : Nat → K) :
    dot n x (app n M y) = dot n (app n (fun i j => M j i) x) y := by
  have l : dot n x (app n M y) = sum n fun i => sum n fun j => x i * (M i j * y j) :=
    sum_congr fun i _ => (sum_mul _ _ _).symm
  rw [l, sum_comm]
  refine sum_congr fun j _ => ?_
  show _ = sum n (fun i => M i j * x i) * y j
  have r : sum n (fun i => M i j * x i) * y j = y j * sum n (fun i => M i j * x i) := by grind
  rw [r, ← sum_mul]; exact sum_congr fun i _ => by grind
end Toolkit

/-! ## 1. The interface

A certificate is data, not a promise. It exhibits the margin as a guaranteed reserve plus a sum of
nonnegative prices times nonnegative slacks, after clearing one positive denominator. -/

section Interface
variable (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure UniversalCert (X : Type) where
  /-- the envelope: which states the certificate speaks about -/
  dom : X → Prop
  /-- the barrier: the state is safe when this is at least `reserve` -/
  margin : X → K
  reserve : K
  terms : Nat
  scale : X → K
  price : Nat → X → K
  slack : Nat → X → K
  scale_pos : ∀ x, dom x → 0 < scale x
  price_nonneg : ∀ x, dom x → ∀ j, j < terms → 0 ≤ price j x
  slack_nonneg : ∀ x, dom x → ∀ j, j < terms → 0 ≤ slack j x
  identity : ∀ x, dom x →
    scale x * (margin x - reserve) = sum terms fun j => price j x * slack j x
end Interface

namespace UniversalCert
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  {X : Type}

/-- Every state in the envelope keeps the reserve. -/
theorem sound (C : UniversalCert K X) {x : X} (h : C.dom x) : C.reserve ≤ C.margin x := by
  have a := sum_nonneg fun j hj => mul_nonneg (C.price_nonneg x h j hj) (C.slack_nonneg x h j hj)
  rw [← C.identity x h] at a
  have := nonneg_of_mul_nonneg (C.scale_pos x h) a
  grind

/-- Complementary slackness: the reserve is met exactly when every product vanishes. -/
theorem tight_iff (C : UniversalCert K X) {x : X} (h : C.dom x) :
    C.margin x = C.reserve ↔ ∀ j, j < C.terms → C.price j x = 0 ∨ C.slack j x = 0 := by
  have a := fun j (hj : j < C.terms) =>
    mul_nonneg (C.price_nonneg x h j hj) (C.slack_nonneg x h j hj)
  have b := C.identity x h
  constructor
  · intro e j hj
    exact mul_eq_zero (sum_eq_zero a (by rw [← b, e]; grind) j hj)
  · intro e
    have z : sum C.terms (fun j => C.price j x * C.slack j x) = 0 := by
      rw [← sum_zero C.terms]
      exact sum_congr fun j hj => by rcases e j hj with k | k <;> rw [k] <;> grind
    rw [z] at b
    have := C.scale_pos x h
    rcases mul_eq_zero b with k | k <;> grind

/-- A state of the envelope attains the reserve. -/
def Sharp (C : UniversalCert K X) : Prop := ∃ x, C.dom x ∧ C.margin x = C.reserve

/-- With a tight state the reserve is the best constant, so no slack is hidden. -/
theorem Sharp.best {C : UniversalCert K X} (h : C.Sharp) (r : K) :
    (∀ x, C.dom x → r ≤ C.margin x) ↔ r ≤ C.reserve := by
  obtain ⟨x, hx, e⟩ := h
  constructor
  · intro k; have := k x hx; grind
  · intro k y hy; have := C.sound hy; grind

/-- The interface alone carries no content. Any true bound can be packaged with one term whose
slack is the claim itself, so the information sits in the prices and slacks. -/
theorem every_bound_fits (dom : X → Prop) (margin : X → K) (r : K) :
    (∀ x, dom x → r ≤ margin x) ↔
      ∃ C : UniversalCert K X, C.dom = dom ∧ C.margin = margin ∧ C.reserve = r := by
  constructor
  · intro h
    refine ⟨⟨dom, margin, r, 1, fun _ => 1, fun _ _ => 1, fun _ x => margin x - r, ?_, ?_, ?_, ?_⟩,
      rfl, rfl, rfl⟩
    · intro _ _; grind
    · intro _ _ _ _; grind
    · intro x hx _ _; have := h x hx; grind
    · intro x _; show _ = (0 : K) + _; grind
  · rintro ⟨C, rfl, rfl, rfl⟩ x hx; exact C.sound hx

/-- Certificates on the pieces of a cover certify the whole with the least reserve. -/
theorem glue {ι : Type} (C : ι → UniversalCert K X) (dom : X → Prop) (margin : X → K) (r : K)
    (cover : ∀ x, dom x → ∃ i, (C i).dom x) (same : ∀ i, (C i).margin = margin)
    (least : ∀ i, r ≤ (C i).reserve) : ∀ x, dom x → r ≤ margin x := fun x hx => by
  obtain ⟨i, hi⟩ := cover x hx
  have a := (C i).sound hi
  have b := least i
  rw [same i] at a; grind
end UniversalCert
