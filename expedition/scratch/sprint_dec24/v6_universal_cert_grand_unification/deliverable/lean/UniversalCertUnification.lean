/-!
# One certificate interface for seven physical domains

Lean core only; every statement holds over any linearly ordered field, so it covers rational data
and real states alike.

0. Finite sums and order facts.
1. The interface `UniversalCert`: margin minus reserve, times a positive scale, is a sum of price times slack.
2. The domain instances: saturated grid-forming inverters, isotropic lattices, desalination work and area,
   compressed battery electrolytes, dynamic catalysis, seeded divertor blends.
3. Generic reachability: `F = J e + M s` with the two null conditions, solved exactly.
4. Metatheorem A: margins under coupling, and the exact price of a lossy port.
5. Metatheorem B: exact obstructions, and what they say in each domain.
6. Metatheorem C: a rational interval and affine interpreter for register programs is sound along all runs.
   The programs between the two GENERATED marks are written by `verify_universal_unification.py`.
7. From accepted programs back to the domain certificates.
-/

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

/-! ## 2. Domain instances -/

section Domains
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Select one of three entries. -/
def pick3 (a b c : K) : Nat → K
  | 0 => a | 1 => b | _ => c
theorem forall_lt_two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, j < 2 → P j
  | 0, _ => h0 | 1, _ => h1 | _ + 2, h => absurd h (by omega)
theorem forall_lt_three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, j < 3 → P j
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | _ + 3, h => absurd h (by omega)
theorem sum_three (f : Nat → K) : sum 3 f = f 0 + f 1 + f 2 := by
  show (((0 : K) + f 0) + f 1) + f 2 = _; grind
theorem sum_two (f : Nat → K) : sum 2 f = f 0 + f 1 := by show ((0 : K) + f 0) + f 1 = _; grind
theorem sum_one (f : Nat → K) : sum 1 f = f 0 := by show (0 : K) + f 0 = _; grind

/-! ### Parent framework: interpolation of a residual along one time segment -/

/-- One segment of the reward ceiling: `r + p = (1-t) a + t b` with `a, b ≤ 0 ≤ p`. -/
structure Segment (K : Type) where
  (t a b r p : K)

def segmentCert : UniversalCert K (Segment K) where
  dom x := 0 ≤ x.t ∧ x.t ≤ 1 ∧ x.a ≤ 0 ∧ x.b ≤ 0 ∧ 0 ≤ x.p ∧ x.r + x.p = (1 - x.t) * x.a + x.t * x.b
  margin x := -x.r
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 (1 - x.t) x.t 1 j
  slack j x := pick3 (-x.a) (-x.b) x.p j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

/-! ### Grid-forming inverters: storage decay under current saturation -/

structure GridState (K : Type) where
  (V rate Q loss leak n Vdot : K)

/-- `Vdot ≤ -Q - loss n + leak n`, `rate V ≤ Q` and `leak ≤ loss` give `Vdot ≤ -rate V`.
The saturation multiplier `n` is the price of the sector budget. -/
def gridCert : UniversalCert K (GridState K) where
  dom x := x.rate * x.V ≤ x.Q ∧ x.leak ≤ x.loss ∧ 0 ≤ x.n ∧ x.Vdot ≤ -x.Q - x.loss * x.n + x.leak * x.n
  margin x := -(x.rate * x.V) - x.Vdot
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 1 1 x.n j
  slack j x := pick3 (-x.Q - x.loss * x.n + x.leak * x.n - x.Vdot) (x.Q - x.rate * x.V)
    (x.loss - x.leak) j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

theorem gridCert_sharp : (gridCert (K := K)).Sharp :=
  ⟨⟨1, 1, 1, 1, 1, 1, -1⟩, by refine ⟨?_, ?_, ?_, ?_⟩ <;> grind, by show -((1 : K) * 1) - -1 = 0; grind⟩

/-- Storage decays strictly at any magnitude of the saturation multiplier. -/
theorem grid_decay {x : GridState K} (h : gridCert.dom x) (hV : 0 < x.V) (hr : 0 < x.rate) :
    x.Vdot ≤ -(x.rate * x.V) ∧ x.Vdot < 0 := by
  have a : (0 : K) ≤ -(x.rate * x.V) - x.Vdot := gridCert.sound h
  have := mul_pos hr hV
  grind

/-! ### Lattice metamaterials: isotropic pin trusses cannot exceed one third of the Voigt bound -/

/-- Squared bar strain for the trial with unit axial and `-1/3` transverse strain,
as a function of the cosine between bar and load. -/
def trial (z : K) : K := (4 * (z * z) - 1) / 3 * ((4 * (z * z) - 1) / 3)

/-- Six rational loading directions. -/
def dirA : Nat → K
  | 0 => 1 | 1 => 0 | 2 => 3 / 5 | 3 => 3 / 5 | 4 => 4 / 5 | _ => 4 / 5
def dirB : Nat → K
  | 0 => 0 | 1 => 1 | 2 => 4 / 5 | 3 => -(4 / 5) | 4 => 3 / 5 | _ => -(3 / 5)
/-- Their positive rational weights. -/
def dirW : Nat → K
  | 0 => 527 / 2304 | 1 => 527 / 2304 | _ => 625 / 4608

theorem sum_six (f : Nat → K) : sum 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  show ((((((0 : K) + f 0) + f 1) + f 2) + f 3) + f 4) + f 5 = _; grind
theorem forall_lt_six {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ j, j < 6 → P j
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
  | _ + 6, h => absurd h (by omega)

/-- Averaging the trial energy of any bar over the six directions gives exactly one third.
The original argument used three directions 60 degrees apart and a square root of three. -/
theorem rational_cubature (x y : K) (h : x * x + y * y = 1) :
    sum 6 (fun k => dirW k * trial (dirA k * x + dirB k * y)) = 1 / 3 := by
  rw [sum_six]; simp only [dirW, dirA, dirB, trial]; grind

theorem dir_unit : ∀ k, k < 6 → dirA k * dirA k + dirB k * dirB k = (1 : K) := by
  apply forall_lt_six <;> simp only [dirA, dirB] <;> grind

structure LatticeState (K : Type) where
  bars : Nat
  (v x y : Nat → K)
  E : K

/-- Energy of the affine trial for loading along `(a, b)`. -/
def trialEnergy (s : LatticeState K) (a b : K) : K :=
  sum s.bars fun i => s.v i * trial (a * s.x i + b * s.y i)

/-- `E` is the relaxed modulus. Loading along the six directions already bounds it; an isotropic lattice
passes every direction, hence these six. -/
def latticeCert : UniversalCert K (LatticeState K) where
  dom s := (∀ i, i < s.bars → s.x i * s.x i + s.y i * s.y i = 1) ∧
    ∀ k, k < 6 → s.E ≤ trialEnergy s (dirA k) (dirB k)
  margin s := sum s.bars s.v / 3 - s.E
  reserve := 0
  terms := 6
  scale _ := 1
  price k _ := dirW k
  slack k s := trialEnergy s (dirA k) (dirB k) - s.E
  scale_pos _ _ := by grind
  price_nonneg _ _ := by apply forall_lt_six <;> simp only [dirW] <;> grind
  slack_nonneg s h k hk := by have := h.2 k hk; grind
  identity s h := by
    have a : sum 6 (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) = 1 / 3 * sum s.bars s.v := by
      rw [← sum_mul, show (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) = fun k =>
        sum s.bars fun i => dirW k * (s.v i * trial (dirA k * s.x i + dirB k * s.y i)) from
          funext fun k => (sum_mul _ _ _).symm, sum_comm]
      refine sum_congr fun i hi => ?_
      have c := rational_cubature _ _ (h.1 i hi)
      have d : sum 6 (fun k => dirW k * (s.v i * trial (dirA k * s.x i + dirB k * s.y i))) =
          s.v i * sum 6 (fun k => dirW k * trial (dirA k * s.x i + dirB k * s.y i)) := by
        rw [← sum_mul]; exact sum_congr fun k _ => by grind
      rw [d, c]; grind
    have b : sum 6 (dirW (K := K)) = 1 := by rw [sum_six]; simp only [dirW]; grind
    have e : sum 6 (fun k => dirW k * (trialEnergy s (dirA k) (dirB k) - s.E)) =
        sum 6 (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) + -s.E * sum 6 (dirW (K := K)) := by
      rw [← sum_mul, ← sum_add]; exact sum_congr fun k _ => by grind
    rw [e, a, b]; grind

/-- An isotropic pin lattice of any number of bars has at most one third of the Voigt modulus. -/
theorem isotropic_third (s : LatticeState K) (unit : ∀ i, i < s.bars → s.x i * s.x i + s.y i * s.y i = 1)
    (iso : ∀ a b : K, a * a + b * b = 1 → s.E ≤ trialEnergy s a b) : s.E ≤ sum s.bars s.v / 3 := by
  have h : (0 : K) ≤ sum s.bars s.v / 3 - s.E := latticeCert.sound ⟨unit, fun k hk => iso _ _ (dir_unit k hk)⟩
  grind

/-- A six-family truss with rational directions attains the bound, so one third is best possible. -/
theorem latticeCert_sharp : (latticeCert (K := K)).Sharp := by
  refine ⟨⟨6, dirW, dirA, dirB, 1 / 3⟩, ⟨dir_unit, fun k hk => ?_⟩, ?_⟩
  · have c := rational_cubature (dirA (K := K) k) (dirB k) (dir_unit k hk)
    have : trialEnergy (⟨6, dirW, dirA, dirB, 1 / 3⟩ : LatticeState K) (dirA k) (dirB k) = 1 / 3 := by
      rw [← c]; exact sum_congr fun k _ => by simp only [trial]; grind
    show (1 / 3 : K) ≤ _
    rw [this]; exact Std.le_refl _
  · show sum 6 (dirW (K := K)) / 3 - 1 / 3 = 0
    rw [sum_six]; simp only [dirW]; grind

/-! ### Desalination: work ledger and membrane area floor -/

/-- Electric work, hydraulic work, recovered work, reversible gain, losses, two efficiencies. -/
structure PlantState (K : Type) where
  (W H X G L p e : K)

def ledgerCert : UniversalCert K (PlantState K) where
  dom x := x.p * x.W = x.H - x.e * x.X ∧ x.H - x.X = x.G + x.L ∧ x.p ≤ 1 ∧ x.e ≤ 1 ∧
    0 ≤ x.W ∧ 0 ≤ x.X ∧ 0 ≤ x.L
  margin x := x.W - x.G
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 (1 - x.p) (1 - x.e) 1 j
  slack j x := pick3 x.W x.X x.L j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

theorem ledgerCert_sharp : (ledgerCert (K := K)).Sharp :=
  ⟨⟨1, 1, 0, 1, 0, 1, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by show (1 : K) - 1 = 0; grind⟩

/-- Pressure, resistance, area, reversible work, integrated flux. -/
structure MembraneState (K : Type) where
  (P R A G X : K)

/-- A target `G` needs area at least `4 R G / P²`. One square and one feasibility slack. -/
def areaCert : UniversalCert K (MembraneState K) where
  dom x := 0 < x.R ∧ 0 < x.A ∧ x.G * x.A + x.R * x.X * x.X ≤ x.P * x.X * x.A
  margin x := x.P * x.P * x.A - 4 * x.R * x.G
  reserve := 0
  terms := 2
  scale x := x.A
  price j x := pick3 1 (4 * x.R) 0 j
  slack j x := pick3 ((2 * x.R * x.X - x.P * x.A) * (2 * x.R * x.X - x.P * x.A))
    (x.P * x.X * x.A - (x.G * x.A + x.R * x.X * x.X)) 0 j
  scale_pos x h := h.2.1
  price_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_two (by simp only [pick3]; exact sq_nonneg _) (by simp only [pick3]; grind)
  identity x h := by rw [sum_two]; simp only [pick3]; grind

theorem areaCert_sharp : (areaCert (K := K)).Sharp :=
  ⟨⟨2, 1, 1, 1, 1⟩, by refine ⟨?_, ?_, ?_⟩ <;> grind, by show (2 : K) * 2 * 1 - 4 * 1 * 1 = 0; grind⟩

/-! ### Solid-state battery: force balance caps what compressed skins can shield -/

/-- Weights `μ` and loads on the crack depths, compression `c` at the nodes, shielding kernel `h`,
admissible intensity `lim`, supremum `S` and force budget `B`. -/
structure PlateState (K : Type) where
  (μ load c : Nat → K)
  h : Nat → Nat → K
  (lim S B : K)

/-- Room left below the admissible intensity at depth `a`. -/
def crackRoom (nodes : Nat) (x : PlateState K) (a : Nat) : K :=
  x.lim - (x.load a - sum nodes fun k => x.h a k * x.c k)
/-- Room left below the kernel supremum at node `k`. -/
def kernelRoom (depths : Nat) (x : PlateState K) (k : Nat) : K :=
  x.S - sum depths fun a => x.μ a * x.h a k

/-- Weak duality: depth weights price the crack condition, compressions price the kernel supremum. -/
def plateCert (depths nodes : Nat) : UniversalCert K (PlateState K) where
  dom x := (∀ a, a < depths → 0 ≤ x.μ a) ∧ (∀ k, k < nodes → 0 ≤ x.c k) ∧
    (∀ k, k < nodes → 0 ≤ kernelRoom depths x k) ∧ sum nodes x.c = x.B ∧
    ∀ a, a < depths → 0 ≤ crackRoom nodes x a
  margin x := x.lim * sum depths x.μ + x.S * x.B - sum depths fun a => x.μ a * x.load a
  reserve := 0
  terms := depths + nodes
  scale _ := 1
  price j x := if j < depths then x.μ j else x.c (j - depths)
  slack j x := if j < depths then crackRoom nodes x j else kernelRoom depths x (j - depths)
  scale_pos _ _ := by grind
  price_nonneg x h j hj := by
    by_cases k : j < depths
    · simp only [k, ite_true]; exact h.1 j k
    · simp only [k, ite_false]; exact h.2.1 _ (by omega)
  slack_nonneg x h j hj := by
    by_cases k : j < depths
    · simp only [k, ite_true]; exact h.2.2.2.2 j k
    · simp only [k, ite_false]; exact h.2.2.1 _ (by omega)
  identity x h := by
    rw [sum_append]
    have a : sum depths (fun j => (if j < depths then x.μ j else x.c (j - depths)) *
          (if j < depths then crackRoom nodes x j else kernelRoom depths x (j - depths))) =
        x.lim * sum depths x.μ + -1 * sum depths (fun a => x.μ a * x.load a) +
          sum depths (fun a => sum nodes fun k => x.μ a * (x.h a k * x.c k)) := by
      rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
      exact sum_congr fun j hj => by simp only [hj, ite_true, sum_mul, crackRoom]; grind
    have b : sum nodes (fun j => (if depths + j < depths then x.μ (depths + j) else
          x.c (depths + j - depths)) * (if depths + j < depths then crackRoom nodes x (depths + j)
          else kernelRoom depths x (depths + j - depths))) =
        x.S * sum nodes x.c + -1 * sum nodes (fun k => sum depths fun a => x.μ a * (x.h a k * x.c k)) := by
      rw [← sum_mul, ← sum_mul, ← sum_add]
      refine sum_congr fun j _ => ?_
      have q : ¬ depths + j < depths := by omega
      have r : sum depths (fun a => x.μ a * (x.h a j * x.c j)) =
          x.c j * sum depths fun a => x.μ a * x.h a j := by
        rw [← sum_mul]; exact sum_congr fun a _ => by grind
      simp only [q, ite_false, Nat.add_sub_cancel_left, r, kernelRoom]; grind
    rw [a, b, sum_comm, h.2.2.2.1]; grind

/-- One depth, one node, unit data: the budget is spent exactly. -/
theorem plateCert_sharp : (plateCert (K := K) 1 1).Sharp := by
  refine ⟨⟨fun _ => 1, fun _ => 2, fun _ => 1, fun _ _ => 1, 1, 1, 1⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _; grind
  · intro _ _; grind
  · intro _ _; show (0 : K) ≤ 1 - (0 + 1 * 1); grind
  · show (0 : K) + 1 = 1; grind
  · intro _ _; show (0 : K) ≤ 1 - (2 - (0 + 1 * 1)); grind
  · show (1 : K) * (0 + 1) + 1 * 1 - (0 + 1 * 2) = 0; grind

/-- Overspending the budget forces some depth past its limit. -/
theorem some_depth_fails (depths nodes : Nat) (x : PlateState K) (hμ : ∀ a, a < depths → 0 ≤ x.μ a)
    (hc : ∀ k, k < nodes → 0 ≤ x.c k) (hS : ∀ k, k < nodes → 0 ≤ kernelRoom depths x k)
    (hB : sum nodes x.c = x.B)
    (over : x.lim * sum depths x.μ + x.S * x.B < sum depths fun a => x.μ a * x.load a) :
    ∃ a, a < depths ∧ crackRoom nodes x a < 0 := by
  refine Classical.byContradiction fun k => ?_
  have q : (0 : K) ≤ x.lim * sum depths x.μ + x.S * x.B - sum depths fun a => x.μ a * x.load a :=
    (plateCert depths nodes).sound ⟨hμ, hc, hS, hB, fun a ha => Classical.byContradiction fun r =>
      k ⟨a, ha, by grind⟩⟩
  grind

/-- Duty, off-to-mean ratio, ohmic-to-kinetic ratio of a two-level current wave. -/
structure PulseState (K : Type) where
  (D r z : K)

/-- Third-moment growth against curvature: a fast wave lowers peak intensity iff this is below 3. -/
def pulseRule (x : PulseState K) : K :=
  ((1 + x.z) * (1 + x.z) * (1 + x.z) - 1) * ((1 - x.r) * (1 - 2 * x.D) / x.D)

/-- At half duty or more the rule keeps its full reserve of 3. -/
def longDutyCert : UniversalCert K (PulseState K) where
  dom x := 1 / 2 ≤ x.D ∧ x.r ≤ 1 ∧ 0 ≤ x.z
  margin x := 3 - pulseRule x
  reserve := 3
  terms := 1
  scale x := x.D
  price _ x := x.z * (3 + 3 * x.z + x.z * x.z) * (1 - x.r)
  slack _ x := 2 * x.D - 1
  scale_pos x h := by grind
  price_nonneg x h _ _ := mul_nonneg (mul_nonneg h.2.2 (by have := sq_nonneg x.z; grind)) (by grind)
  slack_nonneg x h _ _ := by grind
  identity x h := by
    have : x.D ≠ 0 := by grind
    rw [sum_one]; simp only [pulseRule]; grind

theorem longDutyCert_sharp : (longDutyCert (K := K)).Sharp :=
  ⟨⟨1 / 2, 0, 1⟩, by refine ⟨?_, ?_, ?_⟩ <;> grind, by
    show (3 : K) - ((1 + 1) * (1 + 1) * (1 + 1) - 1) * ((1 - 0) * (1 - 2 * (1 / 2)) / (1 / 2)) = 3; grind⟩

/-- The two studied electrolytes at duty 1/10 and reverse ratio -1/2 sit on opposite sides. -/
def argyroditePulse : PulseState K := ⟨1 / 10, -(1 / 2), 487096 / 10000000⟩
def garnetPulse : PulseState K := ⟨1 / 10, -(1 / 2), 60887 / 100000⟩

theorem pulse_sides : pulseRule (argyroditePulse (K := K)) < 3 ∧ 3 < pulseRule (garnetPulse (K := K)) := by
  simp only [pulseRule, argyroditePulse, garnetPulse]; constructor <;> grind

/-- So no certificate of this margin with nonnegative reserve covers both waves. -/
theorem no_pulse_cert_covers_garnet (C : UniversalCert K (PulseState K))
    (m : C.margin = fun x => 3 - pulseRule x) (r : 0 ≤ C.reserve) : ¬ C.dom garnetPulse := fun h => by
  have a := C.sound h
  have b := (pulse_sides (K := K)).2
  rw [m] at a; grind

/-! ### Dynamic catalysis: the static volcano, its convex hull, and the way past it -/

structure RateState (K : Type) where
  (a b c d k : K)

/-- Net flux of the reversible two-state cycle. -/
def flux (a b c d : K) : K := (a * b - c * d) / (a + b + c + d)

/-- With `a b = k²` fixed the flux is largest at `a = b`. The only slack is a square. -/
def volcanoCert : UniversalCert K (RateState K) where
  dom x := 0 < x.a ∧ 0 < x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 < x.k ∧ x.a * x.b = x.k * x.k ∧ x.c * x.d ≤ x.k * x.k
  margin x := flux x.k x.k x.c x.d - flux x.a x.b x.c x.d
  reserve := 0
  terms := 1
  scale x := (x.k + x.k + x.c + x.d) * (x.a + x.b + x.c + x.d) * (x.a + x.b + 2 * x.k)
  price _ x := x.k * x.k - x.c * x.d
  slack _ x := (x.a - x.b) * (x.a - x.b)
  scale_pos x h := mul_pos (mul_pos (by grind) (by grind)) (by grind)
  price_nonneg x h _ _ := by grind
  slack_nonneg x _ _ _ := sq_nonneg _
  identity x h := by
    have p : x.k + x.k + x.c + x.d ≠ 0 := by grind
    have q : x.a + x.b + x.c + x.d ≠ 0 := by grind
    rw [sum_one]; simp only [flux]; grind

theorem volcanoCert_sharp : (volcanoCert (K := K)).Sharp :=
  ⟨⟨1, 1, 0, 0, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by
    show flux (1 : K) 1 0 0 - flux 1 1 0 0 = 0; grind⟩

/-- Time shares and phase rates. -/
structure MixState (K : Type) where
  (w j : Nat → K)
  cap : K

/-- Averaging steady rates cannot leave the cap: the shares are the prices. -/
def quasistaticCert (phases : Nat) : UniversalCert K (MixState K) where
  dom x := (∀ i, i < phases → 0 ≤ x.w i) ∧ sum phases x.w = 1 ∧ ∀ i, i < phases → x.j i ≤ x.cap
  margin x := x.cap - sum phases fun i => x.w i * x.j i
  reserve := 0
  terms := phases
  scale _ := 1
  price i x := x.w i
  slack i x := x.cap - x.j i
  scale_pos _ _ := by grind
  price_nonneg x h := h.1
  slack_nonneg x h i hi := by have := h.2.2 i hi; grind
  identity x h := by
    have : sum phases (fun i => x.w i * (x.cap - x.j i)) =
        x.cap * sum phases x.w + -1 * sum phases (fun i => x.w i * x.j i) := by
      rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun i _ => by grind
    rw [this, h.2.1]; grind

theorem quasistaticCert_sharp : (quasistaticCert (K := K) 1).Sharp :=
  ⟨⟨fun _ => 1, fun _ => 1, 1⟩, ⟨fun _ _ => by grind, by show (0 : K) + 1 = 1; grind,
    fun _ _ => Std.le_refl _⟩, by show (1 : K) - (0 + 1 * 1) = 0; grind⟩

/-- Fast switching averages the generator, not the flux. Its state leaves `a b = k²`, so the static
cap does not apply and is strictly beaten whenever the two phases differ. -/
theorem fast_switching_leaves_envelope {a b k : K} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hab : a * b = k * k) (hne : a ≠ b) :
    (∀ c d, ¬ volcanoCert.dom ⟨(a + b) / 2, (b + a) / 2, c, d, k⟩) ∧
      flux k k 0 0 < flux ((a + b) / 2) ((b + a) / 2) 0 0 := by
  have s := sq_nonneg (a - b)
  have s' : (a - b) * (a - b) ≠ 0 := fun h => by rcases mul_eq_zero h with h | h <;> grind
  have q : 4 * (k * k) < (a + b) * (a + b) := by grind
  refine ⟨fun c d h => ?_, ?_⟩
  · have := h.2.2.2.2.2.1
    simp only at this; grind
  · have r : 2 * k < a + b := by
      rcases Std.le_total (a := a + b) (b := 2 * k) with t | t
      · have := mul_nonneg (a := 2 * k - (a + b)) (b := 2 * k + (a + b)) (by grind) (by grind); grind
      · by_cases e : a + b = 2 * k
        · rw [e] at q; grind
        · grind
    have e1 : flux k k 0 0 = k / 2 := by
      have : k + k + 0 + 0 ≠ 0 := by grind
      simp only [flux]; grind
    have e2 : flux ((a + b) / 2) ((b + a) / 2) 0 0 = (a + b) / 4 := by
      have : (a + b) / 2 + (b + a) / 2 + 0 + 0 ≠ 0 := by grind
      simp only [flux]; grind
    rw [e1, e2]; grind

/-! ### Fusion divertor: a two-species blend stays in the hull of its parents -/

/-- Share, capacity of each species at the target threshold and at the X-point, claimed ratio. -/
structure BlendState (K : Type) where
  (w A B A' B' ρ : K)

def blendRatio (x : BlendState K) : K :=
  (x.w * x.A + (1 - x.w) * x.B) / (x.w * x.A' + (1 - x.w) * x.B')

/-- If neither parent exceeds `ρ`, no blend does. The shares are the prices. -/
def blendCert : UniversalCert K (BlendState K) where
  dom x := 0 ≤ x.w ∧ x.w ≤ 1 ∧ 0 < x.A' ∧ 0 < x.B' ∧ x.A ≤ x.ρ * x.A' ∧ x.B ≤ x.ρ * x.B'
  margin x := x.ρ - blendRatio x
  reserve := 0
  terms := 2
  scale x := x.w * x.A' + (1 - x.w) * x.B'
  price j x := pick3 x.w (1 - x.w) 0 j
  slack j x := pick3 (x.ρ * x.A' - x.A) (x.ρ * x.B' - x.B) 0 j
  scale_pos x h := by
    have a := mul_nonneg h.1 (show 0 ≤ x.A' by grind)
    have b := mul_nonneg (show 0 ≤ 1 - x.w by grind) (show 0 ≤ x.B' by grind)
    by_cases e : x.w = 0
    · rw [e]; grind
    · have := mul_pos (show 0 < x.w by grind) h.2.2.1; grind
  price_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  identity x h := by
    have a := mul_nonneg h.1 (show 0 ≤ x.A' by grind)
    have b := mul_nonneg (show 0 ≤ 1 - x.w by grind) (show 0 ≤ x.B' by grind)
    have q : x.w * x.A' + (1 - x.w) * x.B' ≠ 0 := by
      by_cases e : x.w = 0
      · rw [e]; grind
      · have := mul_pos (show 0 < x.w by grind) h.2.2.1; grind
    rw [sum_two]; simp only [pick3, blendRatio]; grind

theorem blendCert_sharp : (blendCert (K := K)).Sharp :=
  ⟨⟨1 / 2, 1, 1, 1, 1, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by
    show (1 : K) - (1 / 2 * 1 + (1 - 1 / 2) * 1) / (1 / 2 * 1 + (1 - 1 / 2) * 1) = 0; grind⟩

/-- Seventh power of the front requirement, X-point value 1, for leg-to-main ratio 1/4 and total flux
expansion 2: `z` runs from the target (0) to the X-point (1). -/
def legRequirement7 (z : K) : K :=
  let b := 1 / 2 + 1 / 2 * z
  b * b * b * b * b * b * b * b * b * b * b * b * b * b /
    ((1 + 1 / 4 * ((1 - z) * (1 + b))) * (1 + 1 / 4 * ((1 - z) * (1 + b))) *
     (1 + 1 / 4 * ((1 - z) * (1 + b))) * (1 + 1 / 4 * ((1 - z) * (1 + b))))
/-- The same above the X-point at height `y`: `(1 - y)^6`. -/
def upperRequirement7 (y : K) : K := (1 - y) * (1 - y) * (1 - y) * (1 - y) * (1 - y) * (1 - y)

/-- The requirement rises along the leg and falls above the X-point. -/
theorem requirement_turns : legRequirement7 (0 : K) < legRequirement7 1 ∧
    legRequirement7 (1 : K) = upperRequirement7 0 ∧ upperRequirement7 (1 / 2 : K) < upperRequirement7 0 := by
  simp only [legRequirement7, upperRequirement7]; refine ⟨?_, ?_, ?_⟩ <;> grind
end Domains

/-! ## 3. Metriplectic certificates

`e` and `s` are the energy and entropy gradients at one state, `J` is skew, `M` is symmetric positive
semidefinite, `J s = 0` and `M e = 0`. The velocity is `F = J e + M s`. -/

section Metriplectic
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] {n : Nat}

def Sym (n : Nat) (M : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → M i j = M j i
def Skew (n : Nat) (J : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → J i j = -J j i
def PSD (n : Nat) (M : Nat → Nat → K) : Prop := ∀ x, 0 ≤ dot n x (app n M x)

theorem sym_adjoint {M : Nat → Nat → K} (h : Sym n M) (x y : Nat → K) :
    dot n x (app n M y) = dot n y (app n M x) := by
  rw [adjoint, dot_comm]
  exact dot_congr (fun _ _ => rfl) fun i hi => sum_congr fun j hj => by simp only [h j i hj hi]

theorem skew_adjoint {J : Nat → Nat → K} (h : Skew n J) (x y : Nat → K) :
    dot n x (app n J y) = -dot n y (app n J x) := by
  rw [adjoint, dot_comm, show -dot n y (app n J x) = -1 * dot n (app n J x) y by
    rw [dot_comm n y]; grind, ← dot_smul, dot_comm]
  refine dot_congr (fun i hi => ?_) fun _ _ => rfl
  show sum n _ = -1 * sum n _
  rw [← sum_mul]; exact sum_congr fun j hj => by simp only [h j i hj hi]; grind

theorem skew_self {J : Nat → Nat → K} (h : Skew n J) (x : Nat → K) : dot n x (app n J x) = 0 := by
  have := skew_adjoint h x x; grind

/-- A positive semidefinite form vanishes only on its kernel. -/
theorem psd_kernel {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M) {x : Nat → K}
    (h : dot n x (app n M x) = 0) : Null n (app n M x) := by
  let y := app n M x
  let P := dot n y (app n M y)
  refine null_of_dot_self (x := y) (Classical.byContradiction fun ne => ?_)
  -- probe the form at `(P + 1) / |y|² x - y`
  have k := hp fun i => (P + 1) / dot n y y * x i + -1 * y i
  have c : dot n x (app n M y) = dot n y y := sym_adjoint hs x y
  have e : dot n (fun i => (P + 1) / dot n y y * x i + -1 * y i)
      (app n M fun i => (P + 1) / dot n y y * x i + -1 * y i) = -2 * (P + 1) + P := by
    have q : ∀ z : Nat → K, dot n z (app n M fun i => (P + 1) / dot n y y * x i + -1 * y i) =
        (P + 1) / dot n y y * dot n z y + -1 * dot n z (app n M y) := fun z => by
      rw [← dot_comb_right]; exact dot_congr (fun _ _ => rfl) fun i _ => app_comb n M _ _ x y i
    rw [dot_comb, q, q, c, h]
    show (P + 1) / dot n y y * ((P + 1) / dot n y y * 0 + -1 * dot n y y) +
      -1 * ((P + 1) / dot n y y * dot n y y + -1 * P) = _
    grind
  have hP : 0 ≤ P := hp y
  rw [e] at k; grind

def flow (n : Nat) (J M : Nat → Nat → K) (e s : Nat → K) : Nat → K := fun i => app n J e i + app n M s i

theorem dot_flow (J M : Nat → Nat → K) (e s z : Nat → K) :
    dot n (flow n J M e s) z = dot n (app n J e) z + dot n (app n M s) z := by
  have h := dot_comb n 1 1 (app n J e) (app n M s) z
  have g : dot n (flow n J M e s) z = dot n (fun i => 1 * app n J e i + 1 * app n M s i) z :=
    dot_congr (fun i _ => by show app n J e i + app n M s i = _; grind) fun _ _ => rfl
  rw [g, h]; grind

/-- The two operators, their gradients and their four structural laws. -/
structure MetriState (K : Type) where
  (J M : Nat → Nat → K)
  (e s : Nat → K)

def MetriState.Lawful (n : Nat) (x : MetriState K) : Prop :=
  Skew n x.J ∧ Sym n x.M ∧ PSD n x.M ∧ Null n (app n x.J x.s) ∧ Null n (app n x.M x.e)

def MetriState.vel (n : Nat) (x : MetriState K) : Nat → K := flow n x.J x.M x.e x.s

theorem energy_kept {x : MetriState K} (h : x.Lawful n) : dot n (x.vel n) x.e = 0 := by
  show dot n (flow n _ _ _ _) _ = 0
  rw [dot_flow, dot_comm, skew_self h.1, dot_comm n (app n x.M x.s), sym_adjoint h.2.1, dot_comm,
    dot_null h.2.2.2.2]
  grind

theorem production {x : MetriState K} (h : x.Lawful n) :
    dot n (x.vel n) x.s = dot n x.s (app n x.M x.s) := by
  have a : dot n (app n x.J x.e) x.s = 0 := by
    have b := skew_adjoint h.1 x.s x.e
    rw [dot_comm n x.e, dot_null h.2.2.2.1] at b
    rw [dot_comm, b]; grind
  show dot n (flow n _ _ _ _) _ = _
  rw [dot_flow, a, dot_comm]; grind

/-- Entropy production as a certificate. The skew part never appears in it. -/
def entropyCert (n : Nat) : UniversalCert K (MetriState K) where
  dom x := x.Lawful n
  margin x := dot n (x.vel n) x.s
  reserve := 0
  terms := 1
  scale _ := 1
  price _ _ := 1
  slack _ x := dot n x.s (app n x.M x.s)
  scale_pos _ _ := by grind
  price_nonneg _ _ _ _ := by grind
  slack_nonneg x h _ _ := h.2.2.1 x.s
  identity x h := by rw [sum_one, production h]; grind

/-- `F` is reached by some lawful pair at gradients `e, s`. -/
def Representable (n : Nat) (F e s : Nat → K) : Prop :=
  ∃ x : MetriState K, x.Lawful n ∧ x.e = e ∧ x.s = s ∧ ∀ i, i < n → F i = x.vel n i
/-- `e` is a multiple of `s`. -/
def Along (n : Nat) (e s : Nat → K) : Prop := ∃ c, ∀ i, i < n → e i = c * s i

theorem app_zero (x : Nat → K) (i : Nat) : app n (fun _ _ => (0 : K)) x i = 0 :=
  (sum_congr (g := fun _ => 0) fun j _ => Semiring.zero_mul (x j)).trans (sum_zero n)

theorem dot_zero_right (x : Nat → K) : dot n x (app n (fun _ _ => (0 : K)) x) = 0 := by
  rw [dot_comm, dot_null fun i _ => app_zero x i]

theorem app_rank_one (c : K) (F x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * F j)) x i = c * F i * dot n F x := by
  show sum n _ = _ * sum n _
  rw [← sum_mul]; exact sum_congr fun _ _ => by grind

theorem app_wedge (c : K) (F w x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * w j - w i * F j)) x i = c * (F i * dot n w x - w i * dot n F x) := by
  have h : app n (fun i j => c * (F i * w j - w i * F j)) x i =
      c * F i * dot n w x + -(c * w i) * dot n F x := by
    show sum n _ = _ * sum n _ + _ * sum n _
    rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun _ _ => by grind
  rw [h]; grind

/-- Exact reach: a velocity is representable iff it conserves energy and either produces entropy, or
rests, or is reversible while the energy gradient is not along the entropy gradient. -/
theorem representable_iff {F e s : Nat → K} :
    Representable n F e s ↔
      dot n F e = 0 ∧ (0 < dot n F s ∨ Null n F ∨ (dot n F s = 0 ∧ ¬Along n e s)) := by
  constructor
  · rintro ⟨x, hx, rfl, rfl, h⟩
    have a : dot n F x.e = 0 := by rw [dot_congr h fun _ _ => rfl]; exact energy_kept hx
    have b : dot n F x.s = dot n x.s (app n x.M x.s) := by
      rw [dot_congr h fun _ _ => rfl]; exact production hx
    refine ⟨a, ?_⟩
    have p := hx.2.2.1 x.s
    by_cases k : dot n x.s (app n x.M x.s) = 0
    · right
      have hk := psd_kernel hx.2.1 hx.2.2.1 k
      have hF : ∀ i, i < n → F i = app n x.J x.e i := fun i hi => by
        rw [h i hi]; show app n x.J x.e i + app n x.M x.s i = _; rw [hk i hi]; grind
      by_cases q : dot n F F = 0
      · exact .inl (null_of_dot_self q)
      · refine .inr ⟨b.trans k, fun ⟨c, hc⟩ => q (dot_null (fun i hi => ?_) F)⟩
        rw [hF i hi, app_congr x.J hc i, app_smul, hx.2.2.2.1 i hi]; grind
    · left; rw [b]; grind
  · rintro ⟨a, h | h | ⟨hs0, hns⟩⟩
    · have hc : (1 / dot n F s) * dot n F s = 1 := by grind
      have cp : 0 < 1 / dot n F s := by
        refine pos_of_mul_pos h ?_
        grind
      refine ⟨⟨fun _ _ => 0, fun i j => 1 / dot n F s * (F i * F j), e, s⟩,
        ⟨fun _ _ _ _ => by grind, fun i j _ _ => by simp only; grind, fun x => ?_, fun i _ => app_zero s i,
          fun i _ => ?_⟩, rfl, rfl, fun i _ => ?_⟩
      · have q : dot n x (app n (fun i j => 1 / dot n F s * (F i * F j)) x) =
            1 / dot n F s * (dot n F x * dot n F x) := by
          have r : dot n x (app n (fun i j => 1 / dot n F s * (F i * F j)) x) =
              dot n (fun i => (1 / dot n F s * dot n F x) * F i) x := by
            rw [dot_comm]; exact dot_congr (fun i _ => by rw [app_rank_one]; grind) fun _ _ => rfl
          rw [r, dot_smul]; grind
        simp only; rw [q]; exact mul_nonneg (by grind) (sq_nonneg _)
      · simp only; rw [app_rank_one, a]; grind
      · show F i = app n _ e i + app n _ s i
        simp only; rw [app_zero, app_rank_one]; grind
    · exact ⟨⟨fun _ _ => 0, fun _ _ => 0, e, s⟩, ⟨fun _ _ _ _ => by grind, fun _ _ _ _ => rfl,
        fun x => by simp only; rw [dot_zero_right]; exact Std.le_refl _, fun i _ => app_zero s i,
        fun i _ => app_zero e i⟩, rfl, rfl, fun i hi => by
          show F i = app n _ e i + app n _ s i
          simp only; rw [h i hi, app_zero, app_zero]; grind⟩
    · -- remove the part of `e` along `s`
      let k := dot n e s / dot n s s
      let w : Nat → K := fun i => 1 * e i + -k * s i
      have hks : dot n e s = k * dot n s s := by
        by_cases q : dot n s s = 0
        · rw [q, dot_comm, dot_null (null_of_dot_self q)]; grind
        · show _ = dot n e s / dot n s s * dot n s s; grind
      have hws : dot n w s = 0 := by
        show dot n (fun i => 1 * e i + -k * s i) s = 0
        rw [dot_comb, hks]; grind
      have hwe : dot n w e = dot n w w := by
        have : dot n w w = 1 * dot n w e + -k * dot n w s := dot_comb_right n 1 (-k) e s w
        rw [this, hws]; grind
      have hw : dot n w w ≠ 0 := fun q => hns ⟨k, fun i hi => by
        have : 1 * e i + -k * s i = 0 := null_of_dot_self q i hi
        grind⟩
      refine ⟨⟨fun i j => 1 / dot n w w * (F i * w j - w i * F j), fun _ _ => 0, e, s⟩,
        ⟨fun i j _ _ => by simp only; grind, fun _ _ _ _ => rfl,
          fun x => by simp only; rw [dot_zero_right]; exact Std.le_refl _, fun i _ => ?_,
          fun i _ => app_zero e i⟩, rfl, rfl, fun i _ => ?_⟩
      · simp only; rw [app_wedge, hws, hs0]; grind
      · show F i = app n _ e i + app n _ s i
        simp only; rw [app_zero, app_wedge, hwe, a]; grind

/-- What a scalar certificate sees at one state: energy kept and entropy not decreasing. -/
def ScalarSafe (n : Nat) (F e s : Nat → K) : Prop := dot n F e = 0 ∧ 0 ≤ dot n F s

/-- Every metriplectic velocity is scalar safe. -/
theorem representable_scalarSafe {F e s : Nat → K} (h : Representable n F e s) : ScalarSafe n F e s := by
  obtain ⟨a, b⟩ := representable_iff.1 h
  refine ⟨a, ?_⟩
  rcases b with b | b | b
  · grind
  · rw [dot_null b]; exact Std.le_refl _
  · rw [b.1]; exact Std.le_refl _

/-- The exact separation. Scalar safe but unreachable means moving, producing nothing, with the energy
gradient along the entropy gradient. -/
theorem scalar_gap_iff {F e s : Nat → K} :
    (ScalarSafe n F e s ∧ ¬Representable n F e s) ↔
      dot n F e = 0 ∧ dot n F s = 0 ∧ ¬Null n F ∧ Along n e s := by
  rw [representable_iff]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    have z : dot n F s = 0 := Classical.byContradiction fun q => h ⟨a, .inl (by grind)⟩
    exact ⟨a, z, fun q => h ⟨a, .inr (.inl q)⟩, Classical.byContradiction fun q => h ⟨a, .inr (.inr ⟨z, q⟩)⟩⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨a, by rw [b]; exact Std.le_refl _⟩, ?_⟩
    rintro ⟨_, h | h | h⟩
    · rw [b] at h; grind
    · exact c h
    · exact h.2 d

/-- The gap is inhabited, so the metriplectic certificate is strictly stronger than the scalar one. -/
theorem scalar_gap_inhabited :
    ∃ F e s : Nat → K, ScalarSafe 2 F e s ∧ ¬Representable 2 F e s := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun i => if i = 0 then 1 else 0,
    fun i => if i = 0 then 1 else 0, scalar_gap_iff.2 ⟨?_, ?_, fun h => ?_, 1, fun i _ => by grind⟩⟩
  · show (((0 : K) + _) + _) = 0; simp; grind
  · show (((0 : K) + _) + _) = 0; simp; grind
  · have := h 1 (by omega); simp at this; grind

/-- A certificate whose states also carry a lawful realisation of their velocity. -/
structure MetriplecticCert (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] (X : Type) (n : Nat) extends UniversalCert K X where
  (vel e s : X → Nat → K)
  margin_eq : ∀ x, dom x → margin x = dot n (vel x) (s x)
  realised : ∀ x, dom x → Representable n (vel x) (e x) (s x)

/-- The structure `F = J e + M s` itself, for every lawful pair. -/
def genericCert (n : Nat) : MetriplecticCert K (MetriState K) n where
  toUniversalCert := entropyCert n
  vel := MetriState.vel n
  e := MetriState.e
  s := MetriState.s
  margin_eq _ _ := rfl
  realised x h := ⟨x, h, rfl, rfl, fun _ _ => rfl⟩

/-- Extra skew coupling that respects the entropy leaves every margin unchanged, whatever its size. -/
theorem reversible_coupling_free {x : MetriState K} (h : x.Lawful n) {J' : Nat → Nat → K}
    (hJ : Skew n J') (hs : Null n (app n J' x.s)) :
    let y : MetriState K := ⟨fun i j => x.J i j + J' i j, x.M, x.e, x.s⟩
    y.Lawful n ∧ dot n (y.vel n) y.s = dot n (x.vel n) x.s := by
  intro y
  have ly : y.Lawful n := by
    refine ⟨fun i j hi hj => ?_, h.2.1, h.2.2.1, fun i hi => ?_, h.2.2.2.2⟩
    · show x.J i j + J' i j = -(x.J j i + J' j i)
      rw [h.1 i j hi hj, hJ i j hi hj]; grind
    · have q : app n (fun i j => x.J i j + J' i j) x.s i = app n x.J x.s i + app n J' x.s i := by
        show sum n _ = sum n _ + sum n _
        rw [← sum_add]; exact sum_congr fun _ _ => by grind
      show app n (fun i j => x.J i j + J' i j) x.s i = 0
      rw [q, h.2.2.2.1 i hi, hs i hi]; grind
  exact ⟨ly, by rw [production ly, production h]⟩

/-! ### Damped oscillator with its heat bath, an explicit witness -/

def vec3 (a b c : K) : Nat → K
  | 0 => a | 1 => b | 2 => c | _ => 0
def oscJ : Nat → Nat → K
  | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
def oscM (γ p : K) : Nat → Nat → K
  | 1, 1 => γ | 1, 2 => -(γ * p) | 2, 1 => -(γ * p) | 2, 2 => γ * p * p | _, _ => 0
def oscState (γ q p : K) : MetriState K := ⟨oscJ, oscM γ p, vec3 q p 1, vec3 0 0 1⟩

theorem forall_lt_three₂ {P : Nat → Nat → Prop} (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j, i < 3 → j < 3 → P i j := fun i j hi hj =>
  forall_lt_three (P := fun i => ∀ j, j < 3 → P i j) (forall_lt_three h00 h01 h02)
    (forall_lt_three h10 h11 h12) (forall_lt_three h20 h21 h22) i hi j hj

theorem oscillator_lawful {γ : K} (hγ : 0 ≤ γ) (q p : K) :
    (oscState γ q p).Lawful 3 ∧
      (∀ i, i < 3 → (oscState γ q p).vel 3 i = vec3 p (-q - γ * p) (γ * p * p) i) ∧
      dot 3 ((oscState γ q p).vel 3) (oscState γ q p).s = γ * (p * p) := by
  have law : (oscState γ q p).Lawful 3 := by
    refine ⟨?_, ?_, fun x => ?_, ?_, ?_⟩
    · apply forall_lt_three₂ <;> simp only [oscState, oscJ] <;> grind
    · apply forall_lt_three₂ <;> simp only [oscState, oscM]
    · have e : dot 3 x (app 3 (oscState γ q p).M x) = γ * ((x 1 - p * x 2) * (x 1 - p * x 2)) := by
        simp only [dot, app, sum_three, oscState, oscM]; grind
      rw [e]; exact mul_nonneg hγ (sq_nonneg _)
    · apply forall_lt_three <;> simp only [app, sum_three, oscState, oscJ, vec3] <;> grind
    · apply forall_lt_three <;> simp only [app, sum_three, oscState, oscM, vec3] <;> grind
  refine ⟨law, ?_, ?_⟩
  · apply forall_lt_three <;>
      simp only [MetriState.vel, flow, app, sum_three, oscState, oscJ, oscM, vec3] <;> grind
  · rw [production law]; simp only [dot, app, sum_three, oscState, oscM, vec3]; grind

theorem entropyCert_sharp : (entropyCert (K := K) 3).Sharp :=
  ⟨oscState 1 1 0, (oscillator_lawful (by grind) 1 0).1, by
    show dot 3 _ _ = 0; rw [(oscillator_lawful (by grind) 1 0).2.2]; grind⟩
end Metriplectic

/-! ## 4. Metatheorem A: composition under a shared budget

Subsystem `i` keeps the margin `ρ i - L i * c i` when it absorbs the share `c i` of a budget `B`.
The best common margin over all splits is `T = (Σ ρ/L - B) / Σ 1/L`. -/

section Composition
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem inv_pos {a : K} (h : 0 < a) : 0 < 1 / a := pos_of_mul_pos h (by grind)

/-- The transferred margin of `n` subsystems. -/
def transfer (n : Nat) (ρ L : Nat → K) (B : K) : K :=
  (sum n (fun i => ρ i / L i) - B) / sum n fun i => 1 / L i

/-- The split that equalises all margins. -/
def balancedShare (n : Nat) (ρ L : Nat → K) (B : K) (i : Nat) : K := (ρ i - transfer n ρ L B) / L i

theorem conductance_pos {n : Nat} {L : Nat → K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i) :
    0 < sum n fun i => 1 / L i :=
  sum_pos (fun i hi => by have := inv_pos (hL i hi); grind) hn (inv_pos (hL 0 hn))

/-- The price-weighted excess over `T` is exactly zero for every split of the budget. -/
theorem split_identity {n : Nat} {ρ L c : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hc : sum n c = B) :
    sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) = 0 := by
  have p := conductance_pos hn hL
  have a : sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) =
      sum n (fun i => ρ i / L i) + -1 * sum n c + -transfer n ρ L B * sum n (fun i => 1 / L i) := by
    rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
    exact sum_congr fun i hi => by have := hL i hi; grind
  rw [a, hc]
  have : transfer n ρ L B * sum n (fun i => 1 / L i) = sum n (fun i => ρ i / L i) - B := by
    show (sum n (fun i => ρ i / L i) - B) / _ * _ = _; grind
  grind

theorem balanced_total {n : Nat} {ρ L : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i) :
    sum n (balancedShare n ρ L B) = B := by
  have p := conductance_pos hn hL
  have a : sum n (balancedShare n ρ L B) =
      sum n (fun i => ρ i / L i) + -transfer n ρ L B * sum n (fun i => 1 / L i) := by
    rw [← sum_mul, ← sum_add]
    exact sum_congr fun i hi => by have := hL i hi; simp only [balancedShare]; grind
  have : transfer n ρ L B * sum n (fun i => 1 / L i) = sum n (fun i => ρ i / L i) - B := by
    show (sum n (fun i => ρ i / L i) - B) / _ * _ = _; grind
  rw [a]; grind

/-- **Margin transfer.** A common margin `t` can be guaranteed by some nonnegative split of the budget
iff `t ≤ T`. The hypothesis says the budget is large enough for every share to be nonnegative. -/
theorem margin_transfer {n : Nat} {ρ L : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hT : ∀ i, i < n → transfer n ρ L B ≤ ρ i) (t : K) :
    (∃ c : Nat → K, (∀ i, i < n → 0 ≤ c i) ∧ sum n c = B ∧ ∀ i, i < n → t ≤ ρ i - L i * c i) ↔
      t ≤ transfer n ρ L B := by
  constructor
  · rintro ⟨c, _, hc, h⟩
    refine Classical.byContradiction fun q => ?_
    have z := split_identity (ρ := ρ) hn hL hc
    have : 0 < sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) :=
      sum_pos (fun i hi => mul_nonneg (by have := inv_pos (hL i hi); grind) (by have := h i hi; grind))
        hn (mul_pos (inv_pos (hL 0 hn)) (by have := h 0 hn; grind))
    rw [z] at this; grind
  · intro h
    refine ⟨balancedShare n ρ L B, fun i hi => ?_, balanced_total hn hL, fun i hi => ?_⟩
    · have a := inv_pos (hL i hi)
      have b := mul_nonneg (show 0 ≤ 1 / L i by grind) (show 0 ≤ ρ i - transfer n ρ L B by have := hT i hi; grind)
      simp only [balancedShare]; grind
    · have := hL i hi
      have e : ρ i - L i * balancedShare n ρ L B i = transfer n ρ L B := by
        simp only [balancedShare]; grind
      rw [e]; exact h

/-- The balanced split is the only one that attains `T`. -/
theorem balanced_unique {n : Nat} {ρ L c : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hc : sum n c = B) (h : ∀ i, i < n → transfer n ρ L B ≤ ρ i - L i * c i) :
    ∀ i, i < n → c i = balancedShare n ρ L B i := fun i hi => by
  have z := sum_eq_zero (fun i hi => mul_nonneg (show 0 ≤ 1 / L i by have := inv_pos (hL i hi); grind)
    (show 0 ≤ ρ i - L i * c i - transfer n ρ L B by have := h i hi; grind)) (split_identity hn hL hc) i hi
  have := hL i hi
  have : ρ i - L i * c i - transfer n ρ L B = 0 := by grind
  simp only [balancedShare]; grind

/-- Two subsystems: the margin lost to the budget is the parallel sum of the two sensitivities. -/
theorem transfer_two (ρ L : Nat → K) (B : K) (h0 : 0 < L 0) (h1 : 0 < L 1) :
    transfer 2 ρ L B = (L 1 * ρ 0 + L 0 * ρ 1) / (L 0 + L 1) - L 0 * L 1 / (L 0 + L 1) * B := by
  have a : L 0 + L 1 ≠ 0 := by grind
  have b : 1 / L 0 + 1 / L 1 ≠ 0 := by have := inv_pos h0; have := inv_pos h1; grind
  have q : (1 / L 0 + 1 / L 1) * (L 0 * L 1) = L 0 + L 1 := by grind
  simp only [transfer, sum_two]; grind

/-- If the split is chosen against us, each side must survive the whole budget alone. -/
theorem uncoordinated_iff {ρ₁ ρ₂ L₁ L₂ B t : K} (h1 : 0 < L₁) (h2 : 0 < L₂) (hB : 0 ≤ B) :
    (∀ c, 0 ≤ c → c ≤ B → t ≤ ρ₁ - L₁ * c ∧ t ≤ ρ₂ - L₂ * (B - c)) ↔
      t ≤ ρ₁ - L₁ * B ∧ t ≤ ρ₂ - L₂ * B := by
  constructor
  · intro h
    have a := (h B hB (Std.le_refl _)).1
    have b := (h 0 (Std.le_refl _) hB).2
    grind
  · intro h c hc hcB
    have a := mul_nonneg (show 0 ≤ L₁ by grind) (show 0 ≤ B - c by grind)
    have b := mul_nonneg (show 0 ≤ L₂ by grind) hc
    grind

/-- **Composition.** Two certificates and a shared budget give a certificate for every pair of states
and every split. Its reserve is the transferred margin, with the same terms, rescaled. -/
def compose {X Y : Type} (C : UniversalCert K X) (D : UniversalCert K Y) (L₁ L₂ B : K)
    (h1 : 0 < L₁) (h2 : 0 < L₂) : UniversalCert K (X × Y × K) where
  dom s := C.dom s.1 ∧ D.dom s.2.1
  margin s := (L₂ * (C.margin s.1 - L₁ * s.2.2) + L₁ * (D.margin s.2.1 - L₂ * (B - s.2.2))) / (L₁ + L₂)
  reserve := (L₂ * C.reserve + L₁ * D.reserve) / (L₁ + L₂) - L₁ * L₂ / (L₁ + L₂) * B
  terms := C.terms + D.terms
  scale s := (L₁ + L₂) * (C.scale s.1 * D.scale s.2.1)
  price j s := if j < C.terms then L₂ * D.scale s.2.1 * C.price j s.1
    else L₁ * C.scale s.1 * D.price (j - C.terms) s.2.1
  slack j s := if j < C.terms then C.slack j s.1 else D.slack (j - C.terms) s.2.1
  scale_pos s h := mul_pos (by grind) (mul_pos (C.scale_pos _ h.1) (D.scale_pos _ h.2))
  price_nonneg s h j hj := by
    have a := C.scale_pos _ h.1
    have b := D.scale_pos _ h.2
    by_cases k : j < C.terms
    · simp only [k, ite_true]
      exact mul_nonneg (mul_nonneg (by grind) (by grind)) (C.price_nonneg _ h.1 j k)
    · simp only [k, ite_false]
      exact mul_nonneg (mul_nonneg (by grind) (by grind)) (D.price_nonneg _ h.2 _ (by omega))
  slack_nonneg s h j hj := by
    by_cases k : j < C.terms
    · simp only [k, ite_true]; exact C.slack_nonneg _ h.1 j k
    · simp only [k, ite_false]; exact D.slack_nonneg _ h.2 _ (by omega)
  identity s h := by
    have q : L₁ + L₂ ≠ 0 := by grind
    have a := C.identity _ h.1
    have b := D.identity _ h.2
    have e1 : sum C.terms (fun j => (if j < C.terms then L₂ * D.scale s.2.1 * C.price j s.1
          else L₁ * C.scale s.1 * D.price (j - C.terms) s.2.1) *
          (if j < C.terms then C.slack j s.1 else D.slack (j - C.terms) s.2.1)) =
        L₂ * D.scale s.2.1 * sum C.terms fun j => C.price j s.1 * C.slack j s.1 := by
      rw [← sum_mul]; exact sum_congr fun j hj => by simp only [hj, ite_true]; grind
    have e2 : sum D.terms (fun j => (if C.terms + j < C.terms then
          L₂ * D.scale s.2.1 * C.price (C.terms + j) s.1
          else L₁ * C.scale s.1 * D.price (C.terms + j - C.terms) s.2.1) *
          (if C.terms + j < C.terms then C.slack (C.terms + j) s.1
          else D.slack (C.terms + j - C.terms) s.2.1)) =
        L₁ * C.scale s.1 * sum D.terms fun j => D.price j s.2.1 * D.slack j s.2.1 := by
      rw [← sum_mul]; refine sum_congr fun j _ => ?_
      have k : ¬ C.terms + j < C.terms := by omega
      simp only [k, ite_false, Nat.add_sub_cancel_left]; grind
    rw [sum_append, e1, e2, ← a, ← b]; grind

/-- Sharp parts make a sharp whole: composition hides no slack. -/
theorem compose_sharp {X Y : Type} {C : UniversalCert K X} {D : UniversalCert K Y} (hC : C.Sharp)
    (hD : D.Sharp) {L₁ L₂ : K} (B : K) (h1 : 0 < L₁) (h2 : 0 < L₂) :
    (compose C D L₁ L₂ B h1 h2).Sharp := by
  obtain ⟨x, hx, ex⟩ := hC
  obtain ⟨y, hy, ey⟩ := hD
  refine ⟨(x, y, 0), ⟨hx, hy⟩, ?_⟩
  have q : L₁ + L₂ ≠ 0 := by grind
  show (L₂ * (C.margin x - L₁ * 0) + L₁ * (D.margin y - L₂ * (B - 0))) / (L₁ + L₂) =
    (L₂ * C.reserve + L₁ * D.reserve) / (L₁ + L₂) - L₁ * L₂ / (L₁ + L₂) * B
  rw [ex, ey]; grind
end Composition

/-! ## 5. Metatheorem B: the positive circuit

A single multiplier `l` assigns the value `q l i` to state `i`. A positive circuit is a nonzero
nonnegative weighting of the states under which every admissible multiplier averages to zero. -/

section Obstruction
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- `w` is a positive circuit for the multiplier family `q` on `m` states. -/
def Circuit {Λ : Type} (q : Λ → Nat → K) (m : Nat) (w : Nat → K) : Prop :=
  (∀ i, i < m → 0 ≤ w i) ∧ (∃ i, i < m ∧ 0 < w i) ∧ ∀ l, sum m (fun i => w i * q l i) = 0

/-- Lifting, equality form: a multiplier with one sign on the circuit vanishes on its support. -/
theorem circuit_vanishes {Λ : Type} {q : Λ → Nat → K} {m : Nat} {w : Nat → K} (h : Circuit q m w)
    {l : Λ} (hl : ∀ i, i < m → 0 ≤ q l i) : ∀ i, i < m → 0 < w i → q l i = 0 := fun i hi hw => by
  have z : w i * q l i = 0 := sum_eq_zero (fun i hi => mul_nonneg (h.1 i hi) (hl i hi)) (h.2.2 l) i hi
  rcases mul_eq_zero z with k | k <;> grind

/-- Lifting, strict form: no multiplier is positive on every state of a circuit. -/
theorem circuit_blocks {Λ : Type} {q : Λ → Nat → K} {m : Nat} {w : Nat → K} (h : Circuit q m w) :
    ¬∃ l, ∀ i, i < m → 0 < q l i := fun ⟨l, hl⟩ => by
  obtain ⟨i, hi, hw⟩ := h.2.1
  have a : q l i = 0 := circuit_vanishes h (l := l) (fun i hi => by have := hl i hi; grind) i hi hw
  have := hl i hi; grind

theorem half_root {a b ε : K} (ha : 0 < a) (hb : b < 0) (q : a + ε * b ≤ 0) :
    0 < a / (-2 * b) ∧ a / (-2 * b) ≤ ε ∧ 0 < a + a / (-2 * b) * b := by
  have c : 0 < -2 * b := by grind
  have e : -2 * b * (a / (-2 * b)) = a := by grind
  generalize a / (-2 * b) = x at e ⊢
  exact ⟨pos_of_mul_pos c (by rw [e]; exact ha), by
    have := nonneg_of_mul_nonneg (b := ε - x) c (by grind); grind, by grind⟩

/-- A finite family of strict inequalities survives a small enough perturbation. -/
theorem small_step (a b : Nat → K) : ∀ m : Nat, (∀ i, i < m → 0 < a i) →
    ∃ ε : K, 0 < ε ∧ ∀ i, i < m → 0 < a i + ε * b i
  | 0, _ => ⟨1, by grind, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨ε, he, k⟩ := small_step a b m fun i hi => h i (Nat.lt_succ_of_lt hi)
    have am := h m (Nat.lt_succ_self m)
    -- any smaller positive step also works for the earlier indices
    have shrink : ∀ δ, 0 < δ → δ ≤ ε → ∀ i, i < m → 0 < a i + δ * b i := fun δ hδ hle i hi => by
      have ai := h i (Nat.lt_succ_of_lt hi)
      have ki := k i hi
      rcases Std.le_total (a := 0) (b := b i) with q | q
      · have := mul_nonneg (show 0 ≤ δ by grind) q; grind
      · have := mul_nonneg (show 0 ≤ ε - δ by grind) (show 0 ≤ -b i by grind); grind
    by_cases q : 0 < a m + ε * b m
    · exact ⟨ε, he, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · exact k i r
        · rw [r]; exact q⟩
    · have hb : b m < 0 := by
        refine Classical.byContradiction fun r => q ?_
        have := mul_nonneg (show 0 ≤ ε by grind) (show 0 ≤ b m by grind); grind
      obtain ⟨pos, le, last⟩ := half_root (ε := ε) am hb (by grind)
      refine ⟨_, pos, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
      · exact shrink _ pos le i r
      · rw [r]; exact last

theorem dot_add_smul (n : Nat) (x y z : Nat → K) (c : K) :
    dot n x (fun k => y k + c * z k) = dot n x y + c * dot n x z := by
  have h := dot_comb_right n 1 c y z x
  rw [show dot n x (fun k => y k + c * z k) = dot n x (fun i => 1 * y i + c * z i) from
    dot_congr (fun _ _ => rfl) fun i _ => by grind, h]; grind

/-- One of the two alternatives always holds, by elimination of the last vector. -/
theorem alternative (n : Nat) : ∀ (m : Nat) (v : Nat → Nat → K),
    (∃ l : Nat → K, ∀ i, i < m → 0 < dot n l (v i)) ∨
      ∃ w, Circuit (fun l i => dot n l (v i)) m w
  | 0, _ => .inl ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, v => by
    rcases alternative n m v with ⟨l, hl⟩ | ⟨w, h1, ⟨i, hi, hw⟩, h3⟩
    rotate_left
    · refine .inr ⟨fun i => if i < m then w i else 0, fun j hj => ?_,
        ⟨i, Nat.lt_succ_of_lt hi, by simp only [hi, ite_true]; exact hw⟩, fun l => ?_⟩
      · by_cases k : j < m
        · simp only [k, ite_true]; exact h1 j k
        · simp only [k, ite_false]; exact Std.le_refl _
      · have a := h3 l
        have b : sum m (fun i => (if i < m then w i else 0) * dot n l (v i)) = 0 := by
          rw [← a]; exact sum_congr fun j hj => by simp only [hj, ite_true]
        show sum m _ + _ = 0
        rw [b]; simp only [Nat.lt_irrefl, ite_false]; grind
    · by_cases zero : dot n (v m) (v m) = 0
      · -- the last vector is zero, a circuit by itself
        refine .inr ⟨fun i => if i = m then 1 else 0, fun j _ => by simp only; split <;> grind,
          ⟨m, Nat.lt_succ_self m, by simp only [ite_true]; grind⟩, fun l => ?_⟩
        have a : dot n l (v m) = 0 := by rw [dot_comm, dot_null (null_of_dot_self zero)]
        have b : sum m (fun i => (if i = m then (1 : K) else 0) * dot n l (v i)) = 0 := by
          refine (sum_congr (g := fun _ => 0) fun j hj => ?_).trans (sum_zero m)
          have : j ≠ m := by omega
          simp only [this, ite_false]; exact Semiring.zero_mul _
        show sum m _ + _ = 0
        rw [b]; simp only [ite_true, a]; grind
      have npos : 0 < dot n (v m) (v m) := by have := dot_self_nonneg n (v m); grind
      by_cases hm : 0 < dot n l (v m)
      · exact .inl ⟨l, fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
          · exact hl i r
          · rw [r]; exact hm⟩
      by_cases hz : dot n l (v m) = 0
      · -- tilt `l` a little towards the last vector
        obtain ⟨ε, he, k⟩ := small_step (fun i => dot n l (v i)) (fun i => dot n (v m) (v i)) m hl
        refine .inl ⟨fun j => l j + ε * v m j, fun i hi => ?_⟩
        rw [dot_comm, dot_add_smul, dot_comm n (v i), dot_comm n (v i)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · exact k i r
        · rw [r, hz]; have := mul_pos he npos; grind
      -- `l` is negative on the last vector: slide the others along it into the kernel of `l`
      have hneg : dot n l (v m) < 0 := by grind
      let c : Nat → K := fun i => dot n l (v i) / -dot n l (v m)
      have hc : ∀ i, i < m → 0 < c i := fun i hi =>
        pos_of_mul_pos (show 0 < -dot n l (v m) by grind) (by
          show 0 < -dot n l (v m) * (dot n l (v i) / -dot n l (v m)); have := hl i hi; grind)
      have slide : ∀ (g : Nat → K) (i : Nat),
          dot n g (fun k => v i k + c i * v m k) = dot n g (v i) + c i * dot n g (v m) :=
        fun g i => dot_add_smul n g (v i) (v m) (c i)
      rcases alternative n m fun i k => v i k + c i * v m k with ⟨g, hg⟩ | ⟨w, h1, ⟨i, hi, hw⟩, h3⟩
      · -- correct `g` to vanish on the last vector, then tilt against `l`
        let t := dot n g (v m) / dot n l (v m)
        have val : ∀ i, i < m → 0 < dot n g (v i) + -t * dot n l (v i) := fun i hi => by
          have a := hg i hi
          simp only [slide] at a
          have b : c i * dot n g (v m) = -t * dot n l (v i) := by
            show dot n l (v i) / -dot n l (v m) * _ = -(dot n g (v m) / dot n l (v m)) * _; grind
          rw [b] at a; exact a
        obtain ⟨ε, he, k⟩ := small_step (fun i => dot n g (v i) + -t * dot n l (v i))
          (fun i => -dot n l (v i)) m val
        refine .inl ⟨fun j => g j + (-t - ε) * l j, fun i hi => ?_⟩
        rw [dot_comm, dot_add_smul, dot_comm n (v i), dot_comm n (v i)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · have := k i r; grind
        · rw [r]
          have a : t * dot n l (v m) = dot n g (v m) := by
            show dot n g (v m) / dot n l (v m) * _ = _; grind
          have b := mul_pos he (show 0 < -dot n l (v m) by grind)
          grind
      · -- a circuit of the slid vectors closes with the last one
        refine .inr ⟨fun i => if i < m then w i else sum m fun i => w i * c i, fun j hj => ?_,
          ⟨i, Nat.lt_succ_of_lt hi, by simp only [hi, ite_true]; exact hw⟩, fun g => ?_⟩
        · by_cases k : j < m
          · simp only [k, ite_true]; exact h1 j k
          · simp only [k, ite_false]
            exact sum_nonneg fun i hi => mul_nonneg (h1 i hi) (by have := hc i hi; grind)
        · have a := h3 g
          have b : sum m (fun i => w i * dot n g (fun k => v i k + c i * v m k)) =
              sum m (fun i => w i * dot n g (v i)) + dot n g (v m) * sum m fun i => w i * c i := by
            rw [← sum_mul, ← sum_add]; exact sum_congr fun i _ => by rw [slide]; grind
          have d : sum m (fun i => (if i < m then w i else sum m fun i => w i * c i) * dot n g (v i)) =
              sum m (fun i => w i * dot n g (v i)) :=
            sum_congr fun j hj => by simp only [hj, ite_true]
          show sum m _ + _ = 0
          rw [d]; simp only [Nat.lt_irrefl, ite_false]
          simp only at a; rw [b] at a; grind

/-- **Exact obstruction.** On finitely many states with `n` features, one strict linear multiplier
exists iff there is no positive circuit. -/
theorem obstruction_iff (n m : Nat) (v : Nat → Nat → K) :
    (∃ l : Nat → K, ∀ i, i < m → 0 < dot n l (v i)) ↔
      ¬∃ w, Circuit (fun l i => dot n l (v i)) m w :=
  ⟨fun h ⟨_, c⟩ => circuit_blocks c h, fun h => (alternative n m v).resolve_right h⟩

/-- Coordinates of a state among `n` named states. -/
def unit (a k : Nat) : K := if k = a then 1 else 0

theorem dot_unit {n a : Nat} (h : a < n) (V : Nat → K) : dot n V (unit a) = V a := by
  have : ∀ m, (a < m → dot m V (unit a) = V a) ∧ (m ≤ a → dot m V (unit a) = 0) := by
    intro m
    induction m with
    | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ m ih =>
      constructor
      · intro q
        show dot m V (unit a) + V m * (if m = a then 1 else 0) = V a
        by_cases e : m = a
        · rw [ih.2 (by omega)]; simp only [e, ite_true]; grind
        · rw [ih.1 (by omega)]; simp only [e, ite_false]; grind
      · intro q
        show dot m V (unit a) + V m * (if m = a then 1 else 0) = 0
        have e : m ≠ a := by omega
        rw [ih.2 (by omega)]; simp only [e, ite_false]; grind
  exact (this n).1 h

/-- The same statement for arbitrary functions on `n` states: a strictly increasing state function for
the moves `src i → dst i` exists iff no nonzero nonnegative circulation uses them. -/
theorem state_barrier_iff (n m : Nat) (src dst : Nat → Nat) (hs : ∀ i, i < m → src i < n)
    (hd : ∀ i, i < m → dst i < n) :
    (∃ V : Nat → K, ∀ i, i < m → V (src i) < V (dst i)) ↔
      ¬∃ w : Nat → K, Circuit (fun (V : Nat → K) i => V (dst i) - V (src i)) m w := by
  have val : ∀ (V : Nat → K) i, i < m →
      dot n V (fun k => unit (dst i) k + -1 * unit (src i) k) = V (dst i) - V (src i) := fun V i hi => by
    rw [dot_add_smul, dot_unit (hd i hi), dot_unit (hs i hi)]; grind
  have h := obstruction_iff (K := K) n m fun i k => unit (dst i) k + -1 * unit (src i) k
  constructor
  · rintro ⟨V, hV⟩ ⟨w, c⟩
    exact circuit_blocks c ⟨V, fun i hi => by have := hV i hi; grind⟩
  · intro k
    obtain ⟨V, hV⟩ := h.2 fun ⟨w, c1, c2, c3⟩ => k ⟨w, c1, c2, fun V => by
      rw [← c3 V]; exact sum_congr fun i hi => by simp only [val V i hi]⟩
    exact ⟨V, fun i hi => by have := hV i hi; rw [val V i hi] at this; grind⟩

/-! ### The three regimes as circuits -/

/-- Any two opposite signs form a circuit, weighted by each other's size. -/
theorem sign_change_circuit {a b : K} (ha : 0 < a) (hb : b < 0) :
    Circuit (fun (l : K) i => l * pick3 a b 0 i) 2 (pick3 (-b) a 0) := by
  refine ⟨forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind),
    ⟨1, by omega, by simp only [pick3]; exact ha⟩, fun l => ?_⟩
  rw [sum_two]; simp only [pick3]; grind

/-- Battery: the advantage of pulsing changes sign between the two electrolytes, so no fixed sign
rule covers both. -/
theorem battery_circuit : Circuit (fun (l : K) i =>
    l * pick3 (3 - pulseRule argyroditePulse) (3 - pulseRule garnetPulse) 0 i) 2
    (pick3 (-(3 - pulseRule garnetPulse)) (3 - pulseRule argyroditePulse) 0) := by
  have h := pulse_sides (K := K)
  exact sign_change_circuit (by grind) (by grind)

/-- Divertor, field line: the front requirement rises to the X-point and falls beyond it. -/
theorem divertor_fold_circuit : Circuit (fun (l : K) i =>
    l * pick3 (legRequirement7 1 - legRequirement7 0) (upperRequirement7 (1 / 2) - upperRequirement7 0) 0 i) 2
    (pick3 (-(upperRequirement7 (1 / 2) - upperRequirement7 0)) (legRequirement7 1 - legRequirement7 0) 0) := by
  have h := requirement_turns (K := K)
  exact sign_change_circuit (by grind) (by grind)

/-- Divertor, composition: a blend, and each parent with its sign reversed, close a circuit. Features
are the capacities at the two ends of the window, a multiplier `(1, -ρ)` tests the ratio `ρ`. -/
def blendFeatures (x : BlendState K) (i : Nat) : Nat → K :=
  pick3 (pick3 (x.w * x.A + (1 - x.w) * x.B) (-x.A) (-x.B) i)
    (pick3 (x.w * x.A' + (1 - x.w) * x.B') (-x.A') (-x.B') i) 0

theorem blend_circuit (x : BlendState K) (h0 : 0 ≤ x.w) (h1 : x.w ≤ 1) :
    Circuit (fun l i => dot 2 l (blendFeatures x i)) 3 (pick3 1 x.w (1 - x.w)) := by
  refine ⟨forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind), ⟨0, by omega, by simp only [pick3]; grind⟩, fun l => ?_⟩
  rw [sum_three]; simp only [dot, sum_two, blendFeatures, pick3]; grind

/-- No blend beats a ratio that both parents respect. -/
theorem no_blend_beats_parents (x : BlendState K) (h0 : 0 ≤ x.w) (h1 : x.w ≤ 1)
    (hA : x.A ≤ x.ρ * x.A') (hB : x.B ≤ x.ρ * x.B') :
    x.w * x.A + (1 - x.w) * x.B ≤ x.ρ * (x.w * x.A' + (1 - x.w) * x.B') := by
  refine Classical.byContradiction fun q => ?_
  have v := circuit_vanishes (blend_circuit x h0 h1) (l := pick3 1 (-x.ρ) 0)
    (forall_lt_three (by simp only [dot, sum_two, blendFeatures, pick3]; grind)
      (by simp only [dot, sum_two, blendFeatures, pick3]; grind)
      (by simp only [dot, sum_two, blendFeatures, pick3]; grind)) 0 (by omega) (by simp only [pick3]; grind)
  simp only [dot, sum_two, blendFeatures, pick3] at v; grind

/-- Rotation: if `A` maps the plane of `x` and `A x` with `A (A x) = -ω x`, the states `x` and `A x`
with weights `ω` and 1 close a circuit for every symmetric quadratic storage `H`. -/
theorem rotation_circuit {n : Nat} {A : Nat → Nat → K} {x : Nat → K} {ω : K} (hω : 0 < ω)
    (h : ∀ i, i < n → app n A (app n A x) i = -ω * x i) :
    Circuit (fun (H : { H : Nat → Nat → K // Sym n H }) i =>
      -dot n (app n H.1 (pick3 x (app n A x) x i)) (app n A (pick3 x (app n A x) x i))) 2 (pick3 ω 1 0) := by
  refine ⟨forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind),
    ⟨0, by omega, by simp only [pick3]; exact hω⟩, fun H => ?_⟩
  have a : dot n (app n H.1 (app n A x)) (app n A (app n A x)) = -ω * dot n (app n H.1 x) (app n A x) := by
    rw [dot_comm, dot_congr h fun _ _ => rfl, dot_smul, sym_adjoint H.2, dot_comm n (app n A x)]
  rw [sum_two]; simp only [pick3]; rw [a]; grind

/-- Gradient flow has no rotating plane. Obtained from the circuit, for any semidefinite mobility. -/
theorem no_rotation_in_gradient_flow {n : Nat} {M H : Nat → Nat → K} {ω : K} {x : Nat → K}
    (hM : Sym n M) (hp : PSD n M) (hH : Sym n H) (hω : 0 < ω)
    (h : ∀ i, i < n → app n M (app n H (app n M (app n H x))) i = -ω * x i) : Null n x := by
  let A : Nat → Nat → K := fun i j => -sum n fun k => M i k * H k j
  have hA : ∀ (y : Nat → K) i, app n A y i = -app n M (app n H y) i := fun y i => by
    have a : app n A y i = -1 * sum n (fun j => sum n fun k => M i k * (H k j * y j)) := by
      show sum n _ = _
      rw [← sum_mul]; refine sum_congr fun j _ => ?_
      show -(sum n fun k => M i k * H k j) * y j = _
      have b : sum n (fun k => M i k * (H k j * y j)) = y j * sum n fun k => M i k * H k j := by
        rw [← sum_mul]; exact sum_congr fun k _ => by grind
      rw [b]; grind
    have c : app n M (app n H y) i = sum n fun j => sum n fun k => M i k * (H k j * y j) := by
      rw [sum_comm]; exact sum_congr fun k _ => (sum_mul _ _ _).symm
    rw [a, c]; grind
  have hAA : ∀ i, i < n → app n A (app n A x) i = -ω * x i := fun i hi => by
    rw [hA, ← h i hi]
    have : app n M (app n H (app n A x)) i = -1 * app n M (app n H (app n M (app n H x))) i := by
      rw [← app_smul]; refine app_congr M (fun j _ => ?_) i
      rw [← app_smul]; exact app_congr H (fun k _ => by rw [hA]; grind) j
    rw [this]; grind
  have val : ∀ y : Nat → K, -dot n (app n H y) (app n A y) = dot n (app n H y) (app n M (app n H y)) :=
    fun y => by
      have : dot n (app n H y) (app n A y) = -1 * dot n (app n H y) (app n M (app n H y)) := by
        rw [dot_comm, dot_comm n (app n H y) (app n M _), ← dot_smul]
        exact dot_congr (fun i _ => by rw [hA]; grind) fun _ _ => rfl
      rw [this]; grind
  have v := circuit_vanishes (rotation_circuit hω hAA) (l := ⟨H, hH⟩)
    (forall_lt_two (by simp only [pick3]; rw [val]; exact hp _) (by simp only [pick3]; rw [val]; exact hp _))
    0 (by omega) (by simp only [pick3]; exact hω)
  simp only [pick3] at v; rw [val] at v
  have ker := psd_kernel hM hp v
  intro i hi
  have e := h i hi
  rw [app_null M (fun j _ => app_null H ker j) i] at e
  rcases mul_eq_zero (show ω * x i = 0 by grind) with k | k <;> grind

/-- The map `v ↦ v × b`. -/
def cross (x b : Nat → K) : Nat → K :=
  pick3 (x 1 * b 2 - x 2 * b 1) (x 2 * b 0 - x 0 * b 2) (x 0 * b 1 - x 1 * b 0)

/-- The magnetic law is not a gradient flow: `v × b = -M H v` for all `v` forces `b = 0`. -/
theorem magnetic_law_not_gradient {M H : Nat → Nat → K} {b : Nat → K} (hM : Sym 3 M) (hp : PSD 3 M)
    (hH : Sym 3 H) (h : ∀ v : Nat → K, ∀ i, i < 3 → cross v b i = -app 3 M (app 3 H v) i) : Null 3 b := by
  refine Classical.byContradiction fun nb => ?_
  have pos : 0 < dot 3 b b := by
    have := dot_self_nonneg 3 b
    have : dot 3 b b ≠ 0 := fun q => nb (null_of_dot_self q)
    grind
  have key : ∀ e : Nat → K, Null 3 (cross e b) := fun e => by
    refine no_rotation_in_gradient_flow (ω := dot 3 b b) hM hp hH pos fun i hi => ?_
    have h1 : ∀ j, j < 3 → app 3 M (app 3 H (cross e b)) j = -1 * cross (cross e b) b j := fun j hj => by
      have := h (cross e b) j hj; grind
    have h2 : app 3 M (app 3 H (app 3 M (app 3 H (cross e b)))) i =
        -1 * app 3 M (app 3 H (cross (cross e b) b)) i := by
      rw [← app_smul]; refine app_congr M (fun j _ => ?_) i
      rw [← app_smul]; exact app_congr H h1 j
    have h3 := h (cross (cross e b) b) i hi
    have h4 : ∀ i, i < 3 → cross (cross (cross e b) b) b i = -dot 3 b b * cross e b i := by
      apply forall_lt_three <;> simp only [cross, pick3, dot, sum_three] <;> grind
    have := h4 i hi
    rw [h2]; grind
  have e0 := key (unit 0)
  have e1 := key (unit 1)
  refine nb (forall_lt_three ?_ ?_ ?_)
  · have := e1 2 (by omega); simp only [cross, pick3, unit] at this; grind
  · have := e0 2 (by omega); simp only [cross, pick3, unit] at this; grind
  · have := e0 1 (by omega); simp only [cross, pick3, unit] at this; grind

/-- **One obstruction, three regimes.** The same lemma blocks a fixed sign rule for the battery pulse,
a one-directional rule along the divertor field line, and a strict quadratic storage for a rotation. -/
theorem unified_obstruction :
    (¬∃ l : K, ∀ i, i < 2 →
      0 < l * pick3 (3 - pulseRule argyroditePulse) (3 - pulseRule garnetPulse) 0 i) ∧
    (¬∃ l : K, ∀ i, i < 2 → 0 < l * pick3 (legRequirement7 1 - legRequirement7 0)
      (upperRequirement7 (1 / 2) - upperRequirement7 0) 0 i) ∧
    (∀ x : BlendState K, 0 ≤ x.w → x.w ≤ 1 →
      ¬∃ l : Nat → K, ∀ i, i < 3 → 0 < dot 2 l (blendFeatures x i)) ∧
    ∀ (n : Nat) (A : Nat → Nat → K) (x : Nat → K) (ω : K), 0 < ω →
      (∀ i, i < n → app n A (app n A x) i = -ω * x i) →
      ¬∃ H : { H : Nat → Nat → K // Sym n H }, ∀ i, i < 2 →
        0 < -dot n (app n H.1 (pick3 x (app n A x) x i)) (app n A (pick3 x (app n A x) x i)) :=
  ⟨circuit_blocks battery_circuit, circuit_blocks divertor_fold_circuit,
    fun x h0 h1 => circuit_blocks (blend_circuit x h0 h1),
    fun _ _ _ _ hω h => circuit_blocks (rotation_circuit hω h)⟩

/-- What a sign change costs: two multipliers, one for each side, always suffice in one feature. -/
theorem two_pieces_suffice (m : Nat) (a : Nat → K) (h : ∀ i, i < m → a i ≠ 0) :
    ∃ l₁ l₂ : K, ∀ i, i < m → 0 < l₁ * a i ∨ 0 < l₂ * a i :=
  ⟨1, -1, fun i hi => by have := h i hi; grind⟩
end Obstruction

/-! ## 6. Metatheorem C: the abstract interpreter is sound

The checker computes with rationals. Its verdict is read in an arbitrary ordered field `K`, so the
concrete states may be real. `inj` is the canonical copy of the rationals in `K`. -/

section Embedding
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

attribute [local instance] Semiring.natCast Ring.intCast

/-- The rational `q` as an element of `K`. -/
def inj (q : Rat) : K := (q.num : K) / (q.den : K)

theorem den_pos (d : Nat) (h : d ≠ 0) : 0 < (d : K) := OrderedRing.pos_natCast_of_pos d (by omega)

theorem inj_mkRat (n : Int) (d : Nat) (h : d ≠ 0) : inj (mkRat n d) = (n : K) / (d : K) := by
  have e : (mkRat n d).num * (d : Int) = n * ((mkRat n d).den : Int) :=
    (Rat.mkRat_eq_iff (mkRat n d).den_nz h).1 (Rat.mkRat_self _)
  have e' : ((mkRat n d).num : K) * (d : K) = (n : K) * ((mkRat n d).den : K) := by
    have := congrArg (fun z : Int => (z : K)) e
    simpa only [Ring.intCast_mul, Ring.intCast_natCast] using this
  have a := den_pos (K := K) d h
  have b := den_pos (K := K) _ (mkRat n d).den_nz
  show ((mkRat n d).num : K) / ((mkRat n d).den : K) = _
  grind

theorem inj_add (a b : Rat) : inj (K := K) (a + b) = inj a + inj b := by
  have p := den_pos (K := K) _ a.den_nz
  have q := den_pos (K := K) _ b.den_nz
  rw [Rat.add_def', inj_mkRat _ _ (Nat.mul_ne_zero a.den_nz b.den_nz)]
  simp only [inj, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_mul]
  grind

theorem inj_mul (a b : Rat) : inj (K := K) (a * b) = inj a * inj b := by
  have p := den_pos (K := K) _ a.den_nz
  have q := den_pos (K := K) _ b.den_nz
  rw [Rat.mul_def', inj_mkRat _ _ (Nat.mul_ne_zero a.den_nz b.den_nz)]
  simp only [inj, Ring.intCast_mul, Semiring.natCast_mul]
  grind

theorem inj_natCast (n : Nat) : inj (K := K) (n : Rat) = (n : K) := by
  show ((n : Int) : K) / ((1 : Nat) : K) = n
  rw [Ring.intCast_natCast, Semiring.natCast_one]; grind

theorem inj_zero : inj (K := K) 0 = 0 := (inj_natCast 0).trans Semiring.natCast_zero
theorem inj_one : inj (K := K) 1 = 1 := (inj_natCast 1).trans Semiring.natCast_one

theorem inj_neg (a : Rat) : inj (K := K) (-a) = -inj a := by
  have h := inj_add (K := K) (-a) a
  rw [Rat.neg_add_cancel, inj_zero] at h; grind

theorem inj_sub (a b : Rat) : inj (K := K) (a - b) = inj a - inj b := by
  rw [Rat.sub_eq_add_neg, inj_add, inj_neg]; grind

theorem inj_le {a b : Rat} : inj (K := K) a ≤ inj b ↔ a ≤ b := by
  have key : ∀ c : Rat, 0 ≤ c → 0 ≤ inj (K := K) c := fun c hc => by
    have p := den_pos (K := K) _ c.den_nz
    have n := OrderedRing.nonneg_intCast_of_nonneg (R := K) _ (Rat.num_nonneg.2 hc)
    refine nonneg_of_mul_nonneg p ?_
    show 0 ≤ (c.den : K) * ((c.num : K) / (c.den : K))
    grind
  constructor
  · intro h
    rcases Std.le_total (a := a) (b := b) with k | k
    · exact k
    · -- equal images force equal rationals
      have h1 := key (a - b) (by grind)
      rw [inj_sub] at h1
      have h2 : inj (K := K) (a - b) = 0 := by rw [inj_sub]; grind
      have p := den_pos (K := K) _ (a - b).den_nz
      have h3 : ((a - b).num : K) = 0 := by
        have : ((a - b).num : K) / ((a - b).den : K) = 0 := h2
        grind
      have h4 : (a - b).num = 0 := by
        have u := OrderedRing.le_of_intCast_le_intCast (R := K) (a - b).num 0 (by
          rw [h3, Ring.intCast_zero]; exact Std.le_refl _)
        have v := OrderedRing.le_of_intCast_le_intCast (R := K) 0 (a - b).num (by
          rw [h3, Ring.intCast_zero]; exact Std.le_refl _)
        omega
      have := Rat.num_eq_zero.1 h4
      grind
  · intro h
    have := key (b - a) (by grind)
    rw [inj_sub] at this; grind

theorem inj_lt {a b : Rat} : inj (K := K) a < inj b ↔ a < b := by
  have := inj_le (K := K) (a := b) (b := a)
  constructor
  · intro h; refine Classical.byContradiction fun k => ?_
    have := this.2 (by grind); grind
  · intro h; refine Classical.byContradiction fun k => ?_
    have := this.1 (by grind); grind

theorem inj_inj {a b : Rat} (h : inj (K := K) a = inj b) : a = b := by
  have p := (inj_le (K := K) (a := a) (b := b)).1 (by rw [h]; exact Std.le_refl _)
  have q := (inj_le (K := K) (a := b) (b := a)).1 (by rw [h]; exact Std.le_refl _)
  grind

theorem inj_div (a b : Rat) : inj (K := K) (a / b) = inj a / inj b := by
  by_cases h : b = 0
  · subst h
    have : a / 0 = 0 := Field.div_zero
    rw [this, inj_zero, Field.div_zero]
  · have k : inj (K := K) b ≠ 0 := fun q => h (inj_inj (q.trans inj_zero.symm))
    have e : a / b * b = a := Rat.div_mul_cancel h
    have := congrArg (inj (K := K)) e
    rw [inj_mul] at this; grind
end Embedding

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

namespace IR
section Nonlinear
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The product of two noise parts stays within `crossRad` of `halfDiag`: each square `e²` lies in
`[0, 1]` and each mixed product in `[-1, 1]`. -/
theorem noise_product {ε : Nat → K} (h : Small ε) (l m : List Rat) :
    -inj (crossRad l m) ≤ noise ε l * noise ε m - inj (halfDiag l m) ∧
      noise ε l * noise ε m - inj (halfDiag l m) ≤ inj (crossRad l m) := by
  induction l generalizing m ε with
  | nil =>
    show -inj 0 ≤ 0 * noise ε m - inj 0 ∧ 0 * noise ε m - inj 0 ≤ inj 0
    rw [inj_zero]; grind
  | cons a l ih =>
    cases m with
    | nil =>
      show -inj 0 ≤ noise ε (a :: l) * 0 - inj 0 ∧ noise ε (a :: l) * 0 - inj 0 ≤ inj 0
      rw [inj_zero]; grind
    | cons b m =>
      let ε' : Nat → K := fun k => ε (k + 1)
      have hε' : Small ε' := fun k => h (k + 1)
      have t := h 0
      have i := ih (m := m) hε'
      -- the mixed terms with symbol 0
      have c : -inj (radius (addL (scaleL a m) (scaleL b l))) ≤
            ε 0 * (inj a * noise ε' m + inj b * noise ε' l) ∧
          ε 0 * (inj a * noise ε' m + inj b * noise ε' l) ≤ inj (radius (addL (scaleL a m) (scaleL b l))) := by
        have q := noise_bound hε' (addL (scaleL a m) (scaleL b l))
        rw [noise_addL, noise_scaleL, noise_scaleL] at q
        generalize inj a * noise ε' m + inj b * noise ε' l = y at q ⊢
        generalize inj (K := K) (radius (addL (scaleL a m) (scaleL b l))) = r at q ⊢
        have p1 := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ r + y by grind)
        have p2 := mul_nonneg (show 0 ≤ 1 - ε 0 by grind) (show 0 ≤ r - y by grind)
        have p3 := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ r - y by grind)
        have p4 := mul_nonneg (show 0 ≤ 1 - ε 0 by grind) (show 0 ≤ r + y by grind)
        constructor <;> grind
      -- the square of symbol 0, centred at one half
      have s : -1 ≤ 2 * (ε 0 * ε 0) - 1 ∧ 2 * (ε 0 * ε 0) - 1 ≤ 1 := by
        have p := sq_nonneg (ε 0)
        have q := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ 1 - ε 0 by grind)
        constructor <;> grind
      have d := abs_bound (K := K) (a * b) s
      show -inj (rabs (a * b) / 2 + radius (addL (scaleL a m) (scaleL b l)) + crossRad l m) ≤
          (inj a * ε 0 + noise ε' l) * (inj b * ε 0 + noise ε' m) - inj (a * b / 2 + halfDiag l m) ∧
        (inj a * ε 0 + noise ε' l) * (inj b * ε 0 + noise ε' m) - inj (a * b / 2 + halfDiag l m) ≤
          inj (rabs (a * b) / 2 + radius (addL (scaleL a m) (scaleL b l)) + crossRad l m)
      simp only [inj_add, inj_half]
      rw [inj_mul] at d ⊢
      constructor <;> grind

theorem minO_le (a b : Rat) : minO (some a) b ≤ a ∧ minO (some a) b ≤ b := by
  simp only [minO]; split <;> grind
theorem le_maxO (a b : Rat) : a ≤ maxO (some a) b ∧ b ≤ maxO (some a) b := by
  simp only [maxO]; split <;> grind

/-- A product of two bounded quantities lies between the extreme corner products. -/
theorem corner_bound {a b c d : Rat} {x y : K} (hx : inj a ≤ x ∧ x ≤ inj b) (hy : inj c ≤ y ∧ y ≤ inj d) :
    inj (min4 (a * c) (a * d) (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ inj (max4 (a * c) (a * d) (b * c) (b * d)) := by
  have m1 := minO_le (a * c) (a * d); have m2 := minO_le (b * c) (b * d)
  have m3 := minO_le (minO (some (a * c)) (a * d)) (minO (some (b * c)) (b * d))
  have M1 := le_maxO (a * c) (a * d); have M2 := le_maxO (b * c) (b * d)
  have M3 := le_maxO (maxO (some (a * c)) (a * d)) (maxO (some (b * c)) (b * d))
  have low : ∀ q : Rat, min4 (a * c) (a * d) (b * c) (b * d) ≤ q → inj (K := K) (min4 (a * c) (a * d) (b * c) (b * d)) ≤ inj q :=
    fun q h => inj_le.2 h
  have high : ∀ q : Rat, q ≤ max4 (a * c) (a * d) (b * c) (b * d) → inj (K := K) q ≤ inj (max4 (a * c) (a * d) (b * c) (b * d)) :=
    fun q h => inj_le.2 h
  have l1 := low (a * c) (by unfold min4; grind); have l2 := low (a * d) (by unfold min4; grind)
  have l3 := low (b * c) (by unfold min4; grind); have l4 := low (b * d) (by unfold min4; grind)
  have h1 := high (a * c) (by unfold max4; grind); have h2 := high (a * d) (by unfold max4; grind)
  have h3 := high (b * c) (by unfold max4; grind); have h4 := high (b * d) (by unfold max4; grind)
  rw [inj_mul] at l1 l2 l3 l4 h1 h2 h3 h4
  generalize inj (K := K) (min4 (a * c) (a * d) (b * c) (b * d)) = lo at *
  generalize inj (K := K) (max4 (a * c) (a * d) (b * c) (b * d)) = hi at *
  -- first move `y` to a corner for each end of `x`, then move `x`
  have side : ∀ u : K, (lo ≤ u * inj c ∧ u * inj c ≤ hi) → (lo ≤ u * inj d ∧ u * inj d ≤ hi) →
      lo ≤ u * y ∧ u * y ≤ hi := fun u p q => by
    rcases Std.le_total (a := 0) (b := u) with k | k
    · have := mul_nonneg k (show 0 ≤ y - inj c by grind)
      have := mul_nonneg k (show 0 ≤ inj d - y by grind)
      constructor <;> grind
    · have := mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ y - inj c by grind)
      have := mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ inj d - y by grind)
      constructor <;> grind
  have A := side (inj a) ⟨l1, h1⟩ ⟨l2, h2⟩
  have B := side (inj b) ⟨l3, h3⟩ ⟨l4, h4⟩
  rcases Std.le_total (a := 0) (b := y) with k | k
  · have := mul_nonneg k (show 0 ≤ x - inj a by grind)
    have := mul_nonneg k (show 0 ≤ inj b - x by grind)
    constructor <;> grind
  · have := mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ x - inj a by grind)
    have := mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ inj b - x by grind)
    constructor <;> grind

theorem isPoint_spec {v : AVal} {a : Rat} (h : IsPoint v = some a) : v.lo = some a ∧ v.hi = some a := by
  simp only [IsPoint] at h
  split at h
  · rename_i p q hp hq
    split at h
    · cases h; rename_i e; exact ⟨hp, by rw [hq, e]⟩
    · cases h
  · cases h

theorem isPoint_value {ε : Nat → K} {N : Nat} {v : AVal} {a : Rat} {x : K} (h : IsPoint v = some a)
    (hv : Has ε N v x) : x = inj a := by
  obtain ⟨p, q⟩ := isPoint_spec h
  have := hv.1 a p; have := hv.2.1 a q; grind

/-- The extra symbol of a rule absorbs its remainder, and nothing already named changes. -/
def Extends (ε ε' : Nat → K) (N : Nat) : Prop := Small ε' ∧ ∀ k, k < N → ε k = ε' k

theorem mul_sound {ε : Nat → K} {N : Nat} {same : Bool} {u v : AVal} {x y : K} (hε : Small ε)
    (hu : Has ε N u x) (hv : Has ε N v y) (hs : same = true → x = y) :
    ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) (mul N same u v) (x * y) := by
  have triv : ∀ {w : AVal}, Has ε N w (x * y) → ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) w (x * y) :=
    fun h => ⟨ε, ⟨hε, fun _ _ => rfl⟩, has_mono h (Nat.le_succ N) fun _ _ => rfl⟩
  simp only [mul]; split
  · rename_i a h
    have q := scale_sound a hε hv
    rw [← isPoint_value h hu] at q
    exact triv q
  · rename_i b _ h
    have q := scale_sound b hε hu
    rw [← isPoint_value h hv] at q
    have e : y * x = x * y := by grind
    rw [e] at q; exact triv q
  · unfold mulForms; split
    · rename_i a b p l c d q m ha hb hf hc hd hg
      have hx := And.intro (hu.1 a ha) (hu.2.1 b hb)
      have hy := And.intro (hv.1 c hc) (hv.2.1 d hd)
      obtain ⟨ex, lx⟩ := hu.2.2 _ _ hf
      obtain ⟨ey, ly⟩ := hv.2.2 _ _ hg
      obtain ⟨t, ht, et⟩ := as_symbol (noise_product hε l m)
      have hε' := put_unit (N := N) hε ht
      have keep := put_below ε N t
      refine ⟨put ε N t, ⟨hε', keep⟩, tight_sound hε' ⟨fun r k => ?_, fun r k => ?_, fun r w k => ?_⟩⟩
      · have cb := (corner_bound hx hy).1
        cases k; split
        · rename_i s
          refine maxO_le (fun _ e => by cases e; exact cb) ?_
          rw [inj_zero, ← hs s]; exact sq_nonneg x
        · exact cb
      · cases k; exact (corner_bound hx hy).2
      · simp only [Option.some.injEq, Prod.mk.injEq] at k
        obtain ⟨rfl, rfl⟩ := k
        have nl : noise (put ε N t) l = noise ε l := (noise_congr fun k hk => keep k (by omega)).symm
        have nm : noise (put ε N t) m = noise ε m := (noise_congr fun k hk => keep k (by omega)).symm
        refine ⟨?_, by simp only [length_addL, length_scaleL, length_fresh]; omega⟩
        simp only [noise_addL, noise_scaleL, noise_fresh, put_at, nl, nm, inj_add, inj_mul]
        rw [ex, ey]; grind
    · exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem apart_spec {v : AVal} (h : apart v = true) :
    (∃ a, v.lo = some a ∧ 0 < a) ∨ ∃ b, v.hi = some b ∧ b < 0 := by
  simp only [apart, Bool.or_eq_true] at h
  rcases h with h | h
  · cases k : v.lo <;> simp [k] at h
    exact .inl ⟨_, rfl, h⟩
  · cases k : v.hi <;> simp [k] at h
    exact .inr ⟨_, rfl, h⟩

theorem recip_mono {p q : K} (h : 0 < p * q) (k : p ≤ q) : 1 / q ≤ 1 / p := by
  have hp : p ≠ 0 := fun e => by rw [e] at h; grind
  have hq : q ≠ 0 := fun e => by rw [e] at h; grind
  have e : p * q * (1 / p - 1 / q) = q - p := by grind
  have := nonneg_of_mul_nonneg h (by rw [e]; grind)
  grind

/-- With `s ≤ 1/(p q)` for all `p, q` in the range, `1/x + s x` does not increase. -/
theorem slope_mono {p q s : K} (h : 0 < p * q) (hs : s * (p * q) ≤ 1) (k : p ≤ q) :
    1 / q + s * q ≤ 1 / p + s * p := by
  have hp : p ≠ 0 := fun e => by rw [e] at h; grind
  have hq : q ≠ 0 := fun e => by rw [e] at h; grind
  have e : p * q * (1 / p + s * p - (1 / q + s * q)) = (q - p) * (1 - s * (p * q)) := by grind
  have := nonneg_of_mul_nonneg h (by rw [e]; exact mul_nonneg (by grind) (by grind))
  grind

theorem inj_recip (b : Rat) : inj (K := K) (1 / b) = 1 / inj b := by rw [inj_div, inj_one]

theorem inv_sound {ε : Nat → K} {N : Nat} {v w : AVal} {x : K} (hε : Small ε) (hv : Has ε N v x)
    (h : inv N v = some w) : x ≠ 0 ∧ ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) w (1 / x) := by
  simp only [inv] at h
  split at h
  rotate_left
  · cases h
  rename_i ap
  -- the sign of `x`, and of every endpoint on record
  have sign : x ≠ 0 ∧ (∀ a, v.lo = some a → 0 < inj a * x ∨ x < 0) ∧ (∀ b, v.hi = some b → 0 < x * inj b ∨ 0 < x) ∧
      (0 < x → ∀ b, v.hi = some b → 0 < x * inj b) ∧ (x < 0 → ∀ a, v.lo = some a → 0 < inj a * x) ∧
      ((∃ a, v.lo = some a ∧ 0 < inj (K := K) a) ∧ 0 < x ∨ (∃ b, v.hi = some b ∧ inj (K := K) b < 0) ∧ x < 0) := by
    have pp : ∀ {p q : K}, p < 0 → q < 0 → 0 < p * q := fun {p q} hp hq => by
      have := mul_pos (show 0 < -p by grind) (show 0 < -q by grind); grind
    have up : 0 < x → ∀ b, v.hi = some b → 0 < x * inj b := fun hx b hb =>
      mul_pos hx (by have := hv.2.1 b hb; grind)
    have dn : x < 0 → ∀ a, v.lo = some a → 0 < inj a * x := fun hx a ha =>
      pp (by have := hv.1 a ha; grind) hx
    rcases apart_spec ap with ⟨a, ha, pa⟩ | ⟨b, hb, nb⟩
    · have := inj_pos (K := K) pa
      have hx : 0 < x := by have := hv.1 a ha; grind
      refine ⟨by grind, fun a' ha' => .inl ?_, fun b hb => .inl (up hx b hb), up, dn, .inl ⟨⟨a, ha, this⟩, hx⟩⟩
      rw [ha] at ha'; cases ha'; exact mul_pos this hx
    · have : inj (K := K) b < 0 := by
        have := inj_lt (K := K) (a := b) (b := 0); rw [inj_zero] at this; exact this.2 nb
      have hx : x < 0 := by have := hv.2.1 b hb; grind
      refine ⟨by grind, fun a ha => .inr hx, fun b' hb' => .inl ?_, up, dn, .inr ⟨⟨b, hb, this⟩, hx⟩⟩
      rw [hb] at hb'; cases hb'; exact pp hx this
  obtain ⟨hx0, _, _, up, dn, side⟩ := sign
  refine ⟨hx0, ?_⟩
  split at h
  · rename_i a b c l ha hb hf
    cases h
    have xa := hv.1 a ha; have xb := hv.2.1 b hb
    -- both endpoints have the sign of `x`
    have pax : 0 < inj (K := K) a * x := by
      rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
      · rw [ha] at ha'; cases ha'; exact mul_pos p hx
      · exact dn hx a ha
    have pxb : 0 < x * inj (K := K) b := by
      rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
      · exact up hx b hb
      · rw [hb] at hb'; cases hb'
        have := mul_pos (show 0 < -x by grind) (show 0 < -inj (K := K) b by grind); grind
    let m := maxO (some (a * a)) (b * b)
    have m1 := (le_maxO (a * a) (b * b)).1
    have m2 := (le_maxO (a * a) (b * b)).2
    have ma : inj (K := K) a * inj a ≤ inj m := by rw [← inj_mul]; exact inj_le.2 m1
    have mb : inj (K := K) b * inj b ≤ inj m := by rw [← inj_mul]; exact inj_le.2 m2
    -- every product of two values of the range is at most `m`
    have cap : inj (K := K) a * x ≤ inj m ∧ x * inj b ≤ inj m := by
      rcases side with ⟨_, hx⟩ | ⟨_, hx⟩
      · have q1 := mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ inj b - x by grind)
        have q2 := mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ x - inj a by grind)
        have q3 := mul_nonneg (show 0 ≤ inj (K := K) b by grind) (show 0 ≤ inj b - x by grind)
        constructor <;> grind
      · have q1 := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ inj b - x by grind)
        have q2 := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ x - inj a by grind)
        have q3 := mul_nonneg (show 0 ≤ -inj (K := K) a by grind) (show 0 ≤ x - inj a by grind)
        constructor <;> grind
    have mpos : 0 < inj (K := K) m := by grind
    have es : inj (K := K) (1 / m) * inj m = 1 := by rw [inj_recip]; grind
    have spos : 0 < inj (K := K) (1 / m) := by rw [inj_recip]; exact inv_pos mpos
    have capS : ∀ z : K, z ≤ inj m → inj (1 / m) * z ≤ 1 := fun z hz => by
      have := mul_nonneg (show 0 ≤ inj (K := K) (1 / m) by grind) (show 0 ≤ inj m - z by grind); grind
    have g1 := slope_mono pax (capS _ cap.1) xa
    have g2 := slope_mono pxb (capS _ cap.2) xb
    let s := 1 / m
    let g := 1 / b + s * b
    let h' := 1 / a + s * a
    have eg : inj (K := K) g = 1 / inj b + inj s * inj b := by show inj (1 / b + s * b) = _; rw [inj_add, inj_mul, inj_recip]
    have eh : inj (K := K) h' = 1 / inj a + inj s * inj a := by show inj (1 / a + s * a) = _; rw [inj_add, inj_mul, inj_recip]
    obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((h' - g) / 2)) (y := 1 / x + inj s * x - inj ((g + h') / 2)) (by
      rw [inj_half, inj_half, inj_sub h' g, inj_add g h', eg, eh]; constructor <;> grind)
    have hε' := put_unit (N := N) hε ht
    have keep := put_below ε N t
    obtain ⟨ex, lx⟩ := hv.2.2 _ _ hf
    refine ⟨put ε N t, ⟨hε', keep⟩, tight_sound hε' ⟨fun r k => ?_, fun r k => ?_, fun r w k => ?_⟩⟩
    · cases k; rw [inj_recip]; exact recip_mono pxb xb
    · cases k; rw [inj_recip]; exact recip_mono pax xa
    · simp only [Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      have nl : noise (put ε N t) l = noise ε l := (noise_congr fun k hk => keep k (by omega)).symm
      refine ⟨?_, by simp only [length_addL, length_scaleL, length_fresh]; omega⟩
      simp only [noise_addL, noise_scaleL, noise_fresh, put_at, nl]
      rw [et, inj_neg, inj_sub, inj_mul]
      have : inj (K := K) s * x = inj s * inj c + inj s * noise ε l := by rw [ex]; grind
      show 1 / x = inj ((g + h') / 2) - inj s * inj c + (-inj s * noise ε l + (1 / x + inj s * x - inj ((g + h') / 2)))
      grind
  · cases h
    refine ⟨ε, ⟨hε, fun _ _ => rfl⟩, fun r k => ?_, fun r k => ?_, fun _ _ k => by simp at k⟩
    · cases k; split
      · rename_i b hb
        rw [inj_recip]
        rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
        · exact recip_mono (up hx b hb) (hv.2.1 b hb)
        · rw [hb] at hb'; cases hb'
          exact recip_mono (by have := mul_pos (show 0 < -x by grind) (show 0 < -inj (K := K) b by grind); grind) (hv.2.1 b hb)
      · rename_i hb
        rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
        · rw [inj_zero]; have := inv_pos hx; grind
        · rw [hb] at hb'; cases hb'
    · cases k; split
      · rename_i a ha
        rw [inj_recip]
        rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
        · rw [ha] at ha'; cases ha'; exact recip_mono (mul_pos p hx) (hv.1 a ha)
        · exact recip_mono (dn hx a ha) (hv.1 a ha)
      · rename_i ha
        rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
        · rw [ha] at ha'; cases ha'
        · rw [inj_zero]; have := inv_pos (show 0 < -x by grind)
          have e : 1 / -x = -(1 / x) := by grind
          rw [e] at this; grind
end Nonlinear
end IR

namespace IR
section Checker
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### Guards -/

/-- One symbol cut by `a e ≤ s - |a|`: it is a shift plus a rescaled symbol, for every coefficient. -/
theorem cut_head {a s : Rat} {e : K} (he : -1 ≤ e ∧ e ≤ 1) (h : inj a * e ≤ inj s - inj (rabs a)) :
    ∃ t, (-1 ≤ t ∧ t ≤ 1) ∧ ∀ v : Rat, inj v * e =
      inj (if a = 0 then 0 else v * (topOf s a - 1) / 2 * (if 0 < a then 1 else -1)) +
        inj (if a = 0 then v else v * (topOf s a + 1) / 2) * t := by
  by_cases z : a = 0
  · refine ⟨e, he, fun v => ?_⟩
    simp only [z, ite_true]; rw [inj_zero]; grind
  · have rp : 0 < rabs a := by simp only [rabs]; split <;> grind
    have rp' := inj_pos (K := K) rp
    have cut : ∀ w : K, inj (rabs a) * w = inj a * e → w ≤ inj (s / rabs a - 1) := fun w hw => by
      rw [inj_sub, inj_div, inj_one]
      have q := nonneg_of_mul_nonneg (b := inj s / inj (rabs a) - 1 - w) rp' (by
        have : inj (K := K) (rabs a) * (inj s / inj (rabs a) - 1 - w) =
          inj s - inj (rabs a) - inj (rabs a) * w := by grind
        rw [this, hw]; grind)
      grind
    by_cases p : 0 < a
    · have ra : rabs a = a := by simp only [rabs]; split <;> grind
      have top : e ≤ inj (topOf s a) := by
        refine le_minO (fun _ k => ?_) (cut e (by rw [ra]))
        cases k; rw [inj_one]; exact he.2
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((topOf s a + 1) / 2)) (y := e - inj ((topOf s a - 1) / 2)) (by
        rw [inj_half, inj_half, inj_add, inj_sub, inj_one]; constructor <;> grind)
      refine ⟨t, ht, fun v => ?_⟩
      simp only [z, p, ite_true, ite_false]
      rw [inj_half, inj_add, inj_one] at et
      rw [inj_half, inj_sub, inj_one] at et
      rw [inj_mul, inj_half, inj_mul, inj_sub, inj_half, inj_mul, inj_add, inj_one]; grind
    · have ra : rabs a = -a := by simp only [rabs]; split <;> grind
      have top : -e ≤ inj (topOf s a) := by
        refine le_minO (fun _ k => ?_) (cut (-e) (by rw [ra, inj_neg]; grind))
        cases k; rw [inj_one]; grind
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((topOf s a + 1) / 2)) (y := e + inj ((topOf s a - 1) / 2)) (by
        rw [inj_half, inj_half, inj_add, inj_sub, inj_one]; constructor <;> grind)
      refine ⟨t, ht, fun v => ?_⟩
      simp only [z, p, ite_false]
      rw [inj_half, inj_add, inj_one] at et
      rw [inj_half, inj_sub, inj_one] at et
      rw [inj_mul, inj_half, inj_mul, inj_sub, inj_half, inj_mul, inj_add, inj_neg, inj_one]; grind

theorem cut_symbols {s : Rat} : ∀ (f : List Rat) {ε : Nat → K}, Small ε → noise ε f ≤ inj s - inj (radius f) →
    ∃ ε', Small ε' ∧ ∀ l, noise ε l = inj (shiftL s f l) + noise ε' (cutL s f l)
  | [], ε, hε, _ => ⟨ε, hε, fun l => by
      cases l with
      | nil => show (0 : K) = inj 0 + 0; rw [inj_zero]; grind
      | cons v l => show noise ε (v :: l) = inj 0 + noise ε (v :: l); rw [inj_zero]; grind⟩
  | a :: f, ε, hε, h => by
    have h' : inj a * ε 0 + noise (fun k => ε (k + 1)) f ≤ inj s - inj (rabs a + radius f) := h
    rw [inj_add] at h'
    have b := noise_bound (ε := fun k => ε (k + 1)) (fun k => hε (k + 1)) f
    have c := abs_bound (K := K) a (hε 0)
    obtain ⟨t, ht, e0⟩ := cut_head (hε 0) (show inj a * ε 0 ≤ inj s - inj (rabs a) by grind)
    obtain ⟨ε', hε', e1⟩ := cut_symbols (s := s) f (ε := fun k => ε (k + 1)) (fun k => hε (k + 1)) (by grind)
    refine ⟨fun k => match k with | 0 => t | k + 1 => ε' k, fun k => ?_, fun l => ?_⟩
    · cases k
      · exact ht
      · exact hε' _
    · cases l with
      | nil => show (0 : K) = inj 0 + 0; rw [inj_zero]; grind
      | cons v l =>
        have p := e0 v
        have q := e1 l
        show inj v * ε 0 + noise _ l = inj (_ + shiftL s f l) + (inj _ * t + noise ε' (cutL s f l))
        rw [inj_add, p, q]; grind

theorem length_cutL (s : Rat) : ∀ f l : List Rat, (cutL s f l).length = l.length
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | a :: f, v :: l => by simp only [cutL, List.length_cons, length_cutL s f l]

/-- Registers in order, each with its concrete value. -/
inductive Rep (ε : Nat → K) (N : Nat) : List AVal → List K → Prop
  | nil : Rep ε N [] []
  | cons {v x vs xs} : Has ε N v x → Rep ε N vs xs → Rep ε N (v :: vs) (x :: xs)

theorem rep_mono {ε ε' : Nat → K} {N M : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) (hN : N ≤ M)
    (e : ∀ k, k < N → ε k = ε' k) : Rep ε' M vs xs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (has_mono a hN e) ih

theorem rep_snoc {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} {v : AVal} {x : K}
    (h : Rep ε N vs xs) (k : Has ε N v x) : Rep ε N (vs ++ [v]) (xs ++ [x]) := by
  induction h with
  | nil => exact .cons k .nil
  | cons a _ ih => exact .cons a ih

/-- Register `i`. A missing register reads as zero on both sides. -/
def aget (env : List AVal) (i : Nat) : AVal := env.getD i (con 0)
def cget (env : List K) (i : Nat) : K := env.getD i 0

theorem rep_get {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) (i : Nat) :
    Has ε N (aget vs i) (cget xs i) := by
  induction h generalizing i with
  | nil => have := con_sound ε N 0; rw [inj_zero] at this; exact this
  | cons a _ ih =>
    cases i with
    | zero => exact a
    | succ i => exact ih i

theorem rep_args {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) :
    ∀ args : List Nat, Rep ε N (args.map (aget vs)) (args.map (cget xs))
  | [] => .nil
  | i :: args => .cons (rep_get h i) (rep_args h args)

def GuardHolds (strict : Bool) (x y : K) : Prop := if strict then x < y else x ≤ y

theorem guard_sound {ε : Nat → K} {N : Nat} {strict : Bool} {u v : AVal} {x y : K} {vs : List AVal}
    {xs : List K} (hε : Small ε) (hu : Has ε N u x) (hv : Has ε N v y) (g : GuardHolds strict x y)
    (h : Rep ε N vs xs) : ∃ ws, assumeLe strict u v vs = some ws ∧ ∃ ε', Small ε' ∧ Rep ε' N ws xs := by
  have d := sub_sound hε hu hv
  have le : x - y ≤ 0 := by simp only [GuardHolds] at g; split at g <;> grind
  simp only [assumeLe]; split
  · rename_i a c f ha hf
    have low := d.1 a ha
    split
    · rename_i bad
      refine absurd bad (fun k => ?_)
      rcases k with k | ⟨s, k⟩
      · have := inj_pos (K := K) k; grind
      · rw [k, inj_zero] at low
        simp only [GuardHolds, s, ite_true] at g; grind
    · obtain ⟨ed, _⟩ := d.2.2 c f hf
      obtain ⟨ε', hε', e⟩ := cut_symbols (s := radius f - c) f hε (by rw [inj_sub]; grind)
      refine ⟨_, rfl, ε', hε', ?_⟩
      clear hu hv d
      induction h with
      | nil => exact .nil
      | cons a _ ih =>
        refine .cons ?_ ih
        rename_i w z _ _ _
        simp only [cutV]; split
        · rename_i c' l hl
          obtain ⟨p, q⟩ := a.2.2 _ _ hl
          refine tight_sound hε' ⟨a.1, a.2.1, fun c'' l'' k => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at k
          obtain ⟨rfl, rfl⟩ := k
          exact ⟨by rw [p, e l, inj_add]; grind, by rw [length_cutL]; exact q⟩
        · rename_i hl
          exact ⟨a.1, a.2.1, fun c' l k => by rw [hl] at k; cases k⟩
  · exact ⟨vs, rfl, ε, hε, h⟩

/-! ### Straight-line blocks -/

inductive Inst
  | const (c : Rat) | input (lo hi : Rat) | neg (a : Nat)
  | add (a b : Nat) | sub (a b : Nat) | mul (a b : Nat) | div (a b : Nat)

/-- Fresh symbols an instruction may use. -/
def cost : Inst → Nat
  | .input _ _ => 1 | .mul _ _ => 1 | .div _ _ => 2 | _ => 0

def step (N : Nat) (env : List AVal) : Inst → Option AVal
  | .const c => some (con c)
  | .input lo hi => var N (some lo) (some hi)
  | .neg a => some (neg (aget env a))
  | .add a b => some (add (aget env a) (aget env b))
  | .sub a b => some (sub (aget env a) (aget env b))
  | .mul a b => some (mul N (a == b) (aget env a) (aget env b))
  | .div a b => match inv N (aget env b) with
    | some w => some (mul (N + 1) false (aget env a) w)
    | none => none

def run : List Inst → Nat → List AVal → Option (Nat × List AVal)
  | [], N, env => some (N, env)
  | i :: is, N, env => match step N env i with
    | some v => run is (N + cost i) (env ++ [v])
    | none => none

/-- Exact meaning of an instruction. An `input` may take any value of its range. -/
def Val (env : List K) : Inst → K → Prop
  | .const c, x => x = inj c
  | .input lo hi, x => inj lo ≤ x ∧ x ≤ inj hi
  | .neg a, x => x = -cget env a
  | .add a b, x => x = cget env a + cget env b
  | .sub a b, x => x = cget env a - cget env b
  | .mul a b, x => x = cget env a * cget env b
  | .div a b, x => x = cget env a / cget env b
def Exec : List Inst → List K → List K → Prop
  | [], env, out => out = env
  | i :: is, env, out => ∃ x, Val env i x ∧ Exec is (env ++ [x]) out
/-- No run divides by zero. -/
def Defined : List Inst → List K → Prop
  | [], _ => True
  | i :: is, env => (∀ a b, i = .div a b → cget env b ≠ 0) ∧ ∀ x, Val env i x → Defined is (env ++ [x])

theorem var_sound {ε : Nat → K} {N : Nat} {lo hi : Option Rat} {v : AVal} {x : K} (hε : Small ε)
    (h : var N lo hi = some v) (h1 : ∀ a, lo = some a → inj a ≤ x) (h2 : ∀ b, hi = some b → x ≤ inj b) :
    ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) v x := by
  unfold var at h; split at h
  · rename_i a b
    have l1 := h1 a rfl
    have l2 := h2 b rfl
    split at h
    · cases h
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((b - a) / 2)) (y := x - inj ((a + b) / 2)) (by
        rw [inj_half, inj_half, inj_sub, inj_add]; constructor <;> grind)
      refine ⟨put ε N t, ⟨put_unit hε ht, put_below ε N t⟩, h1, h2, fun c l k => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      exact ⟨by rw [noise_fresh, put_at, et]; grind, by rw [length_fresh]; omega⟩
    · split at h
      · cases h; rename_i e; subst e
        have e : x = inj a := by grind
        rw [e]; exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, con_sound ε _ a⟩
      · cases h
  · cases h
    exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, h1, h2, fun _ _ k => by cases k⟩

theorem step_sound {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K} {i : Inst} {v : AVal} (hε : Small ε)
    (h : Rep ε N env xs) (hs : step N env i = some v) :
    (∀ a b, i = .div a b → cget xs b ≠ 0) ∧
      ∀ x, Val xs i x → ∃ ε', Extends ε ε' N ∧ Has ε' (N + cost i) v x := by
  have same : Extends ε ε N := ⟨hε, fun _ _ => rfl⟩
  cases i with
  | const c => cases hs; exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = inj c from hx]; exact con_sound ε _ c⟩⟩
  | input lo hi =>
    exact ⟨by simp, fun x hx => var_sound (lo := some lo) (hi := some hi) hε hs (fun a k => by cases k; exact hx.1) (fun a k => by cases k; exact hx.2)⟩
  | neg a => cases hs; exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact neg_sound hε (rep_get h a)⟩⟩
  | add a b =>
    cases hs
    exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact add_sound hε (rep_get h a) (rep_get h b)⟩⟩
  | sub a b =>
    cases hs
    exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact sub_sound hε (rep_get h a) (rep_get h b)⟩⟩
  | mul a b =>
    cases hs
    exact ⟨by simp, fun x hx => by
      rw [show x = _ from hx]
      exact mul_sound hε (rep_get h a) (rep_get h b) fun e => by rw [show a = b by simpa using e]⟩
  | div a b =>
    simp only [step] at hs; split at hs
    · rename_i w hw; cases hs
      obtain ⟨nz, ε₁, e₁, hw'⟩ := inv_sound hε (rep_get h b) hw
      refine ⟨fun a' b' k => by cases k; exact nz, fun x hx => ?_⟩
      obtain ⟨ε₂, e₂, r⟩ := mul_sound (same := false) e₁.1 (has_mono (rep_get h a) (Nat.le_succ N) e₁.2) hw' (by simp)
      refine ⟨ε₂, ⟨e₂.1, fun k hk => (e₁.2 k hk).trans (e₂.2 k (by omega))⟩, ?_⟩
      have e : x = cget xs a * (1 / cget xs b) := by rw [show x = _ from hx]; grind
      rw [e]; exact r
    · cases hs

theorem run_sound {is : List Inst} : ∀ {ε : Nat → K} {N M : Nat} {env out : List AVal} {xs : List K}, Small ε →
    Rep ε N env xs → run is N env = some (M, out) →
      Defined is xs ∧ ∀ ys, Exec is xs ys → ∃ ε', Small ε' ∧ Rep ε' M out ys := by
  induction is with
  | nil => intro ε N M env out xs hε h k; cases k; exact ⟨trivial, fun ys e => ⟨ε, hε, by rw [show ys = xs from e]; exact h⟩⟩
  | cons i is ih =>
    intro ε N M env out xs hε h k
    simp only [run] at k; split at k
    · rename_i v hv
      obtain ⟨dz, s⟩ := step_sound hε h hv
      have next : ∀ x, Val xs i x → Defined is (xs ++ [x]) ∧
          ∀ ys, Exec is (xs ++ [x]) ys → ∃ ε', Small ε' ∧ Rep ε' M out ys := fun x hx => by
        obtain ⟨ε', e, r⟩ := s x hx
        exact ih e.1 (rep_snoc (rep_mono h (Nat.le_add_right _ _) e.2) r) k
      exact ⟨⟨dz, fun x hx => (next x hx).1⟩, fun ys ⟨x, hx, r⟩ => (next x hx).2 ys r⟩
    · cases k

/-! ### Boxes and their finite covers -/

abbrev Box := List (Option Rat × Option Rat)
/-- The states a box stands for. -/
def InBox : Box → List K → Prop
  | [], [] => True
  | (lo, hi) :: b, x :: xs => (∀ a, lo = some a → inj a ≤ x) ∧ (∀ a, hi = some a → x ≤ inj a) ∧ InBox b xs
  | _, _ => False

def enter : Nat → Box → Option (Nat × List AVal)
  | N, [] => some (N, [])
  | N, (lo, hi) :: b => match var N lo hi, enter (N + 1) b with
    | some v, some (M, vs) => some (M, v :: vs)
    | _, _ => none

theorem enter_sound {b : Box} : ∀ {ε : Nat → K} {N M : Nat} {vs : List AVal} {xs : List K}, Small ε → InBox b xs →
    enter N b = some (M, vs) → N ≤ M ∧ ∃ ε', Extends ε ε' N ∧ Rep ε' M vs xs := by
  induction b with
  | nil =>
    intro ε N M vs xs hε h k
    cases k
    cases xs with
    | nil => exact ⟨Nat.le_refl _, ε, ⟨hε, fun _ _ => rfl⟩, .nil⟩
    | cons => exact h.elim
  | cons ax b ih =>
    intro ε N M vs xs hε h k
    obtain ⟨lo, hi⟩ := ax
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      simp only [enter] at k; split at k
      · rename_i v M' vs' hv he
        cases k
        obtain ⟨ε₁, e₁, r₁⟩ := var_sound hε hv h.1 h.2.1
        obtain ⟨le, ε₂, e₂, r₂⟩ := ih e₁.1 h.2.2 he
        exact ⟨by omega, ε₂, ⟨e₂.1, fun k hk => (e₁.2 k hk).trans (e₂.2 k (by omega))⟩, .cons (has_mono r₁ le e₂.2) r₂⟩
      · cases k

/-- Point `j` of the `k`-fold division of `[a, b]`. -/
def knot (a b : Rat) (k j : Nat) : Rat := a + (b - a) * (j : Rat) / (k : Rat)
/-- `k` equal pieces of one axis. An unbounded axis is not split. -/
def pieces : Option Rat × Option Rat → Nat → Box
  | (some a, some b), k =>
    if k ≤ 1 then [(some a, some b)]
    else (List.range k).map fun j => (some (knot a b k j), some (knot a b k (j + 1)))
  | ax, _ => [ax]
def cells : Box → List Nat → List Box
  | [], _ => [[]]
  | ax :: b, ks => (pieces ax (ks.headD 1)).flatMap fun p => (cells b ks.tail).map (p :: ·)

theorem some_step (p : Nat → K) (x : K) (h0 : p 0 ≤ x) : ∀ k, 0 < k → x ≤ p k → ∃ j, j < k ∧ p j ≤ x ∧ x ≤ p (j + 1)
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | k + 1, _, hk => by
    by_cases c : p k ≤ x
    · exact ⟨k, Nat.lt_succ_self k, c, hk⟩
    · by_cases z : k = 0
      · subst z; exact absurd h0 c
      · obtain ⟨j, a, b⟩ := some_step p x h0 k (by omega) (by grind)
        exact ⟨j, by omega, b⟩

theorem pieces_cover {ax : Option Rat × Option Rat} {k : Nat} {x : K} (h1 : ∀ a, ax.1 = some a → inj a ≤ x)
    (h2 : ∀ a, ax.2 = some a → x ≤ inj a) :
    ∃ p, p ∈ pieces ax k ∧ (∀ a, p.1 = some a → inj a ≤ x) ∧ ∀ a, p.2 = some a → x ≤ inj a := by
  unfold pieces; split
  · rename_i a b
    split
    · exact ⟨_, List.mem_singleton.2 rfl, h1, h2⟩
    · rename_i hk
      have kp : (0 : Rat) < (k : Rat) := OrderedRing.pos_natCast_of_pos k (by omega)
      let p : Nat → Rat := knot a b k
      have p0 : p 0 = a := by
        show a + (b - a) * ((0 : Nat) : Rat) / (k : Rat) = a
        rw [show ((0 : Nat) : Rat) = 0 from Semiring.natCast_zero]; grind
      have pk : p k = b := by show a + (b - a) * (k : Rat) / (k : Rat) = b; grind
      obtain ⟨j, hj, l, u⟩ := some_step (fun j => inj (K := K) (p j)) x (by simp only [p0]; exact h1 a rfl) k (by omega)
        (by simp only [pk]; exact h2 b rfl)
      exact ⟨(some (p j), some (p (j + 1))), List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩,
        fun _ e => by cases e; exact l, fun _ e => by cases e; exact u⟩
  · exact ⟨_, List.mem_singleton.2 rfl, h1, h2⟩

theorem cells_cover : ∀ {b : Box} {ks : List Nat} {xs : List K}, InBox b xs → ∃ c, c ∈ cells b ks ∧ InBox c xs
  | [], _, [], h => ⟨[], List.mem_singleton.2 rfl, h⟩
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | (lo, hi) :: b, ks, x :: xs, h => by
    obtain ⟨p, hp, l, u⟩ := pieces_cover (ax := (lo, hi)) (k := ks.headD 1) h.1 h.2.1
    obtain ⟨c, hc, ic⟩ := cells_cover (ks := ks.tail) h.2.2
    exact ⟨p :: c, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨c, hc, rfl⟩⟩, l, u, ic⟩

/-! ### Programs, certificates and the check -/

/-- An edge: an optional guard `(strict, a, b)`, the target block and the registers passed on. -/
structure Edge where
  guard : Option (Bool × Nat × Nat)
  target : Nat
  args : List Nat
structure Block where
  insts : List Inst
  out : List Edge
  trap : Bool
/-- The two edges of a branch on `a ≤ b`, or on `a < b` when `strict`. -/
def branch (strict : Bool) (a b : Nat) (t e : Nat × List Nat) : List Edge :=
  [⟨some (strict, a, b), t.1, t.2⟩, ⟨some (!strict, b, a), e.1, e.2⟩]
/-- A range claim for one register at the end of one block. -/
structure Claim where
  block : Nat
  reg : Nat
  lo : Option Rat
  hi : Option Rat
  strict : Bool
/-- A program with its initial box, a box (and a split) for every block, and claims.
`none` asserts that a block is never reached. -/
structure Cert where
  blocks : List Block
  pre : Box
  states : List (Option (Box × List Nat))
  claims : List Claim

def inside (v : AVal) (lo hi : Option Rat) (strict : Bool) : Bool :=
  (match lo, v.lo with
    | none, _ => true
    | some _, none => false
    | some b, some a => if strict then decide (b < a) else decide (b ≤ a)) &&
  (match hi, v.hi with
    | none, _ => true
    | some _, none => false
    | some b, some a => if strict then decide (a < b) else decide (a ≤ b))
def allInside : List AVal → Box → Bool
  | [], [] => true
  | v :: vs, (lo, hi) :: b => inside v lo hi false && allInside vs b
  | _, _ => false

def lands (states : List (Option (Box × List Nat))) (t : Nat) (vs : List AVal) : Bool :=
  match states[t]? with
  | some (some (box, _)) => allInside vs box
  | _ => false
def edgeOK (states : List (Option (Box × List Nat))) (env : List AVal) (e : Edge) : Bool :=
  match e.guard with
  | none => lands states e.target (e.args.map (aget env))
  | some (s, a, b) => match assumeLe s (aget env a) (aget env b) (e.args.map (aget env)) with
    | none => true
    | some vs => lands states e.target vs
def cellOK (C : Cert) (i : Nat) (B : Block) (c : Box) : Bool :=
  match enter 0 c with
  | none => false
  | some (N, vs) => match run B.insts N vs with
    | none => false
    | some (_, env) => B.out.all (edgeOK C.states env) &&
        C.claims.all fun q => q.block != i || inside (aget env q.reg) q.lo q.hi q.strict
def blockOK (C : Cert) (i : Nat) (B : Block) : Bool :=
  match C.states[i]? with
  | some (some (box, ks)) => !B.trap && (cells box ks).all (cellOK C i B)
  | some none => true
  | none => false
def blocksOK (C : Cert) : Nat → List Block → Bool
  | _, [] => true
  | i, B :: Bs => blockOK C i B && blocksOK C (i + 1) Bs
def preOK (C : Cert) : Bool :=
  match enter 0 C.pre with
  | some (_, vs) => lands C.states 0 vs
  | none => false
def claimsOK (C : Cert) : Bool :=
  C.claims.all fun q => match C.states[q.block]? with | some (some _) => decide (q.block < C.blocks.length) | _ => false
/-- The whole check. It computes; nothing in it is assumed. -/
def check (C : Cert) : Bool := preOK C && (blocksOK C 0 C.blocks && claimsOK C)
end Checker
end IR

namespace IR
section Soundness
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A lower and an upper bound, strict or not, read in `K`. -/
def Within (lo hi : Option Rat) (strict : Bool) (x : K) : Prop :=
  (∀ b, lo = some b → if strict then inj b < x else inj b ≤ x) ∧
    ∀ b, hi = some b → if strict then x < inj b else x ≤ inj b
def Claim.Holds (q : Claim) (ys : List K) : Prop := Within q.lo q.hi q.strict (cget ys q.reg)
/-- The edge is taken: its guard holds in the final registers. -/
def Edge.Taken (e : Edge) (ys : List K) : Prop :=
  ∀ s a b, e.guard = some (s, a, b) → GuardHolds s (cget ys a) (cget ys b)
/-- The states recorded for block `i`. -/
def InState (C : Cert) (i : Nat) (xs : List K) : Prop :=
  ∃ box ks, C.states[i]? = some (some (box, ks)) ∧ InBox box xs

theorem inside_sound {ε : Nat → K} {N : Nat} {v : AVal} {x : K} {lo hi : Option Rat} {s : Bool} (h : Has ε N v x)
    (k : inside v lo hi s = true) : Within lo hi s x := by
  simp only [inside, Bool.and_eq_true] at k
  constructor
  · intro b hb; subst hb
    cases hl : v.lo with
    | none => simp [hl] at k
    | some a =>
      have p := h.1 a hl
      have k1 := k.1
      simp only [hl] at k1
      split at k1 <;> rename_i s' <;> simp only [s'] <;> simp only [decide_eq_true_eq] at k1
      · have := inj_lt (K := K) (a := b) (b := a) |>.2 k1; simp only [ite_true]; grind
      · have := inj_le (K := K) (a := b) (b := a) |>.2 k1; simp; grind
  · intro b hb; subst hb
    cases hl : v.hi with
    | none => simp [hl] at k
    | some a =>
      have p := h.2.1 a hl
      have k1 := k.2
      simp only [hl] at k1
      split at k1 <;> rename_i s' <;> simp only [s'] <;> simp only [decide_eq_true_eq] at k1
      · have := inj_lt (K := K) (a := a) (b := b) |>.2 k1; simp only [ite_true]; grind
      · have := inj_le (K := K) (a := a) (b := b) |>.2 k1; simp; grind

theorem allInside_sound {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) :
    ∀ {b : Box}, allInside vs b = true → InBox b xs := by
  induction h with
  | nil => intro b k; cases b with
    | nil => trivial
    | cons => simp [allInside] at k
  | cons a _ ih => intro b k; cases b with
    | nil => simp [allInside] at k
    | cons ax b =>
      simp only [allInside, Bool.and_eq_true] at k
      have w := inside_sound a k.1
      exact ⟨fun c hc => by simpa using w.1 c hc, fun c hc => by simpa using w.2 c hc, ih k.2⟩

theorem lands_sound {ε : Nat → K} {N : Nat} {C : Cert} {t : Nat} {vs : List AVal} {xs : List K}
    (h : Rep ε N vs xs) (k : lands C.states t vs = true) : InState C t xs := by
  simp only [lands] at k; split at k
  · rename_i box ks e; exact ⟨box, ks, e, allInside_sound h k⟩
  · cases k

/-- What one accepted block guarantees for one concrete entry state. -/
structure Good (C : Cert) (i : Nat) (B : Block) (xs : List K) : Prop where
  no_trap : B.trap = false
  defined : Defined B.insts xs
  claims : ∀ ys, Exec B.insts xs ys → ∀ q, q ∈ C.claims → q.block = i → q.Holds ys
  edges : ∀ ys, Exec B.insts xs ys → ∀ e, e ∈ B.out → e.Taken ys → InState C e.target (e.args.map (cget ys))

theorem small_zero : Small (fun _ => (0 : K)) := fun _ => by constructor <;> grind

theorem cell_sound {C : Cert} {i : Nat} {B : Block} {c : Box} {xs : List K} (ht : B.trap = false)
    (h : cellOK C i B c = true) (hx : InBox c xs) : Good C i B xs := by
  simp only [cellOK] at h; split at h
  · cases h
  rename_i N vs he
  split at h
  · cases h
  rename_i M env hr
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨_, ε, e0, r0⟩ := enter_sound small_zero hx he
  obtain ⟨d, ex⟩ := run_sound e0.1 r0 hr
  refine ⟨ht, d, fun ys hy q hq hi => ?_, fun ys hy e hq tk => ?_⟩
  · obtain ⟨ε', _, r⟩ := ex ys hy
    have k := h.2 q hq
    simp only [hi, bne_self_eq_false, Bool.false_or] at k
    exact inside_sound (rep_get r q.reg) k
  · obtain ⟨ε', hε', r⟩ := ex ys hy
    have k := h.1 e hq
    simp only [edgeOK] at k; split at k
    · exact lands_sound (rep_args r e.args) k
    · rename_i s a b hg
      obtain ⟨ws, hw, ε'', _, r'⟩ := guard_sound hε' (rep_get r a) (rep_get r b) (tk s a b hg) (rep_args r e.args)
      rw [hw] at k; exact lands_sound r' k

theorem blocksOK_get {C : Cert} : ∀ {Bs : List Block} {n i : Nat} {B : Block}, blocksOK C n Bs = true →
    Bs[i]? = some B → blockOK C (n + i) B = true
  | [], _, _, _, _, h => by simp at h
  | A :: Bs, n, i, B, k, h => by
    simp only [blocksOK, Bool.and_eq_true] at k
    cases i with
    | zero => simp at h; rw [← h]; exact k.1
    | succ i =>
      have := blocksOK_get (n := n + 1) (i := i) k.2 (by simpa using h)
      rw [show n + (i + 1) = n + 1 + i by omega]; exact this

/-- **Metatheorem C, on a box.** If the check accepts, every concrete state of the recorded box of a block
runs without trap or zero division, satisfies every claim, and leaves only into recorded boxes. -/
theorem box_sound {C : Cert} (h : check C = true) {i : Nat} {B : Block} (hB : C.blocks[i]? = some B)
    {xs : List K} (hx : InState C i xs) : Good C i B xs := by
  simp only [check, Bool.and_eq_true] at h
  have k := blocksOK_get h.2.1 hB
  rw [Nat.zero_add] at k
  obtain ⟨box, ks, e, ib⟩ := hx
  simp only [blockOK, e, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at k
  obtain ⟨c, hc, ic⟩ := cells_cover (ks := ks) ib
  exact cell_sound k.1 (k.2 c hc) ic

/-- States that some run from the initial box brings to the entry of a block. -/
inductive Reach (C : Cert) : Nat → List K → Prop
  | init {xs} : InBox C.pre xs → Reach C 0 xs
  | step {i xs B ys e} : Reach C i xs → C.blocks[i]? = some B → Exec B.insts xs ys → e ∈ B.out → e.Taken ys →
      Reach C e.target (e.args.map (cget ys))

/-- **Metatheorem C, along runs.** Every reachable state stays in its recorded box, for all time. -/
theorem reach_sound {C : Cert} (h : check C = true) {i : Nat} {xs : List K} (r : Reach C i xs) : InState C i xs := by
  induction r with
  | init hx =>
    simp only [check, Bool.and_eq_true] at h
    have p := h.1
    simp only [preOK] at p; split at p
    · rename_i N vs he
      obtain ⟨_, ε, _, r⟩ := enter_sound small_zero hx he
      exact lands_sound r p
    · cases p
  | step _ hB he hm tk ih => exact (box_sound h hB ih).edges _ he _ hm tk

/-- **Tampering that matters is caught.** One state of a recorded box that breaks a claim forces rejection. -/
theorem violation_rejected {C : Cert} {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) {xs ys : List K}
    (hx : InState C i xs) (hy : Exec B.insts xs ys) {q : Claim} (hq : q ∈ C.claims) (hi : q.block = i)
    (bad : ¬q.Holds ys) : check C = false := by
  cases h : check C with
  | false => rfl
  | true => exact absurd ((box_sound h hB hx).claims ys hy q hq hi) bad

/-- The same along runs, for states the initial box can reach. -/
theorem run_violation_rejected {C : Cert} {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) {xs ys : List K}
    (hx : Reach C i xs) (hy : Exec B.insts xs ys) {q : Claim} (hq : q ∈ C.claims) (hi : q.block = i)
    (bad : ¬q.Holds ys) : check C = false := by
  cases h : check C with
  | false => rfl
  | true => exact absurd ((box_sound h hB (reach_sound h hx)).claims ys hy q hq hi) bad

/-! ### Back to the interface -/

/-- Registers that hold the fields of a certificate. -/
structure Layout where
  margin : Nat
  scale : Nat
  prices : List Nat
  slacks : List Nat
/-- The sign obligations of the interface, as claims. -/
def Layout.claims (L : Layout) (i : Nat) : List Claim :=
  ⟨i, L.scale, some 0, none, true⟩ :: (L.prices ++ L.slacks).map fun r => ⟨i, r, some 0, none, false⟩

/-- **Metatheorem C, as a certificate.** The checker supplies every sign, algebra supplies the identity,
and together they are a `UniversalCert` whose envelope is all runs from the recorded box. -/
def toUniversal {C : Cert} (h : check C = true) {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) (L : Layout)
    (hL : ∀ q, q ∈ L.claims i → q ∈ C.claims) (len : L.prices.length = L.slacks.length) (r : K)
    (id : ∀ xs ys : List K, InState C i xs → Exec B.insts xs ys → cget ys L.scale * (cget ys L.margin - r) =
      sum L.prices.length fun j => cget ys (L.prices.getD j 0) * cget ys (L.slacks.getD j 0)) :
    UniversalCert K (List K) where
  dom ys := ∃ xs, InState C i xs ∧ Exec B.insts xs ys
  margin ys := cget ys L.margin
  reserve := r
  terms := L.prices.length
  scale ys := cget ys L.scale
  price j ys := cget ys (L.prices.getD j 0)
  slack j ys := cget ys (L.slacks.getD j 0)
  scale_pos ys := fun ⟨xs, hx, hy⟩ => by
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.scale, some 0, none, true⟩ (hL _ (List.mem_cons_self ..)) rfl).1 0 rfl
    simpa [inj_zero] using this
  price_nonneg ys := fun ⟨xs, hx, hy⟩ j hj => by
    have m : L.prices.getD j 0 ∈ L.prices := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.prices.getD j 0, some 0, none, false⟩ (hL _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨_, List.mem_append.2 (.inl m), rfl⟩))) rfl).1 0 rfl
    simpa [inj_zero] using this
  slack_nonneg ys := fun ⟨xs, hx, hy⟩ j hj => by
    rw [len] at hj
    have m : L.slacks.getD j 0 ∈ L.slacks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.slacks.getD j 0, some 0, none, false⟩ (hL _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨_, List.mem_append.2 (.inr m), rfl⟩))) rfl).1 0 rfl
    simpa [inj_zero] using this
  identity ys := fun ⟨xs, hx, hy⟩ => id xs ys hx hy
end Soundness

/-! ### On single points the check is exact -/

section Points
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The interval is the single value `x`. -/
def Exact (v : AVal) (x : K) : Prop := ∃ a, v.lo = some a ∧ v.hi = some a ∧ inj a = x

theorem con_exact (c : Rat) : Exact (con c) (inj (K := K) c) := ⟨c, rfl, rfl, rfl⟩

theorem tight_exact {ε : Nat → K} {N : Nat} {a : Rat} {f : Option (Rat × List Rat)}
    (h : Has ε N (tight (some a) (some a) f) (inj a)) : Exact (tight (some a) (some a) f) (inj (K := K) a) := by
  cases f with
  | none => exact ⟨a, rfl, rfl, rfl⟩
  | some f =>
    obtain ⟨c, l⟩ := f
    have p := inj_le.1 (h.1 _ rfl)
    have q := inj_le.1 (h.2.1 _ rfl)
    have p' := (le_maxO a (c - radius l)).1
    have q' := (minO_le a (c + radius l)).1
    exact ⟨a, congrArg some (by grind), congrArg some (by grind), rfl⟩

theorem scale_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (c : Rat) (hε : Small ε) (h : Has ε N v x)
    (e : Exact v x) : Exact (scale c v) (inj c * x) := by
  obtain ⟨a, l, u, rfl⟩ := e
  have s := scale_sound c hε h
  rw [← inj_mul] at s ⊢
  simp only [scale, l, u, scaleO] at s ⊢
  split at s
  · rename_i z; rw [z]
    have : (0 : Rat) * a = 0 := by grind
    simp only [ite_true, this]; exact con_exact 0
  · rename_i z
    simp only [z, ite_false]
    split at s <;> rename_i p <;> simp only [p, ite_true, ite_false] <;> exact tight_exact s

theorem add_exact {ε : Nat → K} {N : Nat} {u v : AVal} {x y : K} (hε : Small ε) (hu : Has ε N u x) (hv : Has ε N v y)
    (eu : Exact u x) (ev : Exact v y) : Exact (add u v) (x + y) := by
  obtain ⟨a, l, h, rfl⟩ := eu
  obtain ⟨b, l', h', rfl⟩ := ev
  have s := add_sound hε hu hv
  rw [← inj_add] at s ⊢
  simp only [add, l, l', h, h', add2] at s ⊢
  exact tight_exact s

theorem neg_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (hε : Small ε) (h : Has ε N v x) (e : Exact v x) :
    Exact (neg v) (-x) := by
  have := scale_exact (-1) hε h e
  rw [inj_neg, inj_one] at this
  have q : -(1 : K) * x = -x := by grind
  rw [q] at this; exact this

theorem isPoint_exact {v : AVal} {x : K} (e : Exact v x) : ∃ a, IsPoint v = some a ∧ inj a = x := by
  obtain ⟨a, l, h, rfl⟩ := e
  exact ⟨a, by simp [IsPoint, l, h], rfl⟩

theorem mul_exact {ε : Nat → K} {N : Nat} {s : Bool} {u v : AVal} {x y : K} (hε : Small ε) (hv : Has ε N v y)
    (eu : Exact u x) (ev : Exact v y) : Exact (mul N s u v) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := isPoint_exact eu
  simp only [mul, ha]; exact scale_exact a hε hv ev

theorem inv_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (hε : Small ε) (h : Has ε N v x) (e : Exact v x)
    (nz : x ≠ 0) : ∃ w, inv N v = some w ∧ Exact w (1 / x) := by
  obtain ⟨a, l, u, rfl⟩ := e
  have a0 : a ≠ 0 := fun z => nz (by rw [z, inj_zero])
  have ap : apart v = true := by simp only [apart, l, u, Bool.or_eq_true, decide_eq_true_eq]; grind
  cases hf : v.form with
  | none =>
    refine ⟨⟨some (1 / a), some (1 / a), none⟩, by simp only [inv, ap, l, u, hf, ite_true], 1 / a, rfl, rfl, inj_recip a⟩
  | some f =>
    obtain ⟨c, m⟩ := f
    let w := tight (some (1 / a)) (some (1 / a)) (some ((((1 / a + 1 / maxO (some (a * a)) (a * a) * a) +
      (1 / a + 1 / maxO (some (a * a)) (a * a) * a)) / 2 - 1 / maxO (some (a * a)) (a * a) * c),
      addL (scaleL (-(1 / maxO (some (a * a)) (a * a))) m)
        (fresh N (((1 / a + 1 / maxO (some (a * a)) (a * a) * a) - (1 / a + 1 / maxO (some (a * a)) (a * a) * a)) / 2))))
    have hw : inv N v = some w := by simp only [inv, ap, l, u, hf, ite_true]; rfl
    obtain ⟨_, ε', _, s⟩ := inv_sound hε h hw
    rw [← inj_recip] at s ⊢
    exact ⟨w, hw, tight_exact s⟩

/-- An `input` with a one-point range is a constant; every other instruction is already deterministic. -/
def Fixed : Inst → Prop
  | .input lo hi => lo = hi
  | _ => True

theorem step_exact {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K} {i : Inst} (hε : Small ε) (h : Rep ε N env xs)
    (e : ∀ j, Exact (aget env j) (cget xs j)) (f : Fixed i) (d : ∀ a b, i = .div a b → cget xs b ≠ 0) :
    ∃ v x, step N env i = some v ∧ Val xs i x ∧ Exact v x := by
  cases i with
  | const c => exact ⟨_, _, rfl, rfl, con_exact c⟩
  | input lo hi =>
    have q : lo = hi := f
    subst q
    exact ⟨con lo, inj lo, by simp only [step, var, Rat.lt_irrefl, ite_false, ite_true], ⟨Std.le_refl _, Std.le_refl _⟩, con_exact lo⟩
  | neg a => exact ⟨_, _, rfl, rfl, neg_exact hε (rep_get h a) (e a)⟩
  | add a b => exact ⟨_, _, rfl, rfl, add_exact hε (rep_get h a) (rep_get h b) (e a) (e b)⟩
  | sub a b =>
    have := add_exact hε (rep_get h a) (neg_sound hε (rep_get h b)) (e a) (neg_exact hε (rep_get h b) (e b))
    exact ⟨_, _, rfl, rfl, by have q : cget xs a - cget xs b = cget xs a + -cget xs b := by grind
                              rw [q]; exact this⟩
  | mul a b => exact ⟨_, _, rfl, rfl, mul_exact hε (rep_get h b) (e a) (e b)⟩
  | div a b =>
    obtain ⟨w, hw, ew⟩ := inv_exact hε (rep_get h b) (e b) (d a b rfl)
    obtain ⟨_, ε', e', r⟩ := inv_sound hε (rep_get h b) hw
    refine ⟨mul (N + 1) false (aget env a) w, _, by simp only [step, hw], rfl, ?_⟩
    have q : cget xs a / cget xs b = cget xs a * (1 / cget xs b) := by grind
    rw [q]; exact mul_exact e'.1 r (e a) ew

theorem aget_snoc (env : List AVal) (v : AVal) (j : Nat) :
    aget (env ++ [v]) j = if j = env.length then v else aget env j := by
  simp only [aget, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> split <;> rename_i a b
  · omega
  · rfl
  · subst b; simp
  · have : env.length < j := by omega
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem cget_snoc (env : List K) (v : K) (j : Nat) :
    cget (env ++ [v]) j = if j = env.length then v else cget env j := by
  simp only [cget, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> split <;> rename_i a b
  · omega
  · rfl
  · subst b; simp
  · have : env.length < j := by omega
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem rep_length {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) : vs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem run_exact : ∀ {is : List Inst} {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K}, Small ε → Rep ε N env xs →
    (∀ j, Exact (aget env j) (cget xs j)) → (∀ i, i ∈ is → Fixed i) → Defined is xs →
    ∃ M out ys, run is N env = some (M, out) ∧ Exec is xs ys ∧ ∀ j, Exact (aget out j) (cget ys j)
  | [], _, N, env, xs, _, _, e, _, _ => ⟨N, env, xs, rfl, rfl, e⟩
  | i :: is, ε, N, env, xs, hε, h, e, f, d => by
    obtain ⟨v, x, hs, hv, ev⟩ := step_exact hε h e (f i (List.mem_cons_self ..)) d.1
    obtain ⟨ε', e', r⟩ := (step_sound hε h hs).2 x hv
    obtain ⟨M, out, ys, hr, hy, eo⟩ := run_exact (is := is) e'.1 (rep_snoc (rep_mono h (Nat.le_add_right _ _) e'.2) r)
      (fun j => by
        rw [aget_snoc, cget_snoc, rep_length h]; split
        · exact ev
        · exact e j) (fun k hk => f k (List.mem_cons_of_mem _ hk)) (d.2 x hv)
    exact ⟨M, out, ys, by simp only [run, hs]; exact hr, ⟨x, hv, hy⟩, eo⟩

theorem inside_exact {v : AVal} {x : K} {lo hi : Option Rat} {s : Bool} (e : Exact v x) (w : Within lo hi s x) :
    inside v lo hi s = true := by
  obtain ⟨a, l, h, rfl⟩ := e
  simp only [inside, l, h, Bool.and_eq_true]
  constructor
  · cases lo with
    | none => rfl
    | some b =>
      have := w.1 b rfl
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] at this ⊢
      · exact inj_le.1 this
      · exact inj_lt.1 this
  · cases hi with
    | none => rfl
    | some b =>
      have := w.2 b rfl
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] at this ⊢
      · exact inj_le.1 this
      · exact inj_lt.1 this

/-- The box that holds one rational point. -/
def pointBox (pt : List Rat) : Box := pt.map fun a => (some a, some a)
/-- One block, one point, some claims. -/
def witness (is : List Inst) (pt : List Rat) (qs : List Claim) : Cert :=
  ⟨[⟨is, [], false⟩], pointBox pt, [some (pointBox pt, [])], qs⟩

theorem inBox_point : ∀ pt : List Rat, InBox (pointBox pt) (pt.map (inj (K := K)))
  | [] => trivial
  | a :: pt => ⟨fun b h => by cases h; exact Std.le_refl _, fun b h => by cases h; exact Std.le_refl _, inBox_point pt⟩
theorem enter_point : ∀ (pt : List Rat) (N : Nat), enter N (pointBox pt) = some (N + pt.length, pt.map con)
  | [], _ => rfl
  | a :: pt, N => by
    have := enter_point pt (N + 1)
    simp only [pointBox] at this
    simp only [pointBox, List.map_cons, enter, var, Rat.lt_irrefl, ite_false, ite_true, this, List.length_cons]
    rw [show N + 1 + pt.length = N + (pt.length + 1) by omega]
theorem cells_point : ∀ pt : List Rat, cells (pointBox pt) [] = [pointBox pt]
  | [] => rfl
  | a :: pt => by
    have := cells_point pt
    simp only [pointBox] at this
    simp [pointBox, cells, pieces, this]
theorem inside_con (a : Rat) : inside (con a) (some a) (some a) false = true := by
  simp [inside, con]
theorem allInside_point : ∀ pt : List Rat, allInside (pt.map con) (pointBox pt) = true
  | [] => rfl
  | a :: pt => by
    have := allInside_point pt
    simp only [pointBox] at this
    simp only [pointBox, List.map_cons, allInside, inside_con, this, Bool.and_self]
theorem rep_point : ∀ pt : List Rat, Rep (fun _ => (0 : K)) 0 (pt.map con) (pt.map inj)
  | [] => .nil
  | a :: pt => .cons (con_sound _ _ a) (rep_point pt)
theorem exact_point : ∀ (pt : List Rat) (j : Nat), Exact (aget (pt.map con) j) (cget (pt.map (inj (K := K))) j)
  | [], j => ⟨0, by simp [aget, con], by simp [aget, con], by simp [cget, inj_zero]⟩
  | a :: pt, 0 => con_exact a
  | a :: pt, j + 1 => exact_point pt j

/-- **On a point the verdict is the truth.** For a fixed program and a rational point, acceptance is
equivalent to: nothing divides by zero and every claim holds. So a tampered witness is rejected exactly
when the tampering breaks a claim. -/
theorem witness_iff {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) :
    check (witness is pt qs) = true ↔ Defined is (pt.map (inj (K := K))) ∧
      ∀ ys, Exec is (pt.map (inj (K := K))) ys → ∀ q, q ∈ qs → q.Holds ys := by
  constructor
  · intro h
    have g := box_sound (K := K) h (i := 0) (B := ⟨is, [], false⟩) rfl (xs := pt.map inj) ⟨_, _, rfl, inBox_point pt⟩
    exact ⟨g.defined, fun ys hy q m => g.claims ys hy q m (hq q m)⟩
  · rintro ⟨d, c⟩
    obtain ⟨M, out, ys, hr, hy, eo⟩ := run_exact small_zero (rep_mono (rep_point (K := K) pt) (Nat.zero_le (0 + pt.length))
      fun _ _ => rfl) (exact_point pt) f d
    simp only [check, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · simp only [preOK, witness, enter_point, lands, List.getElem?_cons_zero]; exact allInside_point pt
    · simp only [witness, blocksOK, blockOK, List.getElem?_cons_zero, cells_point, Bool.and_true, Bool.not_false,
        Bool.true_and, List.all_cons, List.all_nil]
      simp only [cellOK, enter_point, hr, List.all_nil, Bool.true_and, List.all_eq_true]
      intro q m
      simp only [hq q m, bne_self_eq_false, Bool.false_or]
      exact inside_exact (eo q.reg) (c ys hy q m)
    · simp only [claimsOK, List.all_eq_true]
      intro q m
      rw [hq q m]; rfl
/-- Rejection of a point certificate always has a concrete culprit. -/
theorem witness_rejected_iff {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) :
    check (witness is pt qs) = false ↔ ¬Defined is (pt.map (inj (K := K))) ∨
      ∃ ys, Exec is (pt.map (inj (K := K))) ys ∧ ∃ q, q ∈ qs ∧ ¬q.Holds ys := by
  rw [← Bool.not_eq_true, witness_iff (K := K) f hq]
  constructor
  · intro h
    refine Classical.byContradiction fun k => h ⟨Classical.byContradiction fun d => k (.inl d), fun ys hy q m => ?_⟩
    exact Classical.byContradiction fun b => k (.inr ⟨ys, hy, q, m, b⟩)
  · rintro (h | ⟨ys, hy, q, m, b⟩) ⟨d, c⟩
    · exact h d
    · exact b (c ys hy q m)
end Points
end IR

namespace IR
/-! ### Which obligation fails, and what range was computed -/

/-- `[0]` when the program part fails (an edge, a trap, a division), otherwise one plus the position of
every claim that fails on its own. -/
def faults (C : Cert) : List Nat :=
  if check { C with claims := [] } then
    ((List.range C.claims.length).filter fun i => !check { C with claims := (C.claims[i]?).toList }).map (· + 1)
  else [0]

def joinO (f : Rat → Rat → Rat) : Option Rat → Option Rat → Option Rat
  | some a, some b => some (f a b)
  | _, _ => none
def hull : List (Option Rat × Option Rat) → Option Rat × Option Rat
  | [] => (none, none)
  | [a] => a
  | a :: l => (joinO (fun x y => minO (some x) y) a.1 (hull l).1, joinO (fun x y => maxO (some x) y) a.2 (hull l).2)
def cellRange (is : List Inst) (r : Nat) (c : Box) : Option Rat × Option Rat :=
  match enter 0 c with
  | none => (none, none)
  | some (N, vs) => match run is N vs with
    | none => (none, none)
    | some (_, env) => ((aget env r).lo, (aget env r).hi)
/-- The range computed for the register of each claim, joined over the cells of its block. -/
def enclosures (C : Cert) : List (Option Rat × Option Rat) :=
  C.claims.map fun q => match C.blocks[q.block]?, C.states[q.block]? with
    | some B, some (some (box, ks)) => hull ((cells box ks).map (cellRange B.insts q.reg))
    | _, _ => (none, none)

theorem cellOK_split (C : Cert) (i : Nat) (B : Block) (c : Box) : cellOK C i B c = true ↔
    cellOK { C with claims := [] } i B c = true ∧ ∀ q, q ∈ C.claims → cellOK { C with claims := [q] } i B c = true := by
  simp only [cellOK]
  cases enter 0 c with
  | none => simp
  | some p =>
    obtain ⟨N, vs⟩ := p
    simp only
    cases run B.insts N vs with
    | none => simp
    | some r => simp [List.all_eq_true]; grind

theorem blocksOK_split (C : Cert) : ∀ (Bs : List Block) (n : Nat), blocksOK C n Bs = true ↔
    blocksOK { C with claims := [] } n Bs = true ∧ ∀ q, q ∈ C.claims → blocksOK { C with claims := [q] } n Bs = true
  | [], n => by simp [blocksOK]
  | B :: Bs, n => by
    have ih := blocksOK_split C Bs (n + 1)
    have k : blockOK C n B = true ↔ blockOK { C with claims := [] } n B = true ∧
        ∀ q, q ∈ C.claims → blockOK { C with claims := [q] } n B = true := by
      simp only [blockOK]
      split
      · rename_i box ks _
        simp only [Bool.and_eq_true, List.all_eq_true]
        constructor
        · rintro ⟨t, h⟩
          exact ⟨⟨t, fun c hc => ((cellOK_split C n B c).1 (h c hc)).1⟩, fun q hq => ⟨t, fun c hc => ((cellOK_split C n B c).1 (h c hc)).2 q hq⟩⟩
        · rintro ⟨⟨t, h⟩, k⟩
          exact ⟨t, fun c hc => (cellOK_split C n B c).2 ⟨h c hc, fun q hq => (k q hq).2 c hc⟩⟩
      · simp
      · simp
    simp only [blocksOK, Bool.and_eq_true, ih, k]; grind

/-- The fault list is complete: it is empty exactly on accepted certificates. -/
theorem faults_nil_iff (C : Cert) : faults C = [] ↔ check C = true := by
  have b := blocksOK_split C C.blocks 0
  have split : check C = true ↔ check { C with claims := [] } = true ∧
      ∀ q, q ∈ C.claims → check { C with claims := [q] } = true := by
    simp only [check, Bool.and_eq_true, b]
    simp only [preOK, claimsOK, List.all_nil, List.all_cons, List.all_eq_true, Bool.and_true]; grind
  rw [split]; simp only [faults]
  by_cases h : check { C with claims := [] } = true
  · simp only [h, ite_true, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range, true_and]
    constructor
    · intro k q hq
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hq
      have := k i hi
      rw [List.getElem?_eq_getElem hi, e] at this
      simpa using this
    · intro k i hi
      rw [List.getElem?_eq_getElem hi]
      simpa using k _ (List.getElem_mem hi)
  · simp [h]
end IR

namespace IR
/-! GENERATED: programs begin -/
def gridWitness : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 20084133/100000000, 1/2, (-197321/10000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridWitness_accepted : check gridWitness = true := by decide +kernel
theorem gridWitness_enclosures : enclosures gridWitness =
  [(some (291/5000), some (291/5000)), (some 0, some 0), (some (4499/5000000), some (4499/5000000)),
   (some (7321/5000000), some (7321/5000000)), (some (1/2), some (1/2)),
   (some (16319/10000000), some (16319/10000000)), (some 0, some 0)] := by decide +kernel

def gridBox : Cert where
  blocks := [⟨[.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
      .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20], [], false⟩]
  pre := [(some 0, some (291/5000)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
    (some (20230553/100000000), some (20230553/100000000)),
    (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10), (some (-1), some (-1/25))]
  states := [some ([(some 0, some (291/5000)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
      (some (20230553/100000000), some (20230553/100000000)),
      (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10),
      (some (-1), some (-1/25))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
    ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩]
theorem gridBox_accepted : check gridBox = true := by decide +kernel
theorem gridBox_enclosures : enclosures gridBox =
  [(some 0, some (291/5000)), (some (2679/500000), some (981/1000)), (some (4499/5000000), some (1/50)),
   (some (7321/5000000), some (7321/5000000)), (some 0, some 10), (some (109499/5000000), some 1)] := by decide +kernel

def gridTube : Cert where
  blocks := [⟨[.input 0 10, .const (311/1000), .add 2 1, .const (1/100), .mul 4 3, .const 1, .sub 6 5, .mul 0 7], [⟨none, 0, [8]⟩], false⟩]
  pre := [(some 0, some (291/5000))]
  states := [some ([(some 0, some (291/5000))], [1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 0, none, some (291/5000), false⟩]
theorem gridTube_accepted : check gridTube = true := by decide +kernel
theorem gridTube_enclosures : enclosures gridTube =
  [(some 0, some (291/5000)), (some 0, some (291/5000))] := by decide +kernel

def latticeWitness : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [527/23040, 527/23040, 125/9216, 125/9216, 125/9216, 125/9216, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeWitness_accepted : check latticeWitness = true := by decide +kernel
theorem latticeWitness_enclosures : enclosures latticeWitness =
  [(some (527/23040), some (527/23040)), (some (527/23040), some (527/23040)),
   (some (125/9216), some (125/9216)), (some (125/9216), some (125/9216)),
   (some (125/9216), some (125/9216)), (some (125/9216), some (125/9216)), (some 0, some 0),
   (some 0, some 0), (some 0, some 0), (some 0, some 0), (some 0, some 0), (some 0, some 0),
   (some 0, some 0), (some 0, some 0)] := by decide +kernel

def latticeBox : Cert where
  blocks := [⟨[.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
      .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
      .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
      .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
      .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36,
      .sub 41 6, .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47,
      .const (20449/390625), .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53,
      .add 44 46, .add 55 48, .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625),
      .mul 0 61, .const (169/625), .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67,
      .const (1/9), .mul 4 69, .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68,
      .add 75 70, .add 76 72, .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81,
      .const (2819041/3515625), .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87,
      .const (20449/390625), .mul 5 89, .add 80 82, .add 91 84, .add 92 86, .add 93 88, .add 94 90,
      .sub 95 6, .const (169/625), .mul 0 97, .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101,
      .const (2819041/3515625), .mul 3 103, .const (20449/390625), .mul 4 105, .const 1, .mul 5 107,
      .add 98 100, .add 109 102, .add 110 104, .add 111 106, .add 112 108, .sub 113 6, .add 0 1,
      .add 115 2, .add 116 3, .add 117 4, .add 118 5, .const (1/3), .mul 119 120, .sub 121 6], [], false⟩]
  pre := [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (47/1500))]
  states := [some ([(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some 0, some (47/1500))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
    ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
    ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
    ⟨0, 122, some 0, none, false⟩]
theorem latticeBox_accepted : check latticeBox = true := by decide +kernel
theorem latticeBox_enclosures : enclosures latticeBox =
  [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
   (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
   (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
   (some (1/3000), some (7/200)), (some (1/3000), some (7/200)), (some (1/3000), some (7/200)),
   (some (1/3000), some (7/200)), (some (1/3000), some (7/200)), (some (1/3000), some (7/200)),
   (some (1/3000), some (7/200))] := by decide +kernel

def ledgerWitness : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerWitness_accepted : check ledgerWitness = true := by decide +kernel
theorem ledgerWitness_enclosures : enclosures ledgerWitness =
  [(some (2027003/625000), some (2027003/625000)), (some (98743/156250), some (98743/156250)),
   (some (4602553/32432048), some (4602553/32432048)), (some (1/25), some (1/25)),
   (some (231659423/250000000), some (231659423/250000000)),
   (some (882607/625000), some (882607/625000)), (some 0, some 0)] := by decide +kernel

def ledgerBox : Cert where
  blocks := [⟨[.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4,
      .sub 0 2], [], false⟩]
  pre := [(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some (9/5), some (19/10)),
    (some (17/20), some 1), (some (24/25), some 1)]
  states := [some ([(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some (9/5), some (19/10)),
      (some (17/20), some 1), (some (24/25), some 1)], [1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
    ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩]
theorem ledgerBox_accepted : check ledgerBox = true := by decide +kernel
theorem ledgerBox_enclosures : enclosures ledgerBox =
  [(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some 0, some (3/20)), (some 0, some (1/25)),
   (some (1569/2000), some (751/500)), (some (13/10), some (3/2))] := by decide +kernel

def areaWitness : Cert := witness
  [.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1, .mul 13 4,
   .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3, .sub 19 22,
   .mul 2 23, .const 4, .mul 25 1, .mul 26 11, .add 17 27, .sub 24 28]
  [1, 1/4, 1, 924565953/1250000000, 2]
  [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 29, some 0, some 0, false⟩]
theorem areaWitness_accepted : check areaWitness = true := by decide +kernel
theorem areaWitness_enclosures : enclosures areaWitness =
  [(some 1, some 1), (some (1/4), some (1/4)),
   (some (325434047/1250000000), some (325434047/1250000000)), (some 0, some 0),
   (some (325434047/1250000000), some (325434047/1250000000)), (some 0, some 0)] := by decide +kernel

def areaBox : Cert where
  blocks := [⟨[.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1,
      .mul 13 4, .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3,
      .sub 19 22], [], false⟩]
  pre := [(some 1, some 1), (some (1/4), some (1/4)), (some 1, some 1), (some (12/25), some (37/50)),
    (some (19/10), some (21/10))]
  states := [some ([(some 1, some 1), (some (1/4), some (1/4)), (some 1, some 1), (some (12/25), some (37/50)),
      (some (19/10), some (21/10))], [1, 1, 1, 1, 1])]
  claims := [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
    ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩]
theorem areaBox_accepted : check areaBox = true := by decide +kernel
theorem areaBox_enclosures : enclosures areaBox =
  [(some 1, some 1), (some (1/4), some (1/4)), (some (103/400), some (13/25)), (some 0, some (1/400)),
   (some (13/50), some (13/25))] := by decide +kernel

def plateWitness : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 71385254/15796273, 7536, 384805407/789813650000, 9/10, 384805407/5000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateWitness_accepted : check plateWitness = true := by decide +kernel
theorem plateWitness_enclosures : enclosures plateWitness =
  [(some (15796273/100000), some (15796273/100000)), (some 7536, some 7536),
   (some (5182891519/98726706250), some (5182891519/98726706250)), (some 0, some 0),
   (some (5182891519/625000000), some (5182891519/625000000)), (some 0, some 0)] := by decide +kernel

def plateBox : Cert where
  blocks := [⟨[.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
      .sub 13 14], [], false⟩]
  pre := [(some (15796273/100000), some (15796273/100000)), (some 4, some (71385254/15796273)),
    (some 7536, some 7600), (some (384805407/789813650000), some (384805407/789813650000)),
    (some (9/10), some (9/10)), (some (384805407/5000000000), some (384805407/5000000000))]
  states := [some ([(some (15796273/100000), some (15796273/100000)), (some 4, some (71385254/15796273)),
      (some 7536, some 7600), (some (384805407/789813650000), some (384805407/789813650000)),
      (some (9/10), some (9/10)), (some (384805407/5000000000), some (384805407/5000000000))], [1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
    ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩]
theorem plateBox_accepted : check plateBox = true := by decide +kernel
theorem plateBox_enclosures : enclosures plateBox =
  [(some (15796273/100000), some (15796273/100000)), (some 7536, some 7600),
   (some (5182891519/98726706250), some (2380493891/3949068250)), (some 0, some 0),
   (some (5182891519/625000000), some (2380493891/25000000))] := by decide +kernel

def pulseShort : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1]
  [1/10, (-1/2), 60887/1250000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 19, some 0, none, true⟩]
theorem pulseShort_accepted : check pulseShort = true := by decide +kernel
theorem pulseShort_enclosures : enclosures pulseShort =
  [(some (1/10), some (1/10)), (some (3/2), some (3/2)), (some (60887/1250000), some (60887/1250000)),
   (some (566236845599897691/488281250000000000), some (566236845599897691/488281250000000000))] := by decide +kernel

def pulseShortBox : Cert where
  blocks := [⟨[.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2,
      .mul 11 0, .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1,
      .sub 20 1], [], false⟩]
  pre := [(some (1/10), some (1/5)), (some (-1/2), some 0), (some (1/25), some (3/50))]
  states := [some ([(some (1/10), some (1/5)), (some (-1/2), some 0), (some (1/25), some (3/50))], [2, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 19, some 0, none, true⟩]
theorem pulseShortBox_accepted : check pulseShortBox = true := by decide +kernel
theorem pulseShortBox_enclosures : enclosures pulseShortBox =
  [(some (1/10), some (1/5)), (some 1, some (3/2)), (some (1/25), some (3/50)),
   (some (22119/31250), some (41022/15625))] := by decide +kernel

def pulseLong : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1,
   .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27, .mul 2 2,
   .add 29 30, .mul 2 31, .mul 32 21, .const 3, .sub 19 34, .mul 0 35, .mul 33 25, .sub 36 37]
  [4/5, (-3), 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩, ⟨0, 38, some 0, some 0, false⟩]
theorem pulseLong_accepted : check pulseLong = true := by decide +kernel
theorem pulseLong_enclosures : enclosures pulseLong =
  [(some (4/5), some (4/5)), (some 4, some 4), (some (60887/100000), some (60887/100000)),
   (some (3/5), some (3/5)),
   (some (12493499840952309/1000000000000000), some (12493499840952309/1000000000000000)),
   (some 0, some 0)] := by decide +kernel

def pulseLongBox : Cert where
  blocks := [⟨[.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2,
      .mul 11 0, .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1,
      .sub 20 1, .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27,
      .mul 2 2, .add 29 30, .mul 2 31, .mul 32 21], [], false⟩]
  pre := [(some (1/2), some (19/20)), (some (-10), some 0), (some (1/25), some (61/100))]
  states := [some ([(some (1/2), some (19/20)), (some (-10), some 0), (some (1/25), some (61/100))], [1, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩]
theorem pulseLongBox_accepted : check pulseLongBox = true := by decide +kernel
theorem pulseLongBox_enclosures : enclosures pulseLongBox =
  [(some (1/2), some (19/20)), (some 1, some 11), (some (1/25), some (61/100)), (some 0, some (9/10)),
   (some 3, some (53629140207/902500000))] := by decide +kernel

def derateGuard : Cert where
  blocks := [⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4, .const 0], branch false 7 6 (1, [0]) (2, [0]), false⟩,
    ⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4], [], false⟩,
    ⟨[.const (8193/100)], [⟨none, 1, [1]⟩], false⟩]
  pre := [(some 0, some (4177/50))]
  states := [some ([(some 0, some (4177/50))], [1]),
    some ([(some 0, some (46554867559559/558042500000))], [1]),
    some ([(some (46554867559559/558042500000), some (4177/50))], [1])]
  claims := [⟨1, 6, some 0, none, false⟩]
theorem derateGuard_accepted : check derateGuard = true := by decide +kernel
theorem derateGuard_enclosures : enclosures derateGuard =
  [(some 0, some (46554867559559/100625000000))] := by decide +kernel

def volcanoWitness : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [4, 1, 1/4, 1/2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoWitness_accepted : check volcanoWitness = true := by decide +kernel
theorem volcanoWitness_enclosures : enclosures volcanoWitness =
  [(some 4, some 4), (some 1, some 1), (some (1/4), some (1/4)), (some (1/2), some (1/2)),
   (some (3933/16), some (3933/16)), (some (31/8), some (31/8)), (some 9, some 9), (some 0, some 0),
   (some (62/437), some (62/437)), (some 0, some 0)] := by decide +kernel

def volcanoBox : Cert where
  blocks := [⟨[.mul 3 3, .div 4 0, .mul 3 3, .mul 1 2, .sub 6 7, .mul 3 3, .add 3 3, .add 10 1, .add 11 2,
      .add 0 5, .add 13 1, .add 14 2, .mul 12 15, .add 0 5, .const 2, .mul 18 3, .add 17 19, .mul 16 20,
      .sub 0 5, .mul 22 22, .div 8 12, .mul 0 5, .mul 1 2, .sub 25 26, .div 27 15, .sub 24 28], [], false⟩]
  pre := [(some 1, some 4), (some 0, some 1), (some 0, some 1), (some (3/2), some (5/2))]
  states := [some ([(some 1, some 4), (some 0, some 1), (some 0, some 1), (some (3/2), some (5/2))], [1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 5, some 0, none, true⟩, ⟨0, 1, some 0, none, false⟩,
    ⟨0, 2, some 0, none, false⟩, ⟨0, 21, some 0, none, true⟩, ⟨0, 8, some 0, none, false⟩,
    ⟨0, 23, some 0, none, false⟩]
theorem volcanoBox_accepted : check volcanoBox = true := by decide +kernel
theorem volcanoBox_enclosures : enclosures volcanoBox =
  [(some 1, some 4), (some (9/16), some (25/4)), (some 0, some 1), (some 0, some 1),
   (some (5475/256), some (19054399/16384)), (some (5/4), some (25/4)), (some 0, some (441/16))] := by decide +kernel

def averageWitness : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [3981449219/25000000000, 21018550781/25000000000, 13533780403/25000000000000,
   103664678251/10000000000000, 1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averageWitness_accepted : check averageWitness = true := by decide +kernel
theorem averageWitness_enclosures : enclosures averageWitness =
  [(some (3981449219/25000000000), some (3981449219/25000000000)),
   (some (21018550781/25000000000), some (21018550781/25000000000)), (some 1, some 1),
   (some (245653831397/25000000000000), some (245653831397/25000000000000)),
   (some (10366469/10000000000000), some (10366469/10000000000000)),
   (some (1957205951095367469331/1250000000000000000000000), some (1957205951095367469331/1250000000000000000000000)),
   (some 0, some 0)] := by decide +kernel

def blendWitness : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendWitness_accepted : check blendWitness = true := by decide +kernel
theorem blendWitness_enclosures : enclosures blendWitness =
  [(some (1/2), some (1/2)), (some (1/2), some (1/2)), (some (5581/7595), some (5581/7595)),
   (some (78797/100770), some (78797/100770)), (some (232172117/306139260), some (232172117/306139260)),
   (some 0, some 0), (some (42186259063/87412815576), some (42186259063/87412815576)),
   (some (320404637583485/1006987121425548), some (320404637583485/1006987121425548)), (some 0, some 0)] := by decide +kernel

def blendBox : Cert where
  blocks := [⟨[.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2,
      .mul 0 1, .mul 7 2, .add 15 16, .div 17 10, .sub 5 18], [], false⟩]
  pre := [(some 0, some 1), (some (61391/25840), some (27905/11628)),
    (some (2600301/1268200), some (78797/38046)), (some (5581/7595), some (563681/759500)),
    (some (78797/100770), some (7958497/10077000)), (some (33/10), some (33/10))]
  states := [some ([(some 0, some 1), (some (61391/25840), some (27905/11628)),
      (some (2600301/1268200), some (78797/38046)), (some (5581/7595), some (563681/759500)),
      (some (78797/100770), some (7958497/10077000)), (some (33/10), some (33/10))], [4, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
    ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
    ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩]
theorem blendBox_accepted : check blendBox = true := by decide +kernel
theorem blendBox_enclosures : enclosures blendBox =
  [(some 0, some 1), (some 0, some 1), (some (5581/7595), some (563681/759500)),
   (some (78797/100770), some (7958497/10077000)),
   (some (89863886557/122455704000), some (48412067509/61227852000)),
   (some (11089447/441573300), some (359935433/4906370000)),
   (some (3254552491/6389825700), some (118392571297/212994190000)),
   (some (8541776448944047/324801335655024090), some (248688102049336303/349958248885008660))] := by decide +kernel

def foldBox : Cert where
  blocks := [⟨[.const (1/58564), .const 1, .sub 2 0, .mul 3 3, .const 1, .sub 5 1, .mul 4 4, .mul 7 4, .const 1,
      .sub 9 8], [], false⟩]
  pre := [(some (1/100), some 1)]
  states := [some ([(some (1/100), some 1)], [1])]
  claims := [⟨0, 6, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩]
theorem foldBox_accepted : check foldBox = true := by decide +kernel
theorem foldBox_enclosures : enclosures foldBox =
  [(some (58563/58564), some (58563/58564)), (some (58519850599/1000000000000), some 1)] := by decide +kernel

def frictionWitness : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, 1/3, (-2/3), 4/3]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionWitness_accepted : check frictionWitness = true := by decide +kernel
theorem frictionWitness_enclosures : enclosures frictionWitness =
  [(some (1/3), some (1/3)), (some (4/3), some (4/3)), (some 0, some 0), (some 0, some 0),
   (some 0, some 0), (some 0, some 0), (some (4/3), some (4/3))] := by decide +kernel

def reversibleWitness : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [2, (-1), 0, 1, 2, 1, 0, 0, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem reversibleWitness_accepted : check reversibleWitness = true := by decide +kernel
theorem reversibleWitness_enclosures : enclosures reversibleWitness =
  [(some 0, some 0), (some 0, some 0), (some 5, some 5)] := by decide +kernel

def entropyClock : Cert where
  blocks := [⟨[.input 0 2, .input (-2) 2, .mul 2 2, .mul 1 3, .add 0 4], [⟨none, 0, [5]⟩], false⟩]
  pre := [(some 0, some 0)]
  states := [some ([(some 0, none)], [1])]
  claims := [⟨0, 4, some 0, none, false⟩, ⟨0, 0, some 0, none, false⟩]
theorem entropyClock_accepted : check entropyClock = true := by decide +kernel
theorem entropyClock_enclosures : enclosures entropyClock =
  [(some 0, some 8), (some 0, none)] := by decide +kernel

/-- Tampered: leakage raised above the sector loss. -/
def gridLeakAboveLoss : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 1/4, 1/2, 969447/200000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridLeakAboveLoss_faults : faults gridLeakAboveLoss = [4, 6] := by decide +kernel

/-- Tampered: decay rate raised by ten per cent. -/
def gridRateInflated : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 171/500, 19/1000, 20230553/100000000, 20084133/100000000, 1/2, (-197321/10000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridRateInflated_faults : faults gridRateInflated = [3, 6] := by decide +kernel

/-- Tampered: saturation multiplier made negative. -/
def gridNegativeMultiplier : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 20084133/100000000, (-1), (-87679/5000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridNegativeMultiplier_faults : faults gridNegativeMultiplier = [5, 6] := by decide +kernel

/-- Tampered: box extended past the certified tube. -/
def gridTubeWidened : Cert where
  blocks := [⟨[.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
      .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20], [], false⟩]
  pre := [(some 0, some (1/10)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
    (some (20230553/100000000), some (20230553/100000000)),
    (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10), (some (-1), some (-1/25))]
  states := [some ([(some 0, some (1/10)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
      (some (20230553/100000000), some (20230553/100000000)),
      (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10),
      (some (-1), some (-1/25))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
    ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩]
theorem gridTubeWidened_faults : faults gridTubeWidened = [3] := by decide +kernel

/-- Tampered: damping allowed to turn negative. -/
def gridNegativeDamping : Cert where
  blocks := [⟨[.input (-1) 10, .const (311/1000), .add 2 1, .const (1/100), .mul 4 3, .const 1, .sub 6 5, .mul 0 7], [⟨none, 0, [8]⟩], false⟩]
  pre := [(some 0, some (291/5000))]
  states := [some ([(some 0, some (291/5000))], [1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 0, none, some (291/5000), false⟩]
theorem gridNegativeDamping_faults : faults gridNegativeDamping = [0] := by decide +kernel

/-- Tampered: 3r/8 entered where Young's modulus r/3 belongs. -/
def latticeStiffnessForModulus : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [527/23040, 527/23040, 125/9216, 125/9216, 125/9216, 125/9216, 3/80]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeStiffnessForModulus_faults : faults latticeStiffnessForModulus = [7, 8, 9, 10, 11, 12, 13] := by decide +kernel

/-- Tampered: all volume on two axes, isotropic value kept. -/
def latticeTwoAxes : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [1/20, 1/20, 0, 0, 0, 0, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeTwoAxes_faults : faults latticeTwoAxes = [9, 10, 11, 12] := by decide +kernel

/-- Tampered: one bar family with negative volume. -/
def latticeNegativeBar : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [1/10, 1/10, (-1/10), 0, 0, 0, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeNegativeBar_faults : faults latticeNegativeBar = [3, 9, 10, 11, 12] := by decide +kernel

/-- Tampered: modulus range raised to the unperturbed bound. -/
def latticeBoxTooHigh : Cert where
  blocks := [⟨[.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
      .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
      .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
      .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
      .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36,
      .sub 41 6, .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47,
      .const (20449/390625), .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53,
      .add 44 46, .add 55 48, .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625),
      .mul 0 61, .const (169/625), .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67,
      .const (1/9), .mul 4 69, .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68,
      .add 75 70, .add 76 72, .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81,
      .const (2819041/3515625), .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87,
      .const (20449/390625), .mul 5 89, .add 80 82, .add 91 84, .add 92 86, .add 93 88, .add 94 90,
      .sub 95 6, .const (169/625), .mul 0 97, .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101,
      .const (2819041/3515625), .mul 3 103, .const (20449/390625), .mul 4 105, .const 1, .mul 5 107,
      .add 98 100, .add 109 102, .add 110 104, .add 111 106, .add 112 108, .sub 113 6, .add 0 1,
      .add 115 2, .add 116 3, .add 117 4, .add 118 5, .const (1/3), .mul 119 120, .sub 121 6], [], false⟩]
  pre := [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (1/30))]
  states := [some ([(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (1/30))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
    ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
    ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
    ⟨0, 122, some 0, none, false⟩]
theorem latticeBoxTooHigh_faults : faults latticeBoxTooHigh = [7, 8, 9, 10, 11, 12, 13] := by decide +kernel

/-- Tampered: work below the reversible minimum. -/
def ledgerPerpetual : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [9/5, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerPerpetual_faults : faults ledgerPerpetual = [5, 6] := by decide +kernel

/-- Tampered: pump efficiency above one. -/
def ledgerPumpGain : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 21/20, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerPumpGain_faults : faults ledgerPumpGain = [3] := by decide +kernel

/-- Tampered: pressure recovery above one. -/
def ledgerRecoveryGain : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 27829495/32432048, 51/50]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerRecoveryGain_faults : faults ledgerRecoveryGain = [4] := by decide +kernel

/-- Tampered: work above the minimum but below its own losses. -/
def ledgerHiddenLoss : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerHiddenLoss_faults : faults ledgerHiddenLoss = [5] := by decide +kernel

/-- Tampered: membrane area cut by thirty per cent. -/
def areaTooSmall : Cert := witness
  [.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1, .mul 13 4,
   .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3, .sub 19 22,
   .mul 2 23, .const 4, .mul 25 1, .mul 26 11, .add 17 27, .sub 24 28]
  [1, 1/4, 7/10, 924565953/1250000000, 7/5]
  [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 29, some 0, some 0, false⟩]
theorem areaTooSmall_faults : faults areaTooSmall = [3, 5] := by decide +kernel

/-- Tampered: load of the current ceiling. -/
def plateCeilingCurrent : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 72278122/15796273, 7536, 384805407/789813650000, 9/10, 384805407/5000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateCeilingCurrent_faults : faults plateCeilingCurrent = [3, 5] := by decide +kernel

/-- Tampered: kernel supremum understated by one per cent. -/
def plateSupremumCut : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 71385254/15796273, 7536, 384805407/789813650000, 9/10, 38095735293/500000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateSupremumCut_faults : faults plateSupremumCut = [4] := by decide +kernel

/-- Tampered: garnet wave filed under the argyrodite sign. -/
def pulseGarnet : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1]
  [1/10, (-1/2), 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 19, some 0, none, true⟩]
theorem pulseGarnet_faults : faults pulseGarnet = [4] := by decide +kernel

/-- Tampered: duty below one half filed as long duty. -/
def pulseShortAsLong : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1,
   .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27, .mul 2 2,
   .add 29 30, .mul 2 31, .mul 32 21, .const 3, .sub 19 34, .mul 0 35, .mul 33 25, .sub 36 37]
  [2/5, 0, 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩, ⟨0, 38, some 0, some 0, false⟩]
theorem pulseShortAsLong_faults : faults pulseShortAsLong = [4, 5] := by decide +kernel

/-- Tampered: fallback removed behind the guard. -/
def derateBypassed : Cert where
  blocks := [⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4, .const 0], branch false 7 6 (1, [0]) (2, [0]), false⟩,
    ⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4], [], false⟩,
    ⟨[], [⟨none, 1, [0]⟩], false⟩]
  pre := [(some 0, some (4177/50))]
  states := [some ([(some 0, some (4177/50))], [1]),
    some ([(some 0, some (46554867559559/558042500000))], [1]),
    some ([(some (46554867559559/558042500000), some (4177/50))], [1])]
  claims := [⟨1, 6, some 0, none, false⟩]
theorem derateBypassed_faults : faults derateBypassed = [0] := by decide +kernel

/-- Tampered: rates averaged as fast switching does. -/
def volcanoAveraged : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [5/2, 5/2, 1/4, 1/2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoAveraged_faults : faults volcanoAveraged = [8, 9, 10] := by decide +kernel

/-- Tampered: reverse product above the forward product. -/
def volcanoReversed : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [4, 1, 3, 2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoReversed_faults : faults volcanoReversed = [6, 9] := by decide +kernel

/-- Tampered: pulsed rate filed as an average of static rates. -/
def averagePulsed : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [3981449219/25000000000, 21018550781/25000000000, 30347825639/500000000000, 30347825639/500000000000,
   1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averagePulsed_faults : faults averagePulsed = [4, 5, 6] := by decide +kernel

/-- Tampered: time shares add up to more than one. -/
def averageOvertime : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [1/5, 9/10, 13533780403/25000000000000, 103664678251/10000000000000, 1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averageOvertime_faults : faults averageOvertime = [3, 7] := by decide +kernel

/-- Tampered: blend held to the window of the weaker parent. -/
def blendSynergy : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 16795/6341]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendSynergy_faults : faults blendSynergy = [6, 8] := by decide +kernel

/-- Tampered: share of one species above one. -/
def blendOvershare : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [6/5, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendOvershare_faults : faults blendOvershare = [2, 8] := by decide +kernel

/-- Tampered: negative capacity at the X-point. -/
def blendNegativeCapacity : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, (-9/10), 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendNegativeCapacity_faults : faults blendNegativeCapacity = [4, 5, 7] := by decide +kernel

/-- Tampered: one increasing rule along the whole field line. -/
def foldOneRule : Cert where
  blocks := [⟨[.const (1/58564), .const 1, .sub 2 0, .mul 3 3, .const 1, .sub 5 1, .mul 4 4, .mul 7 4, .const 1,
      .sub 9 8, .neg 10], [], false⟩]
  pre := [(some (1/100), some 1)]
  states := [some ([(some (1/100), some 1)], [1])]
  claims := [⟨0, 6, some 0, none, true⟩, ⟨0, 11, some 0, none, true⟩]
theorem foldOneRule_faults : faults foldOneRule = [2] := by decide +kernel

/-- Tampered: friction without the returned heat. -/
def frictionNoHeat : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, 1/3, 0, 0]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionNoHeat_faults : faults frictionNoHeat = [4] := by decide +kernel

/-- Tampered: negative friction. -/
def frictionNegative : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, (-1), 2, (-4)]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionNegative_faults : faults frictionNegative = [1, 2, 7] := by decide +kernel

/-- Tampered: damped oscillator run backwards. -/
def reversedOscillator : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [(-2), 3, (-4), 1, 2, 1, 0, 0, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem reversedOscillator_faults : faults reversedOscillator = [2] := by decide +kernel

/-- Tampered: steady motion with parallel gradients. -/
def alignedGradients : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [2, (-1), 0, 1, 2, 1, 1, 2, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem alignedGradients_faults : faults alignedGradients = [3] := by decide +kernel

/-- Tampered: friction range that includes a negative value. -/
def entropyLeak : Cert where
  blocks := [⟨[.input (-1/10) 2, .input (-2) 2, .mul 2 2, .mul 1 3, .add 0 4], [⟨none, 0, [5]⟩], false⟩]
  pre := [(some 0, some 0)]
  states := [some ([(some 0, none)], [1])]
  claims := [⟨0, 4, some 0, none, false⟩, ⟨0, 0, some 0, none, false⟩]
theorem entropyLeak_faults : faults entropyLeak = [0] := by decide +kernel

/-! GENERATED: programs end -/

end IR

/-! ## 7. From accepted programs back to the seven domains

An accepted box is a statement about every concrete state inside it. Read register by register, that
statement is exactly the domain of the matching certificate, so the certified margin follows. -/

namespace IR
section Readout
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem inj_lit (n : Nat) : inj (K := K) (no_index (OfNat.ofNat n) : Rat) = OfNat.ofNat n := by
  rw [show (OfNat.ofNat n : Rat) = (n : Rat) from rfl, inj_natCast]; exact (Semiring.ofNat_eq_natCast n).symm

def plain : Inst → Bool
  | .input _ _ => false
  | _ => true
/-- Value of an instruction when its operands are read by `g`. -/
def value (g : Nat → K) : Inst → K
  | .const c => inj c
  | .input lo _ => inj lo
  | .neg a => -g a
  | .add a b => g a + g b
  | .sub a b => g a - g b
  | .mul a b => g a * g b
  | .div a b => g a / g b
/-- Registers after a program without inputs. -/
def out : List Inst → List K → List K
  | [], env => env
  | i :: is, env => out is (env ++ [value (cget env) i])
/-- One register of the result, computed from the reversed program without building the others. -/
def reg (xs : List K) : Nat → List Inst → Nat → K
  | n + 1, i :: is, r => bif Nat.beq r n then value (reg xs n is) i else reg xs n is r
  | _, _, r => cget xs r

theorem exec_iff_out : ∀ {is : List Inst} {env ys : List K}, is.all plain = true → (Exec is env ys ↔ ys = out is env)
  | [], _, _, _ => Iff.rfl
  | i :: is, env, ys, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have v : ∀ x, Val env i x ↔ x = value (cget env) i := by
      intro x; cases i <;> first | exact Iff.rfl | (simp [plain] at h)
    simp only [Exec, v, exists_eq_left, out]; exact exec_iff_out h.2

theorem out_snoc (i : Inst) : ∀ (is : List Inst) (env : List K),
    out (is ++ [i]) env = out is env ++ [value (cget (out is env)) i]
  | [], _ => rfl
  | j :: is, env => out_snoc i is (env ++ [value (cget env) j])
theorem out_length : ∀ (is : List Inst) (env : List K), (out is env).length = is.length + env.length
  | [], env => by simp [out]
  | i :: is, env => by simp only [out, out_length is, List.length_append, List.length_cons, List.length_nil]; omega
theorem out_reg (xs : List K) : ∀ ris : List Inst, cget (out ris.reverse xs) = reg xs (ris.length + xs.length) ris
  | [] => by funext r; cases xs.length <;> simp [out, reg]
  | i :: ris => by
    have ih := out_reg xs ris
    funext r
    rw [List.reverse_cons, out_snoc, cget_snoc, out_length, ih, List.length_reverse,
      show (i :: ris).length + xs.length = ris.length + xs.length + 1 by simp only [List.length_cons]; omega, reg]
    by_cases e : r = ris.length + xs.length
    · rw [ite_eq_left e, e, Nat.beq_refl]; rfl
    · have : Nat.beq r (ris.length + xs.length) = false := by
        cases b : Nat.beq r (ris.length + xs.length) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true b) e
      rw [ite_eq_right e, this]; rfl

variable {C : Cert} {is ris : List Inst} {xs : List K}
/-- What an accepted straight program computes in every register that carries a claim. -/
theorem readout (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) {q : Claim} (hq : q ∈ C.claims) (h0 : q.block = 0) :
    Within q.lo q.hi q.strict (reg xs (ris.length + xs.length) ris q.reg) := by
  have := (box_sound h hB (reach_sound h (.init hx))).claims _ ((exec_iff_out s).2 rfl) q hq h0
  subst hr
  rw [← out_reg, List.reverse_reverse]; exact this
theorem read_nonneg (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, none, false⟩ ∈ C.claims) :
    0 ≤ reg xs (ris.length + xs.length) ris r := by
  have := (readout h hB s hr hx hq rfl).1 0 rfl
  simpa [inj_zero] using this
theorem read_pos (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, none, true⟩ ∈ C.claims) :
    0 < reg xs (ris.length + xs.length) ris r := by
  have := (readout h hB s hr hx hq rfl).1 0 rfl
  simpa [inj_zero] using this
theorem read_zero (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, some 0, false⟩ ∈ C.claims) :
    reg xs (ris.length + xs.length) ris r = 0 := by
  have a := (readout h hB s hr hx hq rfl).1 0 rfl
  have b := (readout h hB s hr hx hq rfl).2 0 rfl
  simp only [inj_zero, Bool.false_eq_true, ite_false] at a b
  exact Std.le_antisymm b a

/-- Grid: every state of the box obeys the decrease rule, so storage falls. -/
theorem grid_certified {V rate Q loss leak n Vdot : K} (h : InBox gridBox.pre [V, rate, Q, loss, leak, n, Vdot]) :
    gridCert.dom ⟨V, rate, Q, loss, leak, n, Vdot⟩ := by
  have c := read_nonneg gridBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ -Q - loss * n + leak * n - Vdot := c 13 (by simp [gridBox])
  have c2 : 0 ≤ Q - rate * V := c 14 (by simp [gridBox])
  have c3 : 0 ≤ loss - leak := c 15 (by simp [gridBox])
  have c4 : 0 ≤ n := c 5 (by simp [gridBox])
  refine ⟨?_, ?_, c4, ?_⟩ <;> simp only <;> grind
/-- Lattice: any relaxed modulus in the box passes the six loading tests. -/
theorem lattice_certified {v : Nat → K} {E : K} (h : InBox latticeBox.pre [v 0, v 1, v 2, v 3, v 4, v 5, E]) :
    latticeCert.dom ⟨6, v, dirA, dirB, E⟩ := by
  have c := read_nonneg latticeBox_accepted rfl rfl rfl h
  have c0 : 0 ≤ v 0 * inj 1 + v 1 * inj (1 / 9) + v 2 * inj (121 / 5625) + v 3 * inj (121 / 5625) +
    v 4 * inj (169 / 625) + v 5 * inj (169 / 625) - E := c 24 (by simp [latticeBox])
  have c1 : 0 ≤ v 0 * inj (1 / 9) + v 1 * inj 1 + v 2 * inj (169 / 625) + v 3 * inj (169 / 625) +
    v 4 * inj (121 / 5625) + v 5 * inj (121 / 5625) - E := c 42 (by simp [latticeBox])
  have c2 : 0 ≤ v 0 * inj (121 / 5625) + v 1 * inj (169 / 625) + v 2 * inj 1 + v 3 * inj (20449 / 390625) +
    v 4 * inj (2819041 / 3515625) + v 5 * inj (1 / 9) - E := c 60 (by simp [latticeBox])
  have c3 : 0 ≤ v 0 * inj (121 / 5625) + v 1 * inj (169 / 625) + v 2 * inj (20449 / 390625) + v 3 * inj 1 +
    v 4 * inj (1 / 9) + v 5 * inj (2819041 / 3515625) - E := c 78 (by simp [latticeBox])
  have c4 : 0 ≤ v 0 * inj (169 / 625) + v 1 * inj (121 / 5625) + v 2 * inj (2819041 / 3515625) + v 3 * inj (1 / 9) +
    v 4 * inj 1 + v 5 * inj (20449 / 390625) - E := c 96 (by simp [latticeBox])
  have c5 : 0 ≤ v 0 * inj (169 / 625) + v 1 * inj (121 / 5625) + v 2 * inj (1 / 9) + v 3 * inj (2819041 / 3515625) +
    v 4 * inj (20449 / 390625) + v 5 * inj 1 - E := c 114 (by simp [latticeBox])
  simp only [inj_div, inj_lit] at c0 c1 c2 c3 c4 c5
  refine ⟨dir_unit, ?_⟩
  apply forall_lt_six <;> simp only [trialEnergy, sum_six, dirA, dirB, trial] <;> grind

/-- Desalination, work: with hydraulic work and losses read off the balance, the ledger is lawful. -/
theorem ledger_certified {Wk X G p e : K} (h : InBox ledgerBox.pre [Wk, X, G, p, e]) :
    ledgerCert.dom ⟨Wk, p * Wk + e * X, X, G, p * Wk + e * X - X - G, p, e⟩ := by
  have c := read_nonneg ledgerBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ Wk := c 0 (by simp [ledgerBox])
  have c2 : 0 ≤ X := c 1 (by simp [ledgerBox])
  have c3 : 0 ≤ inj 1 - p := c 11 (by simp [ledgerBox])
  have c4 : 0 ≤ inj 1 - e := c 13 (by simp [ledgerBox])
  have c5 : 0 ≤ p * Wk + e * X - X - G := c 9 (by simp [ledgerBox])
  rw [inj_one] at c3 c4
  refine ⟨?_, ?_, ?_, ?_, c1, c2, c5⟩ <;> simp only <;> grind

/-- Desalination, area: every state of the box is feasible, so the area floor binds. -/
theorem area_certified {P R A G X : K} (h : InBox areaBox.pre [P, R, A, G, X]) : areaCert.dom ⟨P, R, A, G, X⟩ := by
  have c1 : 0 < A := read_pos areaBox_accepted rfl rfl rfl h 2 (by simp [areaBox])
  have c2 : 0 < R := read_pos areaBox_accepted rfl rfl rfl h 1 (by simp [areaBox])
  have c3 : 0 ≤ P * X * A - (G * A + R * X * X) := read_nonneg areaBox_accepted rfl rfl rfl h 11 (by simp [areaBox])
  refine ⟨c2, c1, ?_⟩; simp only; grind

/-- Battery, force balance: one weighted depth and one skin node. -/
theorem plate_certified {m load c k lim S : K} (h : InBox plateBox.pre [m, load, c, k, lim, S]) :
    (plateCert 1 1).dom ⟨fun _ => m, fun _ => load, fun _ => c, fun _ _ => k, lim, S, c⟩ := by
  have r := read_nonneg plateBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ m := r 0 (by simp [plateBox])
  have c2 : 0 ≤ c := r 2 (by simp [plateBox])
  have c3 : 0 ≤ lim - (load - k * c) := r 8 (by simp [plateBox])
  have c4 : 0 ≤ S - m * k := r 10 (by simp [plateBox])
  refine ⟨fun _ _ => c1, fun _ _ => c2, fun _ _ => ?_, ?_, fun _ _ => ?_⟩
  · simp only [kernelRoom, sum_one]; exact c4
  · simp only [sum_one]
  · simp only [crackRoom, sum_one]; exact c3

/-- Battery, long duty: the reserve of 3 holds on the whole box. -/
theorem long_pulse_certified {D r z : K} (h : InBox pulseLongBox.pre [D, r, z]) : longDutyCert.dom ⟨D, r, z⟩ := by
  have c := read_nonneg pulseLongBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ inj 1 - r := c 21 (by simp [pulseLongBox])
  have c2 : 0 ≤ z := c 2 (by simp [pulseLongBox])
  have c3 : 0 ≤ inj 2 * D - inj 1 := c 25 (by simp [pulseLongBox])
  rw [inj_one] at c1 c3; rw [inj_ofNat2] at c3
  refine ⟨?_, ?_, c2⟩ <;> simp only <;> grind

/-- Battery, short duty: no certificate family is needed, the checker bounds the rule directly. -/
theorem short_pulse_certified {D r z : K} (h : InBox pulseShortBox.pre [D, r, z]) : pulseRule ⟨D, r, z⟩ < 3 := by
  have c : 0 < inj 3 - ((inj 1 + z) * (inj 1 + z) * (inj 1 + z) - inj 1) * ((inj 1 - r) * (inj 1 - inj 2 * D) / D) :=
    read_pos pulseShortBox_accepted rfl rfl rfl h 19 (by simp [pulseShortBox])
  simp only [inj_lit] at c
  simp only [pulseRule]; grind

/-- Catalysis: the second forward rate is `k² / a`, so the product tie holds by construction. -/
theorem volcano_certified {a c d k : K} (h : InBox volcanoBox.pre [a, c, d, k]) :
    volcanoCert.dom ⟨a, k * k / a, c, d, k⟩ := by
  have hk : 0 < k := Std.lt_of_lt_of_le (inj_pos (a := 3 / 2) (by grind)) (h.2.2.2.2.2.2.1 _ rfl)
  have c1 : 0 < a := read_pos volcanoBox_accepted rfl rfl rfl h 0 (by simp [volcanoBox])
  have c2 : 0 < k * k / a := read_pos volcanoBox_accepted rfl rfl rfl h 5 (by simp [volcanoBox])
  have r := read_nonneg volcanoBox_accepted rfl rfl rfl h
  have c3 : 0 ≤ c := r 1 (by simp [volcanoBox])
  have c4 : 0 ≤ d := r 2 (by simp [volcanoBox])
  have c5 : 0 ≤ k * k - c * d := r 8 (by simp [volcanoBox])
  refine ⟨c1, c2, c3, c4, hk, ?_, ?_⟩ <;> simp only <;> grind

/-- Divertor: every blend of the box satisfies the hull certificate. -/
theorem blend_certified {w A B A' B' ρ : K} (h : InBox blendBox.pre [w, A, B, A', B', ρ]) :
    blendCert.dom ⟨w, A, B, A', B', ρ⟩ := by
  have r := read_nonneg blendBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ w := r 0 (by simp [blendBox])
  have c2 : 0 ≤ inj 1 - w := r 7 (by simp [blendBox])
  have c3 : 0 < A' := read_pos blendBox_accepted rfl rfl rfl h 3 (by simp [blendBox])
  have c4 : 0 < B' := read_pos blendBox_accepted rfl rfl rfl h 4 (by simp [blendBox])
  have c5 : 0 ≤ ρ * A' - A := r 12 (by simp [blendBox])
  have c6 : 0 ≤ ρ * B' - B := r 14 (by simp [blendBox])
  rw [inj_one] at c2
  refine ⟨c1, ?_, c3, c4, ?_, ?_⟩ <;> simp only <;> grind

/-- Divertor fold: the requirement at the target stays below its X-point value, and so does every height
of the box above the X-point. -/
theorem fold_certified {y : K} (h : InBox foldBox.pre [y]) :
    legRequirement7 (0 : K) < 1 ∧ upperRequirement7 y < 1 := by
  have c1 : 0 < inj (K := K) 1 - inj (1 / 58564) := read_pos foldBox_accepted rfl rfl rfl h 6 (by simp [foldBox])
  have c2 : 0 < inj 1 - (inj 1 - y) * (inj 1 - y) * ((inj 1 - y) * (inj 1 - y)) * ((inj 1 - y) * (inj 1 - y)) :=
    read_pos foldBox_accepted rfl rfl rfl h 10 (by simp [foldBox])
  simp only [inj_div, inj_lit] at c1 c2
  constructor
  · simp only [legRequirement7]; grind
  · simp only [upperRequirement7]; grind

/-- Friction and heat exchange between momentum and entropy: signs and two null equations make it lawful. -/
def frictionState (q p a b d : K) : MetriState K :=
  ⟨oscJ, fun | 1, 1 => a | 1, 2 => b | 2, 1 => b | 2, 2 => d | _, _ => 0, vec3 q p 1, vec3 0 0 1⟩
theorem friction_lawful {q p a b d : K} (ha : 0 ≤ a) (n1 : a * p + b = 0) (n2 : b * p + d = 0) :
    (frictionState q p a b d).Lawful 3 := by
  refine ⟨?_, ?_, fun x => ?_, ?_, ?_⟩
  · apply forall_lt_three₂ <;> simp only [frictionState, oscJ] <;> grind
  · apply forall_lt_three₂ <;> simp only [frictionState]
  · have e : dot 3 x (app 3 (frictionState q p a b d).M x) = a * ((x 1 - p * x 2) * (x 1 - p * x 2)) := by
      simp only [dot, app, sum_three, frictionState]; grind
    rw [e]; exact mul_nonneg ha (sq_nonneg _)
  · apply forall_lt_three <;> simp only [app, sum_three, frictionState, oscJ, vec3] <;> grind
  · apply forall_lt_three <;> simp only [app, sum_three, frictionState, vec3] <;> grind
/-- Generic systems: the accepted witness is a lawful state, hence produces entropy and keeps energy. -/
theorem friction_certified :
    (genericCert (K := K) 3).dom (frictionState (inj 1) (inj 2) (inj (1 / 3)) (inj (-2 / 3)) (inj (4 / 3))) := by
  have h : InBox frictionWitness.pre [inj (K := K) 1, inj 2, inj (1 / 3), inj (-2 / 3), inj (4 / 3)] :=
    inBox_point [1, 2, 1 / 3, -2 / 3, 4 / 3]
  have z := read_zero frictionWitness_accepted rfl rfl rfl h
  exact friction_lawful (read_nonneg frictionWitness_accepted rfl rfl rfl h 2 (by simp [frictionWitness, witness]))
    (z 11 (by simp [frictionWitness, witness])) (z 13 (by simp [frictionWitness, witness]))

/-! ### Loops: bounds for all time -/

/-- Grid tube: whatever extra damping each step picks, the storage never leaves the tube. -/
theorem tube_forever {V : K} (r : Reach gridTube 0 [V]) : 0 ≤ V ∧ V ≤ inj (291 / 5000) := by
  obtain ⟨box, ks, e, b⟩ := reach_sound gridTube_accepted r
  simp only [gridTube, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := b.1 0 rfl
  rw [inj_zero] at this
  exact ⟨this, b.2.1 _ rfl⟩
/-- Entropy clock: whatever friction and momentum each step picks, the entropy never drops below its start. -/
theorem clock_forever {S : K} (r : Reach entropyClock 0 [S]) : 0 ≤ S := by
  obtain ⟨box, ks, e, b⟩ := reach_sound entropyClock_accepted r
  simp only [entropyClock, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := b.1 0 rfl
  rwa [inj_zero] at this
/-- Battery guard: every current that reaches the working block respects the force budget. -/
theorem guard_forever {j : K} (r : Reach derateGuard 1 [j]) :
    0 ≤ inj (5182891519 / 625000000) - inj (223217 / 40250) * (j - inj (8193 / 100)) := by
  have g := box_sound derateGuard_accepted (B := ⟨_, _, _⟩) rfl (reach_sound derateGuard_accepted r)
  have c := (g.claims _ ((exec_iff_out rfl).2 rfl) ⟨1, 6, some 0, none, false⟩ (by simp [derateGuard]) rfl).1 0 rfl
  simp only [inj_zero, Bool.false_eq_true, ite_false] at c
  have q := congrFun (out_reg [j] [.sub 5 4, .const (5182891519 / 625000000), .mul 3 2, .const (223217 / 40250),
    .sub 0 1, .const (8193 / 100)]) 6
  exact Std.le_trans c (Std.le_of_eq q)

/-- A point witness with a reported fault has a division by zero or a claim that is false there. -/
theorem fault_has_culprit {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) (h : faults (witness is pt qs) ≠ []) :
    ¬Defined is (pt.map (inj (K := K))) ∨
      ∃ ys, Exec is (pt.map (inj (K := K))) ys ∧ ∃ q, q ∈ qs ∧ ¬q.Holds ys :=
  (witness_rejected_iff f hq).1 (Bool.eq_false_iff.2 fun k => h ((faults_nil_iff _).2 k))

/-! ### An interpreted program as a certificate -/

/-- The divertor program itself, read as a `UniversalCert` on its register files. -/
def blendInterpreted : UniversalCert K (List K) :=
  toUniversal blendBox_accepted (i := 0) rfl ⟨19, 10, [0, 7], [12, 14]⟩ (by
    simp [Layout.claims, blendBox]) rfl 0 (by
    intro xs ys hx hy
    obtain ⟨box, ks, e, b⟩ := hx
    simp only [blendBox, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    match xs, b with
    | [w, A, B, A', B', ρ], b =>
      have d := blend_certified b
      have s : 0 < w * A' + (1 - w) * B' := blendCert.scale_pos _ d
      have o := fun r => congrFun (out_reg [w, A, B, A', B', ρ] [.sub 5 18, .div 17 10, .add 15 16, .mul 7 2, .mul 0 1,
        .sub 13 2, .mul 5 4, .sub 11 1, .mul 5 3, .add 8 9, .mul 7 4, .mul 0 3, .sub 6 0, .const 1]) r
      rw [(exec_iff_out rfl).1 hy]
      show cget _ 10 * (cget _ 19 - 0) = sum 2 _
      rw [sum_two]
      show cget _ 10 * (cget _ 19 - 0) = cget _ 0 * cget _ 12 + cget _ 7 * cget _ 14
      have o10 : cget _ 10 = w * A' + (inj 1 - w) * B' := o 10
      have o19 : cget _ 19 = ρ - (w * A + (inj 1 - w) * B) / (w * A' + (inj 1 - w) * B') := o 19
      have o0 : cget _ 0 = w := o 0
      have o7 : cget _ 7 = inj 1 - w := o 7
      have o12 : cget _ 12 = ρ * A' - A := o 12
      have o14 : cget _ 14 = ρ * B' - B := o 14
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at o10 o19 o0 o7 o12 o14
      rw [o10, o19, o0, o7, o12, o14, inj_one]; grind)
end Readout
end IR

end UniversalCertUnification
