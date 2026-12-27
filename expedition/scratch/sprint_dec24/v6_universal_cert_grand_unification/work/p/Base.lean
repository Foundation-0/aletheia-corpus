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

end UniversalCertUnification
