import ExactRing

/-!
# Four deletions: force, background time, one-signed interaction, closed orbits

Every statement holds in an arbitrary linearly ordered commutative ring or field `K`, so it
applies to the rational and to the real numbers. Vectors are functions `Nat → K` of which the
first `n` entries matter. Order is assumed decidable only where a proof splits on a sign.
No theorem uses the choice principle.
-/

open Lean.Grind ExactRing
open Std (LawfulOrderLT IsLinearOrder)

namespace AxiomDeletion
universe u

/-! ## Finite sums, vectors and matrices -/

section Algebra
variable {K : Type u} [CommRing K] {n : Nat}

/-- `f 0 + ... + f (n-1)`. -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sum n f + f n

/-- The Euclidean pairing of two vectors with `n` entries. -/
def dot (n : Nat) (x y : Nat → K) : K := sum n fun i => x i * y i
/-- A matrix applied to a vector. -/
def app (n : Nat) (M : Nat → Nat → K) (x : Nat → K) : Nat → K :=
  fun i => sum n fun j => M i j * x j
/-- The first `n` entries vanish. -/
def Null (n : Nat) (x : Nat → K) : Prop := ∀ i, i < n → x i = 0
def Sym (n : Nat) (M : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → M i j = M j i
def Skew (n : Nat) (J : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → J i j = -J j i
/-- Positive semidefinite: every quadratic value is nonnegative. -/
def PSD [LE K] (n : Nat) (M : Nat → Nat → K) : Prop := ∀ x, 0 ≤ dot n x (app n M x)
/-- `trace (A B)`, the divergence of the linear field `x ↦ A (B x)`. -/
def trace (n : Nat) (A B : Nat → Nat → K) : K := sum n fun i => sum n fun j => A i j * B j i
/-- Kronecker delta. -/
def unit (i j : Nat) : K := if i = j then 1 else 0

theorem sum_congr {f g : Nat → K} : ∀ {n}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
      show sum n f + f n = sum n g + g n
      rw [sum_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sum_zero : ∀ n, sum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by show sum n _ + 0 = 0; rw [sum_zero n]; xring

theorem sum_comb (a b : K) (f g : Nat → K) :
    ∀ n, sum n (fun i => a * f i + b * g i) = a * sum n f + b * sum n g
  | 0 => by show (0 : K) = a * 0 + b * 0; xring
  | n + 1 => by
      show sum n _ + (a * f n + b * g n) = a * (sum n f + f n) + b * (sum n g + g n)
      rw [sum_comb a b f g n]; xring

theorem sum_mul (a : K) (f : Nat → K) (n : Nat) : sum n (fun i => a * f i) = a * sum n f := by
  have h := sum_comb a 0 f f n
  rw [show a * sum n f = a * sum n f + 0 * sum n f by xring, ← h]
  exact sum_congr fun i _ => by xring

theorem sum_add (f g : Nat → K) (n : Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  have h := sum_comb 1 1 f g n
  rw [show sum n f + sum n g = 1 * sum n f + 1 * sum n g by xring, ← h]
  exact sum_congr fun i _ => by xring

theorem sum_comm (f : Nat → Nat → K) (m : Nat) :
    ∀ n, sum n (fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j
  | 0 => (sum_zero m).symm
  | n + 1 => by
      show sum n _ + sum m (fun j => f n j) = sum m fun j => sum n (fun i => f i j) + f n j
      rw [sum_comm f m n, ← sum_add]

theorem sum_unit (x : Nat → K) (i : Nat) :
    ∀ n, sum n (fun j => unit i j * x j) = if i < n then x i else 0
  | 0 => rfl
  | n + 1 => by
      show sum n _ + unit i n * x n = _
      rw [sum_unit x i n]; unfold unit
      rcases Nat.lt_trichotomy i n with h | h | h
      · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_right (Nat.ne_of_lt h)]; xring
      · rw [h, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n), ite_eq_left rfl]; xring
      · rw [ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.not_lt_of_le h), ite_eq_right (Nat.ne_of_gt h)]
        xring

theorem dot_congr {x y x' y' : Nat → K} (h : ∀ i, i < n → x i = x' i)
    (k : ∀ i, i < n → y i = y' i) : dot n x y = dot n x' y' :=
  sum_congr fun i hi => by rw [h i hi, k i hi]

theorem dot_comm (x y : Nat → K) : dot n x y = dot n y x :=
  sum_congr fun i _ => mul_comm (x i) (y i)

theorem dot_comb (a b : K) (x y z : Nat → K) :
    dot n (fun i => a * x i + b * y i) z = a * dot n x z + b * dot n y z :=
  (sum_congr fun i _ => by xring).trans (sum_comb a b (fun i => x i * z i) (fun i => y i * z i) n)

theorem dot_comb_right (a b : K) (x y z : Nat → K) :
    dot n z (fun i => a * x i + b * y i) = a * dot n z x + b * dot n z y := by
  rw [dot_comm, dot_comb, dot_comm x, dot_comm y]

theorem dot_smul (a : K) (x z : Nat → K) : dot n (fun i => a * x i) z = a * dot n x z :=
  (sum_congr fun i _ => by xring).trans (sum_mul a (fun i => x i * z i) n)

theorem dot_null {x : Nat → K} (h : Null n x) (y : Nat → K) : dot n x y = 0 :=
  (sum_congr fun i hi => by rw [h i hi]; xring).trans (sum_zero n)

theorem dot_unit {i : Nat} (hi : i < n) (x : Nat → K) : dot n (unit i) x = x i :=
  (sum_unit x i n).trans (ite_eq_left hi)

theorem app_congr (M : Nat → Nat → K) {x y : Nat → K} (h : ∀ i, i < n → x i = y i) (i : Nat) :
    app n M x i = app n M y i := sum_congr fun j hj => by rw [h j hj]

theorem app_comb (M : Nat → Nat → K) (a b : K) (x y : Nat → K) (i : Nat) :
    app n M (fun j => a * x j + b * y j) i = a * app n M x i + b * app n M y i :=
  (sum_congr fun j _ => by xring).trans
    (sum_comb a b (fun j => M i j * x j) (fun j => M i j * y j) n)

theorem app_smul (M : Nat → Nat → K) (a : K) (x : Nat → K) (i : Nat) :
    app n M (fun j => a * x j) i = a * app n M x i :=
  (sum_congr fun j _ => by xring).trans (sum_mul a (fun j => M i j * x j) n)

theorem app_null (M : Nat → Nat → K) {x : Nat → K} (h : Null n x) (i : Nat) :
    app n M x i = 0 :=
  (sum_congr fun j hj => by rw [h j hj]; xring).trans (sum_zero n)

theorem app_unit (M : Nat → Nat → K) {j : Nat} (hj : j < n) (i : Nat) :
    app n M (unit j) i = M i j :=
  (sum_congr fun k _ => mul_comm (M i k) (unit j k)).trans (dot_unit hj (M i))

/-- Moving a matrix across the pairing transposes it. -/
theorem adjoint (M : Nat → Nat → K) (x y : Nat → K) :
    dot n x (app n M y) = dot n (app n (fun i j => M j i) x) y := by
  have l : dot n x (app n M y) = sum n fun i => sum n fun j => x i * (M i j * y j) :=
    sum_congr fun i _ => (sum_mul (x i) (fun j => M i j * y j) n).symm
  have r : dot n (app n (fun i j => M j i) x) y =
      sum n fun j => sum n fun i => x i * (M i j * y j) :=
    sum_congr fun j _ => by
      show sum n (fun i => M i j * x i) * y j = _
      rw [mul_comm, ← sum_mul]; exact sum_congr fun i _ => by xring
  rw [l, r, sum_comm]

theorem sym_adjoint {M : Nat → Nat → K} (h : Sym n M) (x y : Nat → K) :
    dot n x (app n M y) = dot n (app n M x) y := by
  rw [adjoint]
  exact dot_congr (fun i hi => sum_congr fun j hj => by
    show M j i * x j = _; rw [h j i hj hi]) fun _ _ => rfl

theorem skew_adjoint {J : Nat → Nat → K} (h : Skew n J) (x y : Nat → K) :
    dot n x (app n J y) = -dot n (app n J x) y := by
  rw [adjoint, show -dot n (app n J x) y = (-1 : K) * dot n (app n J x) y by xring, ← dot_smul]
  exact dot_congr (fun i hi => by
    rw [← app_smul]; exact sum_congr fun j hj => by
      show J j i * x j = _; rw [h j i hj hi]; xring) fun _ _ => rfl

/-- A symmetric rank-one matrix acts by projection onto its axis. -/
theorem app_rank_one (c : K) (F x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * F j)) x i = c * dot n F x * F i := by
  have h := sum_mul (c * F i) (fun j => F j * x j) n
  rw [show c * dot n F x * F i = c * F i * dot n F x by xring]
  exact (sum_congr fun j _ => by xring).trans h

/-- An elementary skew matrix `c (F uᵀ - u Fᵀ)`. -/
theorem app_wedge (c : K) (F w x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * w j - w i * F j)) x i =
      c * (dot n w x * F i - dot n F x * w i) := by
  have h := sum_comb (c * F i) (-(c * w i)) (fun j => w j * x j) (fun j => F j * x j) n
  rw [show c * (dot n w x * F i - dot n F x * w i) =
    c * F i * dot n w x + -(c * w i) * dot n F x by xring]
  exact (sum_congr fun j _ => by xring).trans h

theorem sum_three (f : Nat → K) : sum 3 f = f 0 + f 1 + f 2 := by
  show 0 + f 0 + f 1 + f 2 = _; xring
theorem sum_two (f : Nat → K) : sum 2 f = f 0 + f 1 := by
  show 0 + f 0 + f 1 = _; xring

theorem lt_three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, i < 3 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | n + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

theorem lt_two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, i < 2 → P i
  | 0, _ => h0
  | 1, _ => h1
  | n + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 n))

/-- The cross product `x × b`, extended by zero. -/
def cross (x b : Nat → K) : Nat → K
  | 0 => x 1 * b 2 - x 2 * b 1
  | 1 => x 2 * b 0 - x 0 * b 2
  | 2 => x 0 * b 1 - x 1 * b 0
  | _ => 0

theorem cross_zero (x b : Nat → K) : cross x b 0 = x 1 * b 2 - x 2 * b 1 := rfl
theorem cross_one (x b : Nat → K) : cross x b 1 = x 2 * b 0 - x 0 * b 2 := rfl
theorem cross_two (x b : Nat → K) : cross x b 2 = x 0 * b 1 - x 1 * b 0 := rfl

theorem dot_three (x y : Nat → K) : dot 3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 :=
  sum_three _

/-- On vectors orthogonal to `b`, crossing twice with `b` multiplies by `-|b|²`. -/
theorem cross_cross_cross (e b : Nat → K) :
    ∀ i, i < 3 → cross (cross (cross e b) b) b i = -dot 3 b b * cross e b i := by
  rw [dot_three]
  refine lt_three ?_ ?_ ?_ <;> simp only [cross_zero, cross_one, cross_two] <;> xring

end Algebra

/-! ## Positivity and the kernel lemma shared by every clock in this file -/

section Positivity
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

omit [DecidableLE K] in
theorem sum_nonneg {f : Nat → K} : ∀ {n}, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sum n f
  | 0, _ => le_refl 0
  | n + 1, h => add_nonneg (sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

theorem sum_eq_zero {f : Nat → K} :
    ∀ {n}, (∀ i, i < n → 0 ≤ f i) → sum n f = 0 → ∀ i, i < n → f i = 0
  | 0, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, h0 => fun i hi => by
      have hs := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
      have hn := h n (Nat.lt_succ_self n)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | k
      · exact sum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)) (zero_of_add_zero hs hn h0) i k
      · rw [k]; exact zero_of_add_zero hn hs ((add_comm _ _).trans h0)

theorem dot_self_nonneg (x : Nat → K) : 0 ≤ dot n x x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem null_of_dot_self {x : Nat → K} (h : dot n x x = 0) : Null n x := fun i hi =>
  eq_zero_of_mul_self (le_of_eq (sum_eq_zero (fun i _ => mul_self_nonneg (x i)) h i hi))

/-- For a symmetric positive semidefinite matrix a vanishing quadratic value forces the vector
into the kernel. This single lemma governs every clock that can stop in this file. -/
theorem psd_null_imp_kernel {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M) {x : Nat → K}
    (h : dot n x (app n M x) = 0) : Null n (app n M x) := by
  let y := app n M x
  let Y := dot n y y
  let Q := dot n y (app n M y)
  have hQ : 0 ≤ Q := hp y
  have hq := hp fun i => (Q + 1) * x i + -Y * y i
  have e : dot n (fun i => (Q + 1) * x i + -Y * y i)
      (app n M fun i => (Q + 1) * x i + -Y * y i) = -(Y * Y * (Q + 1 + 1)) := by
    rw [dot_congr (fun _ _ => rfl) fun i _ => app_comb M (Q + 1) (-Y) x y i,
      dot_comb, dot_comb_right, dot_comb_right, h, sym_adjoint hs x y]
    show (Q + 1) * ((Q + 1) * 0 + -Y * Y) + -Y * ((Q + 1) * Y + -Y * Q) = _
    xring
  rw [e] at hq
  have hpos : 0 < Q + 1 + 1 := by
    rw [show Q + 1 + 1 = 1 + (Q + 1) by xring]
    exact add_pos_of_pos one_pos (add_nonneg hQ (le_of_lt one_pos))
  have hY : 0 ≤ (Q + 1 + 1) * -(Y * Y) := by
    rw [show (Q + 1 + 1) * -(Y * Y) = -(Y * Y * (Q + 1 + 1)) by xring]; exact hq
  exact null_of_dot_self (eq_zero_of_mul_self (nonpos_of_neg (nonneg_of_mul_nonneg hpos hY)))

theorem psd_null_iff_kernel {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M) (x : Nat → K) :
    dot n x (app n M x) = 0 ↔ Null n (app n M x) :=
  ⟨psd_null_imp_kernel hs hp, fun h => by rw [dot_comm]; exact dot_null h x⟩

/-- Cauchy-Schwarz for a possibly degenerate mobility. -/
theorem psd_cauchy_schwarz {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M) (x y : Nat → K) :
    dot n x (app n M y) * dot n x (app n M y) ≤
      dot n x (app n M x) * dot n y (app n M y) := by
  let P := dot n x (app n M x)
  let Q := dot n y (app n M y)
  let B := dot n x (app n M y)
  show B * B ≤ P * Q
  rcases eq_or_ne Q 0 with h | h
  · have hk := psd_null_imp_kernel hs hp h
    have hB : B = 0 := (dot_comm _ _).trans (dot_null hk x)
    rw [hB, h]; exact le_of_eq (by xring)
  · have hq := hp fun i => Q * x i + -B * y i
    have hyx : dot n y (app n M x) = B := (sym_adjoint hs y x).trans (dot_comm _ _)
    have e : dot n (fun i => Q * x i + -B * y i) (app n M fun i => Q * x i + -B * y i) =
        Q * (P * Q - B * B) := by
      rw [dot_congr (fun _ _ => rfl) fun i _ => app_comb M Q (-B) x y i,
        dot_comb, dot_comb_right, dot_comb_right, hyx]
      show Q * (Q * P + -B * B) + -B * (Q * B + -B * Q) = _
      xring
    rw [e] at hq
    exact le_iff.2 (nonneg_of_mul_nonneg (lt_of_le_of_ne (hp y) fun k => h k.symm) hq)

theorem cauchy_schwarz (x y : Nat → K) :
    dot n x y * dot n x y ≤ dot n x x * dot n y y := by
  have h1 : ∀ z : Nat → K, ∀ i, i < n → app n unit z i = z i := fun z i hi => dot_unit hi z
  have hs : Sym n (unit (K := K)) := fun i j _ _ => by
    unfold unit
    exact if h : i = j then by rw [ite_eq_left h, ite_eq_left h.symm]
      else by rw [ite_eq_right h, ite_eq_right fun k => h k.symm]
  have hp : PSD n (unit (K := K)) := fun z => by
    rw [dot_congr (fun _ _ => rfl) (h1 z)]; exact dot_self_nonneg z
  have h := psd_cauchy_schwarz hs hp x y
  rw [dot_congr (fun _ _ => rfl) (h1 y), dot_congr (fun _ _ => rfl) (h1 x),
    dot_congr (fun _ _ => rfl) (h1 y)] at h
  exact h

theorem eq_zero_of_eq_neg {a : K} (h : a = -a) : a = 0 := by
  have : (2 : K) * a = 0 := by xlc [(1 : K) • h]
  exact (mul_eq_zero this).resolve_left (ne_of_gt two_pos)

theorem skew_self {J : Nat → Nat → K} (h : Skew n J) (x : Nat → K) :
    dot n x (app n J x) = 0 :=
  eq_zero_of_eq_neg ((skew_adjoint h x x).trans (by rw [dot_comm]))

end Positivity

/-! ## Deletion 1: force. Equilibrium geometry and what it cannot do

A gradient flow is `ẋ = -M ∇V` with `M` symmetric positive semidefinite. Here `g` is the
value of `∇V` at a state, and `H` is a constant Hessian, so `∇V = H x` for a quadratic `V`.
-/

section Equilibrium
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

/-- The pull along every direction tangent to a slice with normal `ν` vanishes exactly when
the potential gradient `g` is parallel to `ν`. -/
theorem slice_tangential_pull_zero_iff {g ν : Nat → K} (hν : dot n ν ν ≠ 0) :
    (∀ t, dot n ν t = 0 → dot n g t = 0) ↔
      ∀ i, i < n → dot n ν ν * g i = dot n g ν * ν i := by
  constructor
  · intro h
    let t : Nat → K := fun i => dot n ν ν * g i + -dot n g ν * ν i
    have ht : dot n ν t = 0 := by
      show dot n ν (fun i => dot n ν ν * g i + -dot n g ν * ν i) = 0
      rw [dot_comb_right, dot_comm ν g]; xring
    have htt : dot n t t = 0 := by
      show dot n (fun i => dot n ν ν * g i + -dot n g ν * ν i) t = 0
      rw [dot_comb, h t ht, ht]; xring
    intro i hi
    have : dot n ν ν * g i + -dot n g ν * ν i = 0 := null_of_dot_self htt i hi
    xlc [(1 : K) • this]
  · intro h t ht
    have hg : dot n (fun i => dot n ν ν * g i) t = dot n (fun i => dot n g ν * ν i) t :=
      dot_congr h fun _ _ => rfl
    rw [dot_smul, dot_smul, ht, mul_zero] at hg
    exact (mul_eq_zero hg).resolve_left hν

/-- A flat sheet at height `R` above the centre of a central field `g = φ x` feels a tangential
pull at every offset `ρ ≠ 0`. Only the foot point, or a curved equipotential, is free of it. -/
theorem flat_sheet_tangential_pull {ν t : Nat → K} {φ R ρ : K} (h : dot n ν t = 0)
    (ht : dot n t t ≠ 0) (hφ : φ ≠ 0) :
    dot n (fun i => φ * (R * ν i + ρ * t i)) t = 0 ↔ ρ = 0 := by
  rw [dot_smul, dot_comb, h]
  constructor
  · intro k
    have k' := (mul_eq_zero k).resolve_left hφ
    rw [show R * 0 + ρ * dot n t t = ρ * dot n t t by xring] at k'
    exact (mul_eq_zero k').resolve_right ht
  · intro k; rw [k]; xring

/-- Zero tangential pull does not mean weightless: all of the pull is then normal. -/
theorem slice_pull_is_all_normal {g ν : Nat → K} (hν : dot n ν ν ≠ 0)
    (h : ∀ t, dot n ν t = 0 → dot n g t = 0) :
    dot n g ν * dot n g ν = dot n g g * dot n ν ν := by
  have k := (slice_tangential_pull_zero_iff hν).1 h
  have e : dot n (fun i => dot n ν ν * g i) g = dot n (fun i => dot n g ν * ν i) g :=
    dot_congr k fun _ _ => rfl
  rw [dot_smul, dot_smul, dot_comm ν g] at e
  xlc [(-1 : K) • e]

/-- Dissipated power `gᵀ M g` is zero exactly when the gradient flow is at rest.
A static equilibrium field therefore costs no power, and a powerless gradient flow is static. -/
theorem gradient_flow_powerless_iff_static {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M)
    (g : Nat → K) : dot n g (fun i => -app n M g i) = 0 ↔ Null n fun i => -app n M g i := by
  have e : dot n g (fun i => -app n M g i) = -dot n g (app n M g) := by
    rw [dot_comm, show -dot n g (app n M g) = (-1 : K) * dot n (app n M g) g by
      rw [dot_comm]; xring, ← dot_smul]
    exact dot_congr (fun i _ => by xring) fun _ _ => rfl
  rw [e]
  constructor
  · intro h i hi
    have h0 : dot n g (app n M g) = 0 := by xlc [(-1 : K) • h]
    show -app n M g i = 0
    rw [psd_null_imp_kernel hs hp h0 i hi]; xring
  · intro h
    have h0 : Null n (app n M g) := fun i hi => by xlc [(-1 : K) • h i hi]
    rw [dot_comm, dot_null h0]; xring

/-- Main obstruction. If `A = -M H` with `M` symmetric positive semidefinite and `H`
symmetric, then `A² x = -w x` with `w > 0` forces `x = 0`. No gradient flow of a quadratic
potential contains an undamped rotating plane, in any dimension, even if `M` is degenerate. -/
theorem gradient_flow_has_no_rotation {M H : Nat → Nat → K} {w : K} {x : Nat → K}
    (hM : Sym n M) (hp : PSD n M) (hH : Sym n H) (hw : 0 < w)
    (h : ∀ i, i < n → app n M (app n H (app n M (app n H x))) i = -w * x i) : Null n x := by
  let z := app n H x
  let y := app n M z
  let v := app n H y
  have hv : dot n v (app n M v) = -(w * dot n z (app n M z)) := by
    have a : dot n v (app n M v) = dot n (fun i => -w * x i) v := by
      rw [dot_comm]; exact dot_congr h fun _ _ => rfl
    have b : dot n x v = dot n z y := sym_adjoint hH x y
    rw [a, dot_smul, b]; show -w * dot n z y = -(w * dot n z y); xring
  have hz0 : w * dot n z (app n M z) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (le_of_lt hw) (hp z))
    exact le_comb (hp v) (comb_cons (-1) hv rfl) (by xring)
  have hy : Null n y :=
    psd_null_imp_kernel hM hp ((mul_eq_zero hz0).resolve_left (ne_of_gt hw))
  intro i hi
  have h1 := h i hi
  rw [app_null M (fun j _ => app_null H hy j) i] at h1
  have h2 : w * x i = 0 := by xlc [(1 : K) • h1]
  exact (mul_eq_zero h2).resolve_left (ne_of_gt hw)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The magnetic law does no work, for every velocity. -/
theorem magnetic_law_powerless (v b : Nat → K) : dot 3 (cross v b) v = 0 := by
  rw [dot_three, cross_zero, cross_one, cross_two]; xring

/-- No-go for the magnetic law and for precession: if `v ↦ v × b` equals `-M H v` for a
symmetric positive semidefinite `M` and a symmetric `H`, then `b = 0`. -/
theorem magnetic_law_not_gradient {M H : Nat → Nat → K} {b : Nat → K}
    (hM : Sym 3 M) (hp : PSD 3 M) (hH : Sym 3 H)
    (h : ∀ v : Nat → K, ∀ i, i < 3 → cross v b i = -app 3 M (app 3 H v) i) : Null 3 b := by
  -- on the image of `· × b`, applying the law twice multiplies by `-|b|²`
  rcases eq_or_ne (dot 3 b b) 0 with hb | hb
  · exact null_of_dot_self hb
  have key : ∀ e : Nat → K, Null 3 (cross e b) := by
    intro e
    refine gradient_flow_has_no_rotation (w := dot 3 b b) hM hp hH
      (lt_of_le_of_ne (dot_self_nonneg b) fun k => hb k.symm) fun i hi => ?_
    let v := cross e b
    have h1 : ∀ j, j < 3 → app 3 M (app 3 H v) j = -1 * cross v b j := fun j hj => by
      xlc [(1 : K) • h v j hj]
    have h2 : app 3 M (app 3 H (app 3 M (app 3 H v))) i =
        -1 * app 3 M (app 3 H (cross v b)) i := by
      rw [← app_smul]
      refine app_congr M (fun j _ => ?_) i
      rw [← app_smul]; exact app_congr H h1 j
    have h3 := h (cross v b) i hi
    have h4 : cross (cross v b) b i = -dot 3 b b * v i := cross_cross_cross e b i hi
    show app 3 M (app 3 H (app 3 M (app 3 H v))) i = -dot 3 b b * v i
    rw [h2]; xlc [(-1 : K) • h3; (1 : K) • h4]
  have e0 := key (unit 0)
  have e1 := key (unit 1)
  refine lt_three ?_ ?_ ?_
  · have := e1 2 (by decide)
    have k : (0 : K) * b 1 - 1 * b 0 = 0 := this
    xlc [(-1 : K) • k]
  · have k : (1 : K) * b 1 - 0 * b 0 = 0 := e0 2 (by decide)
    xlc [(1 : K) • k]
  · have k : (0 : K) * b 0 - 1 * b 2 = 0 := e0 1 (by decide)
    xlc [(-1 : K) • k]

end Equilibrium

section Volume
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

/-- A skew operator applied to any quadratic gradient has zero divergence, so its flow
preserves phase-space volume (Liouville, infinitesimal form). -/
theorem skew_flow_preserves_volume {J H : Nat → Nat → K} (hJ : Skew n J) (hH : Sym n H) :
    trace n J H = 0 := by
  have e : trace n J H = sum n fun i => sum n fun j => J j i * H i j :=
    sum_comm (fun i j => J i j * H j i) n n
  have r : (sum n fun i => sum n fun j => J j i * H i j) = -1 * trace n J H := by
    refine Eq.trans ?_ (sum_mul (-1) _ n)
    refine sum_congr fun i hi => ?_
    refine Eq.trans ?_ (sum_mul (-1) _ n)
    exact sum_congr fun j hj => by rw [hJ j i hj hi, hH i j hi hj]; xring
  exact eq_zero_of_eq_neg ((e.trans r).trans (by xring))

/-- A mobility assembled from `m` weighted friction channels, `M = ∑ₖ dₖ Lₖ Lₖᵀ`. -/
def channels (m : Nat) (d : Nat → K) (L : Nat → Nat → K) (i j : Nat) : K :=
  sum m fun k => d k * (L k i * L k j)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The contraction rate of a gradient flow is a sum of nonnegative channel energies. -/
theorem trace_channels (m : Nat) (d : Nat → K) (L H : Nat → Nat → K) :
    trace n (channels m d L) H = sum m fun k => d k * dot n (L k) (app n (fun i j => H j i) (L k)) := by
  have e : ∀ i j, channels m d L i j * H j i =
      sum m fun k => d k * (L k i * (H j i * L k j)) := fun i j => by
    show sum m (fun k => d k * (L k i * L k j)) * H j i = _
    rw [mul_comm, ← sum_mul]; exact sum_congr fun k _ => by xring
  have e1 : trace n (channels m d L) H =
      sum n fun i => sum m fun k => sum n fun j => d k * (L k i * (H j i * L k j)) :=
    sum_congr fun i _ => (sum_congr fun j _ => e i j).trans (sum_comm _ m n)
  rw [e1, sum_comm]
  refine sum_congr fun k _ => ?_
  rw [show d k * dot n (L k) (app n (fun i j => H j i) (L k)) =
    d k * sum n (fun i => L k i * sum n fun j => H j i * L k j) from rfl, ← sum_mul]
  refine sum_congr fun i _ => ?_
  rw [← sum_mul, ← sum_mul]

/-- No-go for volume. With a positive semidefinite Hessian, a gradient flow that preserves
volume has `M H = 0`: it does not move at all. -/
theorem confining_gradient_flow_volume {m : Nat} {d : Nat → K} {L H : Nat → Nat → K}
    (hd : ∀ k, k < m → 0 ≤ d k) (hH : Sym n H) (hp : PSD n H) :
    0 ≤ trace n (channels m d L) H ∧
      (trace n (channels m d L) H = 0 →
        ∀ x i, i < n → app n (channels m d L) (app n H x) i = 0) := by
  have hT : ∀ x : Nat → K, ∀ i, i < n → app n (fun i j => H j i) x i = app n H x i :=
    fun x i hi => sum_congr fun j hj => by show H j i * x j = _; rw [hH j i hj hi]
  have hk : ∀ k, k < m → 0 ≤ d k * dot n (L k) (app n (fun i j => H j i) (L k)) := by
    intro k hk
    rw [dot_congr (fun _ _ => rfl) (hT (L k))]
    exact mul_nonneg (hd k hk) (hp _)
  rw [trace_channels]
  refine ⟨sum_nonneg hk, fun h x i _ => ?_⟩
  have h0 := sum_eq_zero hk h
  have hz : ∀ k, k < m → d k * dot n (L k) (app n H x) = 0 := by
    intro k hkm
    rcases mul_eq_zero (h0 k hkm) with q | q
    · rw [q]; xring
    · rw [dot_congr (fun _ _ => rfl) (hT (L k))] at q
      rw [sym_adjoint hH, dot_null (psd_null_imp_kernel hH hp q)]; xring
  have e : app n (channels m d L) (app n H x) i =
      sum m fun k => L k i * (d k * dot n (L k) (app n H x)) := by
    have e1 : app n (channels m d L) (app n H x) i =
        sum n fun j => sum m fun k => L k i * (d k * (L k j * app n H x j)) :=
      sum_congr fun j _ => by
        show sum m (fun k => d k * (L k i * L k j)) * app n H x j = _
        rw [mul_comm, ← sum_mul]; exact sum_congr fun k _ => by xring
    rw [e1, sum_comm]
    exact sum_congr fun k _ => by rw [sum_mul, sum_mul]; rfl
  rw [e]
  exact (sum_congr fun k hkm => by rw [hz k hkm]; xring).trans (sum_zero m)

/-- Static-field obstruction (Earnshaw): a source-free potential, `trace H = 0`, that is
confining in the weak sense `H ≥ 0` is flat to second order. -/
theorem source_free_potential_cannot_confine {H : Nat → Nat → K} (hH : Sym n H) (hp : PSD n H)
    (h : sum n (fun i => H i i) = 0) : ∀ i j, i < n → j < n → H i j = 0 := by
  have hd : ∀ i, i < n → dot n (unit i) (app n H (unit i)) = H i i := fun i hi => by
    rw [dot_unit hi, app_unit H hi]
  intro i j hi hj
  have h0 := sum_eq_zero (fun k hk => by rw [← hd k hk]; exact hp _) h j hj
  rw [← hd j hj] at h0
  rw [← app_unit H hj i]; exact psd_null_imp_kernel hH hp h0 i hi

/-- The matrix with the given four leading entries. -/
def two (a b c d : K) : Nat → Nat → K
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d
  | _, _ => 0

/-- Counterexample to the naive volume claim: the saddle flow `ẋ = -x, ẏ = y` is a gradient
flow with identity mobility, preserves area, and moves. -/
theorem saddle_gradient_flow_preserves_volume :
    Sym 2 (two (1 : K) 0 0 1) ∧ PSD 2 (two (1 : K) 0 0 1) ∧ Sym 2 (two (1 : K) 0 0 (-1)) ∧
      trace 2 (two (1 : K) 0 0 1) (two 1 0 0 (-1)) = 0 ∧
      app 2 (two (1 : K) 0 0 1) (app 2 (two 1 0 0 (-1)) (unit 0)) 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj; revert i j
    exact fun i j hi => lt_two (P := fun i => ∀ j, j < 2 → two (1 : K) 0 0 1 i j = two 1 0 0 1 j i)
      (lt_two rfl rfl) (lt_two rfl rfl) i hi j
  · intro x
    have e : dot 2 x (app 2 (two (1 : K) 0 0 1) x) = x 0 * x 0 + x 1 * x 1 := by
      unfold dot app; simp only [sum_two, two]; xring
    rw [e]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · intro i j hi hj; revert i j
    exact fun i j hi =>
      lt_two (P := fun i => ∀ j, j < 2 → two (1 : K) 0 0 (-1) i j = two 1 0 0 (-1) j i)
        (lt_two rfl rfl) (lt_two rfl rfl) i hi j
  · unfold trace; simp only [sum_two, two]; xring
  · have e : app 2 (two (1 : K) 0 0 1) (app 2 (two 1 0 0 (-1)) (unit 0)) 0 = 1 := by
      unfold app
      simp only [sum_two, two, show unit (K := K) 0 0 = 1 from rfl,
        show unit (K := K) 0 1 = 0 from rfl]
      xring
    rw [e]; exact ne_of_gt one_pos

/-- Counterexample to the naive curl claim: an anisotropic gradient flow, `M = diag(1, 2)` and
`V = x y`, has a generator with nonzero antisymmetric part. Curl alone is not the obstruction;
a rotating plane is. -/
theorem anisotropic_gradient_flow_has_curl :
    PSD 2 (two (1 : K) 0 0 2) ∧ Sym 2 (two (0 : K) 1 1 0) ∧
      app 2 (two (1 : K) 0 0 2) (app 2 (two 0 1 1 0) (unit 0)) 1 ≠
        app 2 (two (1 : K) 0 0 2) (app 2 (two 0 1 1 0) (unit 1)) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have e : dot 2 x (app 2 (two (1 : K) 0 0 2) x) =
        x 0 * x 0 + (x 1 * x 1 + x 1 * x 1) := by
      unfold dot app; simp only [sum_two, two]; xring
    rw [e]
    exact add_nonneg (mul_self_nonneg _) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · intro i j hi hj; revert i j
    exact fun i j hi => lt_two (P := fun i => ∀ j, j < 2 → two (0 : K) 1 1 0 i j = two 0 1 1 0 j i)
      (lt_two rfl rfl) (lt_two rfl rfl) i hi j
  · have e : app 2 (two (1 : K) 0 0 2) (app 2 (two 0 1 1 0) (unit 0)) 1 = 2 := by
      unfold app
      simp only [sum_two, two, show unit (K := K) 0 0 = 1 from rfl,
        show unit (K := K) 0 1 = 0 from rfl]
      xring
    have f : app 2 (two (1 : K) 0 0 2) (app 2 (two 0 1 1 0) (unit 1)) 0 = 1 := by
      unfold app
      simp only [sum_two, two, show unit (K := K) 1 0 = 0 from rfl,
        show unit (K := K) 1 1 = 1 from rfl]
      xring
    rw [e, f]
    exact ne_of_gt (lt_comb one_pos rfl (by xring))

omit [DecidableLE K] in
/-- Sharpness of the no-rotation theorem: with an indefinite symmetric "mobility"
`diag(1, -1)` and `V = x y` the same product `M H` is a quarter turn, so positivity of `M`
cannot be dropped. -/
theorem indefinite_mobility_rotates :
    Sym 2 (two (1 : K) 0 0 (-1)) ∧ ¬PSD 2 (two (1 : K) 0 0 (-1)) ∧
      ∀ x : Nat → K, ∀ i, i < 2 → app 2 (two 1 0 0 (-1)) (app 2 (two 0 1 1 0)
        (app 2 (two 1 0 0 (-1)) (app 2 (two 0 1 1 0) x))) i = -1 * x i := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj; revert i j
    exact fun i j hi =>
      lt_two (P := fun i => ∀ j, j < 2 → two (1 : K) 0 0 (-1) i j = two 1 0 0 (-1) j i)
        (lt_two rfl rfl) (lt_two rfl rfl) i hi j
  · intro h
    have k := h (unit 1)
    rw [dot_unit (by decide), app_unit _ (by decide)] at k
    exact absurd (le_comb k rfl (show (0 : K) - 1 = -1 + 0 by xring)) (not_le_of_lt one_pos)
  · intro x
    refine lt_two ?_ ?_ <;> unfold app <;> simp only [sum_two, two] <;> xring

/-- The minimal correction. The operators that leave every potential unchanged, for every
gradient, are exactly the skew ones. -/
theorem potential_preserving_iff_skew {B : Nat → Nat → K} :
    (∀ x, dot n x (app n B x) = 0) ↔ Skew n B := by
  constructor
  · intro h i j hi hj
    have h1 := h fun k => 1 * unit i k + 1 * unit j k
    rw [dot_congr (fun _ _ => rfl) fun k _ => app_comb B 1 1 (unit i) (unit j) k,
      dot_comb, dot_comb_right, dot_comb_right, dot_unit hi, dot_unit hi, dot_unit hj,
      dot_unit hj, app_unit B hi, app_unit B hj, app_unit B hi, app_unit B hj] at h1
    have h2 := h (unit i)
    have h3 := h (unit j)
    rw [dot_unit hi, app_unit B hi] at h2
    rw [dot_unit hj, app_unit B hj] at h3
    xlc [(1 : K) • h1; (-1 : K) • h2; (-1 : K) • h3]
  · exact fun h x => skew_self h x

/-- Uniqueness of the reversible/irreversible split at the level of operators: a response
operator is a skew part minus a symmetric part in at most one way. -/
theorem operator_split_unique {J J' M M' : Nat → Nat → K} (hJ : Skew n J) (hJ' : Skew n J')
    (hM : Sym n M) (hM' : Sym n M')
    (h : ∀ i j, i < n → j < n → J i j + M i j = J' i j + M' i j) :
    ∀ i j, i < n → j < n → J i j = J' i j ∧ M i j = M' i j := by
  intro i j hi hj
  have a := h i j hi hj
  have b := h j i hj hi
  rw [hJ j i hj hi, hJ' j i hj hi, hM j i hj hi, hM' j i hj hi] at b
  have hm : (2 : K) * (M i j - M' i j) = 0 := by xlc [(1 : K) • a; (1 : K) • b]
  have hm' := (mul_eq_zero hm).resolve_left (ne_of_gt two_pos)
  exact ⟨by xlc [(1 : K) • a; (-1 : K) • hm'], by xlc [(1 : K) • hm']⟩

end Volume

/-! ## The reversible/irreversible structure `ẋ = J ∇E + M ∇S`

`e` and `s` are the values of `∇E` and `∇S` at one state. `J` is skew, `M` is symmetric
positive semidefinite, and the degeneracy conditions are `J s = 0` and `M e = 0`.
-/

section Laws
variable {K : Type u} [CommRing K] {n : Nat}

/-- The velocity `J e + M s`. -/
def flow (n : Nat) (J M : Nat → Nat → K) (e s : Nat → K) : Nat → K :=
  fun i => app n J e i + app n M s i

theorem dot_flow (J M : Nat → Nat → K) (e s z : Nat → K) :
    dot n (flow n J M e s) z = dot n (app n J e) z + dot n (app n M s) z := by
  have h := dot_comb (n := n) 1 1 (app n J e) (app n M s) z
  rw [show dot n (app n J e) z + dot n (app n M s) z =
    1 * dot n (app n J e) z + 1 * dot n (app n M s) z by xring, ← h]
  exact dot_congr (fun i _ => by show app n J e i + app n M s i = _; xring) fun _ _ => rfl

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K]

/-- First Law: energy is constant. -/
theorem first_law {J M : Nat → Nat → K} {e s : Nat → K} (hJ : Skew n J) (hM : Sym n M)
    (hMe : Null n (app n M e)) : dot n (flow n J M e s) e = 0 := by
  rw [dot_flow, dot_comm, skew_self hJ, ← sym_adjoint hM, dot_comm, dot_null hMe]; xring

omit [DecidableLE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Second Law: entropy never decreases, and its rate is the friction form `sᵀ M s`. -/
theorem second_law {J M : Nat → Nat → K} {e s : Nat → K} (hJ : Skew n J) (hp : PSD n M)
    (hJs : Null n (app n J s)) :
    dot n (flow n J M e s) s = dot n s (app n M s) ∧ 0 ≤ dot n (flow n J M e s) s := by
  have h : dot n (flow n J M e s) s = dot n s (app n M s) := by
    have a : dot n (app n J e) s = 0 := by
      have b := skew_adjoint hJ e s
      rw [dot_comm, dot_null hJs] at b
      xlc [(1 : K) • b]
    rw [dot_flow, a, dot_comm]; xring
  exact ⟨h, by rw [h]; exact hp s⟩

/-- The First Law holds for every entropy gradient exactly when `M ∇E = 0`. -/
theorem first_law_iff_degeneracy {J M : Nat → Nat → K} {e : Nat → K} (hJ : Skew n J)
    (hM : Sym n M) : (∀ s, dot n (flow n J M e s) e = 0) ↔ Null n (app n M e) := by
  constructor
  · intro h
    have k := h (app n M e)
    rw [dot_flow, dot_comm, skew_self hJ, dot_comm, sym_adjoint hM] at k
    exact null_of_dot_self (by xlc [(1 : K) • k])
  · exact fun h s => first_law hJ hM h

end Laws

section Representation
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
theorem mul_inv {a : K} (h : a ≠ 0) : a * a⁻¹ = 1 := Field.mul_inv_cancel h
theorem inv_pos {a : K} (h : 0 < a) : 0 < a⁻¹ :=
  pos_of_mul_pos h (by rw [mul_inv (ne_of_gt h)]; exact one_pos)

/-- The Second Law holds for every energy gradient exactly when `J ∇S = 0`. -/
theorem second_law_iff_degeneracy {J M : Nat → Nat → K} {s : Nat → K} (hJ : Skew n J)
    (hp : PSD n M) : (∀ e, 0 ≤ dot n (flow n J M e s) s) ↔ Null n (app n J s) := by
  constructor
  · intro h
    let j := app n J s
    let Y := dot n j j
    let P := dot n s (app n M s)
    rcases eq_or_ne Y 0 with hY | hY
    · exact null_of_dot_self hY
    have hY' : 0 < Y := lt_of_le_of_ne (dot_self_nonneg j) fun k => hY k.symm
    -- the energy gradient `(P + 1) / Y * J s` would lower the entropy at unit rate
    have k := h fun i => (P + 1) * Y⁻¹ * j i
    have e1 : dot n (app n J fun i => (P + 1) * Y⁻¹ * j i) s = -((P + 1) * (Y * Y⁻¹)) := by
      rw [dot_comm, skew_adjoint hJ, dot_comm, dot_smul]
      show -((P + 1) * Y⁻¹ * Y) = _; xring
    rw [dot_flow, e1, mul_inv hY, dot_comm (app n M s)] at k
    have : (0 : K) ≤ -1 := by
      rw [show (-1 : K) = -((P + 1) * 1) + P by xring]; exact k
    exact absurd (le_comb this rfl (show (0 : K) - 1 = -1 + 0 by xring))
      (not_le_of_lt one_pos)
  · exact fun h e => (second_law hJ hp h).2

/-- One potential. A velocity `F` is `-M g` for some symmetric positive semidefinite `M`
exactly when it strictly lowers the potential or vanishes. -/
theorem single_potential_representation_iff {F g : Nat → K} :
    (∃ M, Sym n M ∧ PSD n M ∧ ∀ i, i < n → F i = -app n M g i) ↔
      dot n F g < 0 ∨ Null n F := by
  constructor
  · rintro ⟨M, hs, hp, h⟩
    have e : dot n F g = -dot n g (app n M g) := by
      rw [dot_congr (x' := fun i => -1 * app n M g i) (fun i hi => by rw [h i hi]; xring)
        fun _ _ => rfl, dot_smul, dot_comm]; xring
    rcases eq_or_ne (dot n g (app n M g)) 0 with k | k
    · right; intro i hi
      rw [h i hi, psd_null_imp_kernel hs hp k i hi]; xring
    · left; rw [e]
      exact lt_comb (lt_of_le_of_ne (hp g) fun q => k q.symm) rfl (by xring)
  · rintro (h | h)
    · let c := (-dot n F g)⁻¹
      have hc : 0 < c := inv_pos (neg_pos h)
      refine ⟨fun i j => c * (F i * F j), fun i j _ _ => by xring, fun x => ?_, fun i _ => ?_⟩
      · have e : dot n x (app n (fun i j => c * (F i * F j)) x) =
            c * (dot n F x * dot n F x) := by
          rw [dot_congr (fun _ _ => rfl) fun i _ => app_rank_one c F x i, dot_comm, dot_smul]
          xring
        rw [e]; exact mul_nonneg (le_of_lt hc) (mul_self_nonneg _)
      · have k : -dot n F g * c = 1 := mul_inv (ne_of_gt (neg_pos h))
        rw [app_rank_one]; xlc [(-F i) • k]
    · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun x => ?_, fun i hi => ?_⟩
      · have : Null n (app n (fun _ _ => (0 : K)) x) := fun i _ =>
          (sum_congr fun j _ => zero_mul (x j)).trans (sum_zero n)
        rw [dot_comm, dot_null this]; exact le_refl 0
      · rw [h i hi, show app n (fun _ _ => (0 : K)) g i = 0 from
          (sum_congr fun j _ => zero_mul (g j)).trans (sum_zero n)]; xring

/-- `F` is a velocity allowed by the two degenerate operators at a state with gradients `e, s`. -/
def Representable (n : Nat) (F e s : Nat → K) : Prop :=
  ∃ J M, Skew n J ∧ Sym n M ∧ PSD n M ∧ Null n (app n J s) ∧ Null n (app n M e) ∧
    ∀ i, i < n → F i = flow n J M e s i

/-- The same with friction only, `J = 0`. -/
def FrictionOnly (n : Nat) (F e s : Nat → K) : Prop :=
  ∃ M, Sym n M ∧ PSD n M ∧ Null n (app n M e) ∧ ∀ i, i < n → F i = app n M s i

/-- `e` is a multiple of `s`. -/
def Along (n : Nat) (e s : Nat → K) : Prop := ∃ c, ∀ i, i < n → e i = c * s i

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
theorem app_zero (x : Nat → K) (i : Nat) : app n (fun _ _ => (0 : K)) x i = 0 :=
  (sum_congr fun j _ => zero_mul (x j)).trans (sum_zero n)

/-- Friction alone reaches exactly the velocities that conserve energy and strictly produce
entropy, together with rest. -/
theorem friction_only_iff {F e s : Nat → K} :
    FrictionOnly n F e s ↔ dot n F e = 0 ∧ (0 < dot n F s ∨ Null n F) := by
  constructor
  · rintro ⟨M, hs, hp, hMe, h⟩
    have a : dot n F e = 0 := by
      rw [dot_congr h fun _ _ => rfl, ← sym_adjoint hs, dot_comm, dot_null hMe]
    have b : dot n F s = dot n s (app n M s) := by
      rw [dot_congr h fun _ _ => rfl, dot_comm]
    refine ⟨a, ?_⟩
    rcases eq_or_ne (dot n s (app n M s)) 0 with k | k
    · right; intro i hi; rw [h i hi]; exact psd_null_imp_kernel hs hp k i hi
    · left; rw [b]; exact lt_of_le_of_ne (hp s) fun q => k q.symm
  · rintro ⟨a, h | h⟩
    · let c := (dot n F s)⁻¹
      have hc : 0 < c := inv_pos h
      refine ⟨fun i j => c * (F i * F j), fun i j _ _ => by xring, fun x => ?_, fun i _ => ?_,
        fun i _ => ?_⟩
      · have e : dot n x (app n (fun i j => c * (F i * F j)) x) =
            c * (dot n F x * dot n F x) := by
          rw [dot_congr (fun _ _ => rfl) fun i _ => app_rank_one c F x i, dot_comm, dot_smul]
          xring
        rw [e]; exact mul_nonneg (le_of_lt hc) (mul_self_nonneg _)
      · rw [app_rank_one, a]; xring
      · have k : dot n F s * c = 1 := mul_inv (ne_of_gt h)
        rw [app_rank_one]; xlc [(-F i) • k]
    · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun x => ?_, fun i _ => app_zero e i,
        fun i hi => by rw [h i hi, app_zero]⟩
      rw [dot_comm, dot_null fun i _ => app_zero x i]; exact le_refl 0

/-- Exact reach of the two-operator structure at one state. A velocity is representable iff it
conserves energy and either produces entropy, or is at rest, or is reversible while `∇E` is not
a multiple of `∇S`. -/
theorem representable_iff {F e s : Nat → K} :
    Representable n F e s ↔
      dot n F e = 0 ∧ (0 < dot n F s ∨ Null n F ∨ (dot n F s = 0 ∧ ¬Along n e s)) := by
  constructor
  · rintro ⟨J, M, hJ, hs, hp, hJs, hMe, h⟩
    have a : dot n F e = 0 := by
      rw [dot_congr h fun _ _ => rfl]; exact first_law hJ hs hMe
    have b : dot n F s = dot n s (app n M s) := by
      rw [dot_congr h fun _ _ => rfl]; exact (second_law hJ hp hJs).1
    refine ⟨a, ?_⟩
    rcases eq_or_ne (dot n s (app n M s)) 0 with k | k
    · right
      have hk := psd_null_imp_kernel hs hp k
      have hF : ∀ i, i < n → F i = app n J e i := fun i hi => by
        rw [h i hi]; show app n J e i + app n M s i = _; rw [hk i hi, add_zero]
      rcases eq_or_ne (dot n F F) 0 with q | q
      · exact .inl (null_of_dot_self q)
      · exact .inr ⟨b.trans k, fun ⟨c, hc⟩ => q (dot_null (fun i hi => by
          rw [hF i hi, app_congr J hc i, app_smul, hJs i hi, mul_zero]) F)⟩
    · left; rw [b]; exact lt_of_le_of_ne (hp s) fun q => k q.symm
  · rintro ⟨a, h | h | ⟨hs0, hns⟩⟩
    · obtain ⟨M, h1, h2, h3, h4⟩ := friction_only_iff.2 ⟨a, .inl h⟩
      exact ⟨fun _ _ => 0, M, fun _ _ _ _ => by xring, h1, h2, fun i _ => app_zero s i, h3,
        fun i hi => by rw [h4 i hi]; show _ = app n _ e i + _; rw [app_zero, zero_add]⟩
    · obtain ⟨M, h1, h2, h3, h4⟩ := friction_only_iff.2 ⟨a, .inr h⟩
      exact ⟨fun _ _ => 0, M, fun _ _ _ _ => by xring, h1, h2, fun i _ => app_zero s i, h3,
        fun i hi => by rw [h4 i hi]; show _ = app n _ e i + _; rw [app_zero, zero_add]⟩
    · -- project `∇E` off `∇S`
      let k := dot n e s * (dot n s s)⁻¹
      let w : Nat → K := fun i => 1 * e i + -k * s i
      have hks : dot n e s = k * dot n s s := by
        rcases eq_or_ne (dot n s s) 0 with q | q
        · rw [q, mul_zero, dot_comm, dot_null (null_of_dot_self q)]
        · have := mul_inv q
          show _ = dot n e s * (dot n s s)⁻¹ * dot n s s
          xlc [(-dot n e s) • this]
      have hws : dot n w s = 0 := by
        show dot n (fun i => 1 * e i + -k * s i) s = 0
        rw [dot_comb]; xlc [(1 : K) • hks]
      have hwe : dot n w e = dot n w w := by
        have : dot n w w = 1 * dot n w e + -k * dot n w s := dot_comb_right 1 (-k) e s w
        rw [this, hws]; xring
      have hw : dot n w w ≠ 0 := fun q => hns ⟨k, fun i hi => by
        have : 1 * e i + -k * s i = 0 := null_of_dot_self q i hi
        xlc [(1 : K) • this]⟩
      have hc : dot n w w * (dot n w w)⁻¹ = 1 := mul_inv hw
      refine ⟨fun i j => (dot n w w)⁻¹ * (F i * w j - w i * F j), fun _ _ => 0,
        fun i j _ _ => by xring, fun _ _ _ _ => rfl, fun x => ?_, fun i _ => ?_,
        fun i _ => app_zero e i, fun i _ => ?_⟩
      · rw [dot_comm, dot_null fun i _ => app_zero x i]; exact le_refl 0
      · rw [app_wedge, hws, hs0]; xring
      · show F i = app n _ e i + app n _ s i
        rw [app_zero, app_wedge, hwe, a]; xlc [(-F i) • hc]

/-- Where the skew part is indispensable: precisely on nonzero reversible motion. -/
theorem skew_part_needed_iff {F e s : Nat → K} :
    (Representable n F e s ∧ ¬FrictionOnly n F e s) ↔
      dot n F e = 0 ∧ dot n F s = 0 ∧ ¬Along n e s ∧ ¬Null n F := by
  rw [representable_iff, friction_only_iff]
  constructor
  · rintro ⟨⟨a, h⟩, q⟩
    rcases h with h | h | ⟨h1, h2⟩
    · exact absurd ⟨a, .inl h⟩ q
    · exact absurd ⟨a, .inr h⟩ q
    · exact ⟨a, h1, h2, fun k => q ⟨a, .inr k⟩⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, .inr (.inr ⟨b, c⟩)⟩, fun ⟨_, h⟩ =>
      h.elim (fun h => lt_irrefl (0 : K) (by rw [b] at h; exact h)) d⟩

/-- A friction-only mobility must blow up where entropy production vanishes but motion does
not: `(F·y)² ≤ (yᵀ M y)(F·s)` for every probe `y`. -/
theorem friction_only_mobility_bound {M : Nat → Nat → K} {F s : Nat → K} (hs : Sym n M)
    (hp : PSD n M) (h : ∀ i, i < n → F i = app n M s i) (y : Nat → K) :
    dot n F y * dot n F y ≤ dot n y (app n M y) * dot n F s := by
  have a : dot n F y = dot n y (app n M s) := by rw [dot_congr h fun _ _ => rfl, dot_comm]
  have b : dot n F s = dot n s (app n M s) := by rw [dot_congr h fun _ _ => rfl, dot_comm]
  rw [a, b]; exact psd_cauchy_schwarz hs hp y s

/-- The arrow, exactly. `F` and its reversal are both allowed at a state iff `F` produces no
entropy and is either rest or motion with `∇E` not along `∇S`. -/
theorem reversible_iff_no_production {F e s : Nat → K} :
    (Representable n F e s ∧ Representable n (fun i => -1 * F i) e s) ↔
      dot n F e = 0 ∧ dot n F s = 0 ∧ (Null n F ∨ ¬Along n e s) := by
  rw [representable_iff, representable_iff, dot_smul, dot_smul]
  constructor
  · rintro ⟨⟨a, h⟩, ⟨_, k⟩⟩
    refine ⟨a, ?_⟩
    rcases h with h | h | h
    · rcases k with k | k | k
      · exact absurd (le_comb (le_of_lt k) rfl (show 0 - dot n F s = -1 * dot n F s + 0 by xring))
          (not_le_of_lt h)
      · have : Null n F := fun i hi => by xlc [(-1 : K) • k i hi]
        exact ⟨dot_null this s, .inl this⟩
      · exact ⟨by xlc [(-1 : K) • k.1], .inr k.2⟩
    · exact ⟨dot_null h s, .inl h⟩
    · exact ⟨h.1, .inr h.2⟩
  · rintro ⟨a, b, h | h⟩
    · exact ⟨⟨a, .inr (.inl h)⟩, by rw [a, mul_zero], .inr (.inl fun i hi => by
        show -1 * F i = 0; rw [h i hi, mul_zero])⟩
    · exact ⟨⟨a, .inr (.inr ⟨b, h⟩)⟩, by rw [a, mul_zero],
        .inr (.inr ⟨by rw [b, mul_zero], h⟩)⟩

end Representation

section Models
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def vec (a b c : K) : Nat → K
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 0

/-- The matrix of `v ↦ v × b`. -/
def magnetic (b : Nat → K) : Nat → Nat → K
  | 0, 1 => b 2
  | 0, 2 => -b 1
  | 1, 0 => -b 2
  | 1, 2 => b 0
  | 2, 0 => b 1
  | 2, 1 => -b 0
  | _, _ => 0

/-- Reversible part of a damped oscillator with position, momentum and heat. -/
def oscJ : Nat → Nat → K
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

/-- Friction part: momentum lost to damping `γ` is returned as heat. -/
def oscM (γ p : K) : Nat → Nat → K
  | 1, 1 => γ
  | 1, 2 => -(γ * p)
  | 2, 1 => -(γ * p)
  | 2, 2 => γ * p * p
  | _, _ => 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
theorem lt_three₂ {P : Nat → Nat → Prop} (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0)
    (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j, i < 3 → j < 3 → P i j := fun i j hi hj =>
  lt_three (P := fun i => ∀ j, j < 3 → P i j) (lt_three h00 h01 h02) (lt_three h10 h11 h12)
    (lt_three h20 h21 h22) i hi j hj

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The magnetic law that no gradient flow can produce is a skew operator applied to the
velocity, which is the gradient of kinetic energy. -/
theorem magnetic_law_is_skew (b v : Nat → K) :
    Skew 3 (magnetic b) ∧ ∀ i, i < 3 → app 3 (magnetic b) v i = cross v b i := by
  constructor
  · refine lt_three₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [magnetic] <;> xring
  · refine lt_three ?_ ?_ ?_ <;> unfold app <;>
      simp only [sum_three, magnetic, cross_zero, cross_one, cross_two] <;> xring

/-- A damped oscillator with its heat bath is an exact instance, with
`E = (q² + p²)/2 + h` and `S = h`. The wave decays, the total energy does not. -/
theorem damped_oscillator_instance {γ : K} (hγ : 0 ≤ γ) (q p : K) :
    Skew 3 (oscJ (K := K)) ∧ Sym 3 (oscM γ p) ∧ PSD 3 (oscM γ p) ∧
      Null 3 (app 3 oscJ (vec (0 : K) 0 1)) ∧ Null 3 (app 3 (oscM γ p) (vec q p 1)) ∧
      ∀ i, i < 3 → flow 3 oscJ (oscM γ p) (vec q p 1) (vec 0 0 1) i =
        vec p (-q - γ * p) (γ * p * p) i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_three₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [oscJ] <;> xring
  · refine lt_three₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [oscM]
  · intro x
    have e : dot 3 x (app 3 (oscM γ p) x) = γ * ((x 1 - p * x 2) * (x 1 - p * x 2)) := by
      unfold app dot; simp only [sum_three, oscM]; xring
    rw [e]; exact mul_nonneg hγ (mul_self_nonneg _)
  · refine lt_three ?_ ?_ ?_ <;> unfold app <;> simp only [sum_three, oscJ, vec] <;> xring
  · refine lt_three ?_ ?_ ?_ <;> unfold app <;> simp only [sum_three, oscM, vec] <;> xring
  · refine lt_three ?_ ?_ ?_ <;> unfold flow app <;>
      simp only [sum_three, oscJ, oscM, vec] <;> xring

/-- Any friction-only account of the damped oscillator needs a momentum mobility of at least
`(q + γ p)² / (γ p²)`, unbounded as the motion approaches a turning point `p = 0`, `q ≠ 0`. -/
theorem oscillator_friction_only_blowup {M : Nat → Nat → K} {γ q p : K} (hs : Sym 3 M)
    (hp : PSD 3 M)
    (h : ∀ i, i < 3 → vec p (-q - γ * p) (γ * p * p) i = app 3 M (vec 0 0 1) i) :
    (q + γ * p) * (q + γ * p) ≤ M 1 1 * (γ * p * p) := by
  have a : dot 3 (unit 1) (app 3 M (vec 0 0 1)) = -q - γ * p := by
    rw [dot_unit (by decide), ← h 1 (by decide)]; rfl
  have b : dot 3 (vec 0 0 1) (app 3 M (vec 0 0 1)) = γ * p * p := by
    rw [← dot_congr (x := vec (0 : K) 0 1) (fun _ _ => rfl) h, dot_three]
    simp only [vec]; xring
  have c : dot 3 (unit 1) (app 3 M (unit 1)) = M 1 1 := by
    rw [dot_unit (by decide), app_unit M (by decide)]
  have k := psd_cauchy_schwarz hs hp (unit 1) (vec 0 0 1)
  rw [a, b, c] at k
  rw [show (q + γ * p) * (q + γ * p) = (-q - γ * p) * (-q - γ * p) by xring]; exact k

end Models

/-! ## Deletion 2: the background clock

A clock is a rate read off a quadratic form, `rate² = xᵀ G x`. The static clock in a
gravitational field, the dissipative clock and the mechanical clock are three such forms.
-/

section Clocks
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

/-- Squared clock rate of the form `G` along the direction `x`. -/
def rateSq (n : Nat) (G : Nat → Nat → K) (x : Nat → K) : K := dot n x (app n G x)

/-- Common mechanism: a clock given by a positive semidefinite form stops exactly on the kernel. -/
theorem clock_stops_iff_kernel {G : Nat → Nat → K} (hs : Sym n G) (hp : PSD n G) (x : Nat → K) :
    rateSq n G x = 0 ↔ Null n (app n G x) := psd_null_iff_kernel hs hp x

/-- Dissipative instance: the entropy clock of `J ∇E + M ∇S` stops exactly when `M ∇S = 0`,
and what survives is the reversible velocity `J ∇E`. -/
theorem dissipative_clock_stops_iff {J M : Nat → Nat → K} {e s : Nat → K} (hJ : Skew n J)
    (hM : Sym n M) (hp : PSD n M) (hJs : Null n (app n J s)) :
    (dot n (flow n J M e s) s = 0 ↔ Null n (app n M s)) ∧
      (dot n (flow n J M e s) s = 0 → ∀ i, i < n → flow n J M e s i = app n J e i) := by
  have h : dot n (flow n J M e s) s = 0 ↔ Null n (app n M s) := by
    rw [(second_law hJ hp hJs).1]; exact psd_null_iff_kernel hM hp s
  exact ⟨h, fun k i hi => by show _ + app n M s i = _; rw [h.1 k i hi, add_zero]⟩

omit [DecidableLE K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- A stopped entropy clock is not a stopped system: at a turning point of the damped
oscillator the clock reads zero while the momentum still changes at rate `-q ≠ 0`. -/
theorem stopped_entropy_clock_moving_system {q : K} (hq : q ≠ 0) (γ : K) :
    dot 3 (flow 3 oscJ (oscM γ 0) (vec q 0 1) (vec 0 0 1)) (vec 0 0 1) = 0 ∧
      flow 3 oscJ (oscM γ 0) (vec q 0 1) (vec 0 0 1) 1 ≠ 0 := by
  constructor
  · rw [dot_three]; unfold flow app; simp only [sum_three, oscJ, oscM, vec]; xring
  · have e : flow 3 oscJ (oscM γ 0) (vec q 0 1) (vec 0 0 1) 1 = -q := by
      unfold flow app; simp only [sum_three, oscJ, oscM, vec]; xring
    rw [e]; exact fun h => hq (by xlc [(-1 : K) • h])

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The entropy rate depends on the friction velocity alone, not on which entropy gradient is
used to generate it. This is what makes it a genuine clock on paths. -/
theorem dissipation_is_function_of_velocity {M : Nat → Nat → K} (hM : Sym n M)
    {s s' : Nat → K} (h : ∀ i, i < n → app n M s i = app n M s' i) :
    rateSq n M s = rateSq n M s' := by
  unfold rateSq
  rw [dot_congr (x' := s) (fun _ _ => rfl) h, sym_adjoint hM, dot_congr h fun _ _ => rfl, dot_comm]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Every quadratic clock is homogeneous of degree one in the velocity, so in particular it
reads the same on a path and on its reversal. -/
theorem rateSq_smul (G : Nat → Nat → K) (c : K) (x : Nat → K) :
    rateSq n G (fun i => c * x i) = c * c * rateSq n G x := by
  unfold rateSq
  rw [dot_smul, dot_congr (fun _ _ => rfl) fun i _ => app_smul G c x i, dot_comm, dot_smul,
    dot_comm, mul_assoc]

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [LE K] in
/-- Parameter independence. For any rate `L` homogeneous under positive rescaling, the total
reading along a polygonal path is unchanged when each step is traversed `cₖ > 0` times faster. -/
theorem quotient_time_invariance {m : Nat} (L : Nat → (Nat → K) → K)
    (hL : ∀ k c v, 0 < c → L k (fun i => c * v i) = c * L k v)
    (v : Nat → Nat → K) (c d : Nat → K) (hc : ∀ k, k < m → 0 < c k) :
    sum m (fun k => L k (fun i => c k * v k i) * d k) =
      sum m fun k => L k (v k) * (c k * d k) :=
  sum_congr fun k hk => by rw [hL k (c k) (v k) (hc k hk)]; xring

/-- Reparametrisation cannot supply an arrow. If admissible steps are closed under reversal and
the entropy change is any function of a reversal-symmetric clock reading, entropy is constant. -/
theorem even_clock_has_no_arrow {X T : Type u} (R : X → X → Prop) (hR : ∀ a b, R a b → R b a)
    (τ : X → X → T) (hτ : ∀ a b, τ a b = τ b a) (S : X → K) (φ : T → K)
    (h : ∀ a b, R a b → S b - S a = φ (τ a b)) : ∀ a b, R a b → S a = S b := by
  intro a b r
  have h1 := h a b r
  have h2 := h b a (hR a b r)
  rw [hτ b a] at h2
  have : S b - S a = -(S b - S a) := by xlc [(1 : K) • h1; (-1 : K) • h2]
  have := eq_zero_of_eq_neg this
  xlc [(-1 : K) • this]

/-- The radial-time block of the exterior metric in horizon-regular coordinates, as a bilinear
form with `f = 1 - rₛ/r`. -/
def horizonForm (f a b c d : K) : K := -f * (a * c) + a * d + b * c

/-- Where the horizon and heat death part ways. The horizon direction has zero length without
lying in the kernel, and the full form is nondegenerate for every `f`, including `f = 0`. For a
positive semidefinite form, zero length always means the kernel. -/
theorem horizon_null_but_not_kernel :
    horizonForm (0 : K) 1 0 1 0 = 0 ∧ horizonForm (0 : K) 1 0 0 1 ≠ 0 ∧
      (∀ f a b : K, (∀ c d, horizonForm f a b c d = 0) → a = 0 ∧ b = 0) ∧
      ∀ {G : Nat → Nat → K}, Sym n G → PSD n G → ∀ x, dot n x (app n G x) = 0 →
        ∀ y, dot n (app n G x) y = 0 := by
  refine ⟨by unfold horizonForm; xring, ?_, ?_, ?_⟩
  · rw [show horizonForm (0 : K) 1 0 0 1 = 1 by unfold horizonForm; xring]
    exact ne_of_gt one_pos
  · intro f a b h
    have h1 := h 0 1
    have h2 := h 1 0
    unfold horizonForm at h1 h2
    have ha : a = 0 := by xlc [(1 : K) • h1]
    exact ⟨ha, by rw [ha] at h2; xlc [(1 : K) • h2]⟩
  · intro G hs hp x h y
    exact dot_null (psd_null_imp_kernel hs hp h) y

/-- Squared proper-time increment in infalling coordinates with inflow speed `β`, `β² = rₛ/r`. -/
def infallForm (β dT dr : K) : K := dT * dT - (dr + β * dT) * (dr + β * dT)

/-- Two clocks at one place. The hovering clock slows as `1 - β²` and stops at `β² = 1`. The
freely falling clock keeps the rate one for every `β`. -/
theorem hovering_stops_infalling_runs (β dT : K) :
    infallForm β dT 0 = (1 - β * β) * (dT * dT) ∧ infallForm β dT (-(β * dT)) = dT * dT ∧
      (dT ≠ 0 → (infallForm β dT 0 = 0 ↔ β * β = 1)) := by
  have e : infallForm β dT 0 = (1 - β * β) * (dT * dT) := by unfold infallForm; xring
  refine ⟨e, by unfold infallForm; xring, fun hT => ?_⟩
  rw [e]
  constructor
  · intro h
    have := (mul_eq_zero h).resolve_right (mul_ne_zero hT hT)
    xlc [(-1 : K) • this]
  · intro h; rw [h]; xring

/-- Thermal equilibrium in a static field: energy exchange between two places with lapses
`a₁, a₂` leaves entropy stationary iff the redshifted temperatures agree. -/
theorem redshifted_temperature_equalises {a₁ a₂ T₁ T₂ : K} (h1 : 0 < a₁) :
    (∀ x y, a₁ * x + a₂ * y = 0 → T₂ * x + T₁ * y = 0) ↔ T₁ * a₁ = T₂ * a₂ := by
  constructor
  · intro h
    have := h a₂ (-a₁) (by xring)
    xlc [(-1 : K) • this]
  · intro h x y k
    have : a₁ * (T₂ * x + T₁ * y) = 0 := by xlc [T₂ • k; y • h]
    exact (mul_eq_zero this).resolve_left (ne_of_gt h1)

omit [DecidableLE K] in
/-- No finite local temperature is in equilibrium at a horizon: zero lapse forces a zero
redshifted temperature. -/
theorem no_thermal_equilibrium_at_horizon {T₁ T₂ a₁ : K} (h1 : 0 < a₁) (hT : 0 < T₁) :
    T₁ * a₁ ≠ T₂ * 0 := by
  rw [mul_zero]; exact ne_of_gt (mul_pos hT h1)

end Clocks

section Lapse
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

/-- Gravitational instance: outside or at `rₛ`, the squared rate of a hovering clock is a
positive semidefinite one-dimensional form, and it stops exactly at the horizon. -/
theorem static_clock_stops_iff_horizon {r rs c : K} (hr : 0 < r) (h : rs ≤ r) (hc : c ≠ 0) :
    PSD 1 (fun _ _ => 1 - rs * r⁻¹) ∧
      (rateSq 1 (fun _ _ => 1 - rs * r⁻¹) (fun _ => c) = 0 ↔ r = rs) := by
  have hi := inv_pos hr
  have hri := mul_inv (ne_of_gt hr)
  have hf : 0 ≤ 1 - rs * r⁻¹ :=
    le_comb (mul_nonneg (le_iff.1 h) (le_of_lt hi)) (comb_cons (-1) hri rfl) (by xring)
  have e : ∀ x : Nat → K, dot 1 x (app 1 (fun _ _ => 1 - rs * r⁻¹) x) =
      (1 - rs * r⁻¹) * (x 0 * x 0) := fun x => by
    show 0 + x 0 * (0 + (1 - rs * r⁻¹) * x 0) = _; xring
  refine ⟨fun x => by rw [e]; exact mul_nonneg hf (mul_self_nonneg _), ?_⟩
  unfold rateSq; rw [e]
  constructor
  · intro k
    have k' := (mul_eq_zero k).resolve_right (mul_ne_zero hc hc)
    xlc [r • k'; rs • hri]
  · intro k
    have : 1 - rs * r⁻¹ = 0 := by rw [← k, hri]; xring
    rw [this, zero_mul]

/-- A rational chart for the lapse: with `4 u r = rₛ (1 + u)²` the clock rate is
`(1 - u)/(1 + u)`, which is rational at rational `u` and vanishes at first order at `u = 1`. -/
theorem lapse_isotropic {u r rs α : K} (hu : 0 < 1 + u) (hα : α * (1 + u) = 1 - u)
    (hr : 4 * u * r = rs * ((1 + u) * (1 + u))) : α * α * r = r - rs := by
  have : (1 + u) * (1 + u) * (α * α * r - (r - rs)) = 0 := by
    xlc [((1 - u) * r + α * (1 + u) * r) • hα; (-1 : K) • hr]
  have := (mul_eq_zero this).resolve_left (mul_ne_zero (ne_of_gt hu) (ne_of_gt hu))
  xlc [(1 : K) • this]

/-- Unified clock cessation. The hovering clock and the entropy clock are two instances of one
statement, `rate = 0 ↔ kernel`. For the first the kernel appears exactly at `r = rₛ`, for the
second exactly at `M ∇S = 0`. -/
theorem unified_clock_cessation {r rs c : K} (hr : 0 < r) (h : rs ≤ r) (hc : c ≠ 0) {n : Nat}
    {M : Nat → Nat → K} (hM : Sym n M) (hp : PSD n M) (s : Nat → K) :
    ((rateSq 1 (fun _ _ => 1 - rs * r⁻¹) (fun _ => c) = 0 ↔
        Null 1 (app 1 (fun _ _ => 1 - rs * r⁻¹) fun _ => c)) ∧
      (rateSq 1 (fun _ _ => 1 - rs * r⁻¹) (fun _ => c) = 0 ↔ r = rs)) ∧
      (rateSq n M s = 0 ↔ Null n (app n M s)) :=
  have k := static_clock_stops_iff_horizon hr h hc
  ⟨⟨clock_stops_iff_kernel (fun _ _ _ _ => rfl) k.1 _, k.2⟩, clock_stops_iff_kernel hM hp s⟩

end Lapse

/-! ## Deletion 3: one-signed interaction, and the sharp/smooth divide

For a two-term force `A / r^p - B / r^q` with `p = q + d + 1`, multiplying by `r^p > 0` leaves
`A - B r^(d+1)`, which carries the sign.
-/

section Reversal
attribute [local instance] Semiring.natCast
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

theorem pow_nonneg {a : K} (h : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Semiring.pow_zero]; exact le_of_lt one_pos
  | n + 1 => by rw [Semiring.pow_succ]; exact mul_nonneg (pow_nonneg h n) h

omit [DecidableLE K] in
theorem pow_pos {a : K} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Semiring.pow_zero]; exact one_pos
  | n + 1 => by rw [Semiring.pow_succ]; exact mul_pos (pow_pos h n) h

theorem pow_mono {r R : K} (h : 0 ≤ r) (k : r ≤ R) : ∀ n : Nat, r ^ n ≤ R ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; exact le_refl 1
  | n + 1 => by
      rw [Semiring.pow_succ, Semiring.pow_succ]
      exact le_comb (add_nonneg (mul_nonneg (le_iff.1 (pow_mono h k n)) h)
        (mul_nonneg (pow_nonneg (le_trans h k) n) (le_iff.1 k))) rfl (by xring)

/-- The crossing is transversal: between `r` and the crossover `R` the reduced force is
squeezed between two linear functions of `R - r`. The reversal exponent is exactly one. -/
theorem reversal_exponent_one {B r R : K} (hB : 0 ≤ B) (h : 0 ≤ r) (k : r ≤ R) : ∀ d : Nat,
    B * R ^ d * (R - r) ≤ B * R ^ (d + 1) - B * r ^ (d + 1) ∧
      B * R ^ (d + 1) - B * r ^ (d + 1) ≤ ((d + 1 : Nat) : K) * (B * R ^ d * (R - r)) := by
  have hR := le_trans h k
  have hd := le_iff.1 k
  intro d
  constructor
  · rw [Semiring.pow_succ, Semiring.pow_succ]
    exact le_comb (mul_nonneg hB (mul_nonneg h (le_iff.1 (pow_mono h k d)))) rfl (by xring)
  · induction d with
    | zero =>
        rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.pow_zero,
          Nat.zero_add, nc_one]
        exact le_of_eq (by xring)
    | succ d ih =>
        have h1 := mul_nonneg h (le_iff.1 ih)
        have h2 : 0 ≤ ((d + 1 : Nat) : K) * (B * R ^ d * (R - r) * (R - r)) :=
          mul_nonneg (by
            rw [← Semiring.ofNat_eq_natCast]
            have : ∀ m : Nat, (0 : K) ≤ OfNat.ofNat m := fun m => by
              induction m with
              | zero => exact le_refl 0
              | succ m im => rw [Semiring.ofNat_succ]; exact add_nonneg im (le_of_lt one_pos)
            exact this _) (mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg hR d)) hd) hd)
        rw [Semiring.natCast_add (d + 1) 1, nc_one, Semiring.pow_succ R (d + 1),
          Semiring.pow_succ r (d + 1)]
        have e := Semiring.pow_succ R d
        exact le_comb (add_nonneg h1 h2)
          (comb_cons (((d + 1 : Nat) : K) * B * (R - r)) e rfl) (by xring)

/-- Exact reversal: with crossover scale `R`, `A = B R^(d+1)`, the force pushes outward strictly
below `R`, inward strictly above it, and vanishes only at `R`. -/
theorem two_scale_reversal {A B r R : K} {d : Nat} (hB : 0 < B) (hR : 0 < R) (hr : 0 < r)
    (hA : A = B * R ^ (d + 1)) :
    (0 < A - B * r ^ (d + 1) ↔ r < R) ∧ (A - B * r ^ (d + 1) = 0 ↔ r = R) ∧
      (A - B * r ^ (d + 1) < 0 ↔ R < r) := by
  have low : r < R → 0 < A - B * r ^ (d + 1) := fun h => by
    rw [hA]
    exact lt_of_lt_of_le (mul_pos (mul_pos hB (pow_pos hR d)) (lt_iff.1 h))
      (reversal_exponent_one (le_of_lt hB) (le_of_lt hr) (le_of_lt h) d).1
  have high : R < r → A - B * r ^ (d + 1) < 0 := fun h => by
    have := lt_of_lt_of_le (mul_pos (mul_pos hB (pow_pos hr d)) (lt_iff.1 h))
      (reversal_exponent_one (le_of_lt hB) (le_of_lt hR) (le_of_lt h) d).1
    rw [hA]; exact lt_comb this rfl (by xring)
  have mid : r = R → A - B * r ^ (d + 1) = 0 := fun h => by rw [hA, h, sub_self]
  refine ⟨⟨fun h => ?_, low⟩, ⟨fun h => ?_, mid⟩, ⟨fun h => ?_, high⟩⟩
  · rcases lt_or_le r R with k | k
    · exact k
    · rcases eq_or_ne R r with q | q
      · rw [mid q.symm] at h; exact absurd h (lt_irrefl 0)
      · exact absurd (le_of_lt (high (lt_of_le_of_ne k q))) (not_le_of_lt h)
  · rcases eq_or_ne r R with q | q
    · exact q
    · rcases lt_or_gt_of_ne q with k | k
      · exact absurd (low k) (by rw [h]; exact lt_irrefl 0)
      · exact absurd (high k) (by rw [h]; exact lt_irrefl 0)
  · rcases lt_or_le R r with k | k
    · exact k
    · rcases eq_or_ne r R with q | q
      · rw [mid q] at h; exact absurd h (lt_irrefl 0)
      · exact absurd (le_of_lt (low (lt_of_le_of_ne k q))) (not_le_of_lt h)

/-- Competition is necessary: two repulsive terms never reverse. -/
theorem no_reversal_without_competition {A B r : K} (hA : 0 < A) (hB : 0 ≤ B) (hr : 0 < r)
    (d : Nat) : 0 < A + B * r ^ d :=
  add_pos_of_pos hA (mul_nonneg hB (le_of_lt (pow_pos hr d)))

/-- Merging of two turning points. In the coordinate `x = (σ/r)^6` (Lennard-Jones) or
`x = exp(-a (r - r₀))` (Morse) the reduced level equation is `x² - x = c`. Two distinct levels
are separated by exactly `√(1 + 4c)`, so the exponent is one half with no correction. -/
theorem turning_point_gap {x y c : K} (h : x ≠ y) (hx : x * x - x = c) (hy : y * y - y = c) :
    (x - y) * (x - y) = 1 + 4 * c := by
  have e : (x - y) * (x + y - 1) = 0 := by xlc [(1 : K) • hx; (-1 : K) • hy]
  have k := (mul_eq_zero e).resolve_left fun q => h (eq_of_sub_zero q)
  xlc [(-(x + y - 1)) • k; (2 : K) • hx; (2 : K) • hy]

/-- Fold of the rounding window. Surface pressure `a / R`, self-gravity `b R²` and strength `Y`
balance where `b R³ + a = Y R`. Two distinct positive balance radii satisfy an exact
square-root law with a strictly positive amplitude. -/
theorem rounding_window_fold {a b Y R₁ R₂ : K} (hb : 0 < b) (h1 : 0 < R₁) (h2 : 0 < R₂)
    (hne : R₁ ≠ R₂) (e1 : b * R₁ ^ 3 + a = Y * R₁) (e2 : b * R₂ ^ 3 + a = Y * R₂) :
    4 * Y ^ 3 - 27 * a ^ 2 * b =
        b ^ 3 * (2 * R₁ + R₂) ^ 2 * (R₁ + 2 * R₂) ^ 2 * (R₁ - R₂) ^ 2 ∧
      0 < b ^ 3 * (2 * R₁ + R₂) ^ 2 * (R₁ + 2 * R₂) ^ 2 := by
  have e : (R₁ - R₂) * (b * (R₁ * R₁ + R₁ * R₂ + R₂ * R₂) - Y) = 0 := by
    xlc [(1 : K) • e1; (-1 : K) • e2]
  have k := (mul_eq_zero e).resolve_left fun q => hne (eq_of_sub_zero q)
  have hY : Y = b * (R₁ * R₁ + R₁ * R₂ + R₂ * R₂) := by xlc [(-1 : K) • k]
  have ha : a = b * (R₁ * R₂ * (R₁ + R₂)) := by rw [hY] at e1; xlc [(1 : K) • e1]
  have two' : ∀ x y : K, 0 < x → 0 < y → 0 < 2 * x + y := fun x y hx hy =>
    add_pos_of_pos (mul_pos two_pos hx) (le_of_lt hy)
  constructor
  · rw [hY, ha]; xring
  · rw [show R₁ + 2 * R₂ = 2 * R₂ + R₁ from add_comm _ _]
    exact mul_pos (mul_pos (pow_pos hb 3) (pow_pos (two' _ _ h1 h2) 2))
      (pow_pos (two' _ _ h2 h1) 2)

/-- The window exists only above threshold: if some radius escapes both kinds of rounding,
then `27 a² b < 4 Y³`. -/
theorem rounding_window_threshold {a b Y R : K} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (h : b * R ^ 3 + a < Y * R) : 27 * a ^ 2 * b < 4 * Y ^ 3 := by
  let x := b * R ^ 3
  have hx : 0 < x := mul_pos hb (pow_pos hR 3)
  let z := Y * R
  have hz : 0 < z - (x + a) := lt_iff.1 h
  have hxa : 0 < x + a := add_pos_of_pos hx (le_of_lt ha)
  -- `4 z³ - 27 x a² = 4 (z³ - (x + a)³) + (2x - a)² (x + 4a)`
  have p1 : 0 < z := by
    refine lt_comb (add_pos_of_pos hz (le_of_lt hxa)) rfl (by xring)
  have p2 : 0 < (z - (x + a)) * (z * z + z * (x + a) + (x + a) * (x + a)) :=
    mul_pos hz (add_pos_of_pos (add_pos_of_pos (mul_pos p1 p1) (le_of_lt (mul_pos p1 hxa)))
      (le_of_lt (mul_pos hxa hxa)))
  have p3 : 0 ≤ (2 * x - a) * (2 * x - a) * (x + 4 * a) :=
    mul_nonneg (mul_self_nonneg _) (add_nonneg (le_of_lt hx)
      (mul_nonneg (by rw [show (4 : K) = 2 * 2 by xring]; exact le_of_lt (mul_pos two_pos two_pos))
        (le_of_lt ha)))
  have p4 : 0 < R ^ 3 * (4 * Y ^ 3 - 27 * a ^ 2 * b) := by
    have e : R ^ 3 * (4 * Y ^ 3 - 27 * a ^ 2 * b) =
        4 * ((z - (x + a)) * (z * z + z * (x + a) + (x + a) * (x + a))) +
          (2 * x - a) * (2 * x - a) * (x + 4 * a) := by
      show R ^ 3 * (4 * Y ^ 3 - 27 * a ^ 2 * b) =
        4 * ((Y * R - (b * R ^ 3 + a)) * (Y * R * (Y * R) + Y * R * (b * R ^ 3 + a) +
          (b * R ^ 3 + a) * (b * R ^ 3 + a))) +
          (2 * (b * R ^ 3) - a) * (2 * (b * R ^ 3) - a) * (b * R ^ 3 + 4 * a)
      xring
    rw [e]
    exact add_pos_of_pos (mul_pos (by
      rw [show (4 : K) = 2 * 2 by xring]; exact mul_pos two_pos two_pos) p2) p3
  exact lt_iff.2 (pos_of_mul_pos (pow_pos hR 3) p4)

end Reversal

/-- A crossover scale need not be rational: `r² = 2` has no solution `r = m / k`. -/
theorem crossover_can_be_irrational : ∀ N m k : Nat, m ≤ N → m * m = 2 * (k * k) → m = 0
  | 0, m, _, hm, _ => Nat.le_zero.1 hm
  | N + 1, m, k, hm, h => by
      match Nat.eq_zero_or_pos m with
      | .inl q => exact q
      | .inr q =>
        have hk : k < m := by
          refine Nat.lt_of_not_le fun hle => ?_
          have h1 : m * m ≤ k * k := Nat.mul_le_mul hle hle
          have h2 : 0 < k * k := Nat.mul_pos (Nat.lt_of_lt_of_le q hle) (Nat.lt_of_lt_of_le q hle)
          rw [h, Nat.two_mul] at h1
          exact absurd (Nat.lt_add_of_pos_right (n := k * k) h2) (Nat.not_lt_of_le h1)
        have hpar : m % 2 = 0 := by
          have h1 : m * m % 2 = 0 := by rw [h, Nat.mul_mod_right]
          match Nat.mod_two_eq_zero_or_one m with
          | .inl e => exact e
          | .inr e => rw [Nat.mul_mod, e] at h1; exact absurd h1 (by decide)
        have hm2 : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)).symm
        have h3 : k * k = 2 * (m / 2 * (m / 2)) := by
          have h4 : 2 * (k * k) = 2 * (2 * (m / 2 * (m / 2))) := by
            rw [← h]
            calc m * m = 2 * (m / 2) * (2 * (m / 2)) := by rw [← hm2]
              _ = 2 * (2 * (m / 2 * (m / 2))) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (m / 2)]
          exact Nat.eq_of_mul_eq_mul_left (by decide) h4
        have hk0 := crossover_can_be_irrational N k (m / 2)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk hm)) h3
        rw [hk0] at h
        exact (Nat.mul_eq_zero.1 h).elim id id

section Shell
attribute [local instance] Semiring.natCast
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

/-- `m` equal turns whose elementary step has half-angle tangent `s`, starting from zero and
ending at tangent one, an eighth of the circle. `T k` is the tangent after `k` steps, given by
the addition formula. For a regular polygon with `N = 2m` corners, `s = tan(π / 2N)`. -/
structure EqualTurns (m : Nat) (s : K) (T : Nat → K) : Prop where
  start : T 0 = 0
  step : ∀ k, k < m → T (k + 1) * (1 - s * T k) = T k + s
  range : ∀ k, k ≤ m → 0 ≤ T k ∧ T k ≤ 1
  close : T m = 1
  small : 0 ≤ s

/-- Closing up after `m` steps pins the step size: `1/(2m) ≤ s ≤ 1/m`, with no trigonometry. -/
theorem equal_turns_step_size {m : Nat} {s : K} {T : Nat → K} (h : EqualTurns m s T) :
    (m : K) * s ≤ 1 ∧ 1 ≤ 2 * ((m : K) * s) := by
  have key : ∀ k, k ≤ m → (k : K) * s ≤ T k ∧ T k ≤ 2 * ((k : K) * s) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [nc_zero, h.start]
        exact ⟨le_of_eq (by xring), le_of_eq (by xring)⟩
    | succ k ih =>
        intro hk
        have hk' := Nat.le_of_succ_le hk
        have ⟨i1, i2⟩ := ih hk'
        have st := h.step k hk
        have ⟨a0, a1⟩ := h.range k hk'
        have ⟨b0, b1⟩ := h.range (k + 1) hk
        rw [Semiring.natCast_add, nc_one]
        constructor
        · exact le_comb (add_nonneg (le_iff.1 i1) (mul_nonneg h.small (mul_nonneg a0 b0)))
            (comb_cons 1 st rfl) (by xring)
        · have p : 0 ≤ s * (1 - T k * T (k + 1)) := by
            refine mul_nonneg h.small ?_
            have q := add_nonneg (le_iff.1 a1) (mul_nonneg a0 (le_iff.1 b1))
            rw [show 1 - T k * T (k + 1) = 1 - T k + T k * (1 - T (k + 1)) by xring]; exact q
          exact le_comb (add_nonneg (le_iff.1 i2) p) (comb_cons (-1) st rfl) (by xring)
  have ⟨a, b⟩ := key m (Nat.le_refl m)
  rw [h.close] at a b
  exact ⟨a, b⟩

/-- Discrete-to-continuum defect of an equidistant shell, two-sided. For `N = 2m` equidistant
points let `δ = 2s²/(1+s²)`, the sagitta of a side in units of the radius, equal to one minus
the ratio of inscribed to circumscribed perimeter. Then `2/(N²+1) ≤ δ ≤ 8/N²`. -/
theorem shell_defect_two_sided {m : Nat} {s δ : K} {T : Nat → K} (h : EqualTurns m s T)
    (hδ : δ * (1 + s * s) = 2 * (s * s)) :
    (2 * (m : K)) * (2 * (m : K)) * δ ≤ 8 ∧ 2 ≤ ((2 * (m : K)) * (2 * (m : K)) + 1) * δ := by
  have ⟨a, b⟩ := equal_turns_step_size h
  let t := (m : K) * s
  have hs2 := mul_self_nonneg s
  have hpos : (0 : K) < 1 + s * s := add_pos_of_pos one_pos hs2
  have ht : 0 ≤ t := by
    refine nonneg_of_mul_nonneg two_pos (le_trans (le_of_lt one_pos) b)
  have hδ0 : 0 ≤ δ := by
    refine nonneg_of_mul_nonneg hpos ?_
    rw [mul_comm, hδ]; exact mul_nonneg (le_of_lt two_pos) hs2
  have four : (0 : K) ≤ 4 := by
    rw [show (4 : K) = 2 * 2 by xring]; exact le_of_lt (mul_pos two_pos two_pos)
  constructor
  · -- `4 m² δ = 8 t² - 4 m² δ s²`
    have p1 : 0 ≤ (1 - t) * (1 + t) := mul_nonneg (le_iff.1 a) (add_nonneg (le_of_lt one_pos) ht)
    have p2 : 0 ≤ δ * (t * t) := mul_nonneg hδ0 (mul_self_nonneg t)
    refine le_comb (add_nonneg (mul_nonneg (mul_nonneg four (le_of_lt two_pos)) p1)
      (mul_nonneg four p2)) (comb_cons (-(4 * ((m : K) * (m : K)))) hδ rfl) ?_
    show 8 - 2 * (m : K) * (2 * (m : K)) * δ = 4 * 2 * ((1 - (m : K) * s) * (1 + (m : K) * s)) +
      4 * (δ * ((m : K) * s * ((m : K) * s))) + _
    xring
  · have p1 : 0 ≤ (2 * t - 1) * (2 * t + 1) :=
      mul_nonneg (le_iff.1 b) (add_nonneg (mul_nonneg (le_of_lt two_pos) ht) (le_of_lt one_pos))
    refine le_iff.2 (nonneg_of_mul_nonneg hpos ?_)
    have e : (1 + s * s) * ((2 * (m : K) * (2 * (m : K)) + 1) * δ - 2) =
        2 * ((2 * t - 1) * (2 * t + 1)) := by
      show _ = 2 * ((2 * ((m : K) * s) - 1) * (2 * ((m : K) * s) + 1))
      xlc [(2 * (m : K) * (2 * (m : K)) + 1) • hδ]
    rw [e]; exact mul_nonneg (le_of_lt two_pos) p1

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Three-point curvature has no defect at all. For chords `u, w` from one point of a circle
with centre offset `c`, `|u|²|w|²|u - w|² = 4 |c|² (u × w)²`, so the circle through any three
shell points has squared radius exactly `|c|²`, however few points the shell has. -/
theorem three_point_curvature_exact {u₁ u₂ w₁ w₂ c₁ c₂ : K}
    (hu : u₁ * u₁ + u₂ * u₂ = 2 * (u₁ * c₁ + u₂ * c₂))
    (hw : w₁ * w₁ + w₂ * w₂ = 2 * (w₁ * c₁ + w₂ * c₂)) :
    (u₁ * u₁ + u₂ * u₂) * (w₁ * w₁ + w₂ * w₂) *
        ((u₁ - w₁) * (u₁ - w₁) + (u₂ - w₂) * (u₂ - w₂)) =
      4 * (c₁ * c₁ + c₂ * c₂) * ((u₁ * w₂ - u₂ * w₁) * (u₁ * w₂ - u₂ * w₁)) := by
  have x : (u₁ * u₁ + u₂ * u₂) * w₂ - (w₁ * w₁ + w₂ * w₂) * u₂ =
      2 * c₁ * (u₁ * w₂ - u₂ * w₁) := by xlc [w₂ • hu; (-u₂) • hw]
  have y : (w₁ * w₁ + w₂ * w₂) * u₁ - (u₁ * u₁ + u₂ * u₂) * w₁ =
      2 * c₂ * (u₁ * w₂ - u₂ * w₁) := by xlc [(-w₁) • hu; u₁ • hw]
  have e : (u₁ * u₁ + u₂ * u₂) * (w₁ * w₁ + w₂ * w₂) *
        ((u₁ - w₁) * (u₁ - w₁) + (u₂ - w₂) * (u₂ - w₂)) =
      ((u₁ * u₁ + u₂ * u₂) * w₂ - (w₁ * w₁ + w₂ * w₂) * u₂) ^ 2 +
        ((w₁ * w₁ + w₂ * w₂) * u₁ - (u₁ * u₁ + u₂ * u₂) * w₁) ^ 2 := by xring
  rw [e, x, y]; xring

end Shell

/-! ## Deletion 4: closed orbits and lossless waves -/

section Orbits
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

/-- Ambient position: internal orbit `c` carried along at velocity `v`. -/
def ambient (c : K → Nat → K) (v : Nat → K) (t : K) : Nat → K := fun i => c t i + t * v i

/-- The orbit stays in planes with normal `ν`. -/
def Planar (n : Nat) (ν : Nat → K) (c : K → Nat → K) : Prop :=
  ∀ t t', dot n ν (fun i => c t' i - c t i) = 0

/-- Minimum ambient separation. Whatever the planar orbit does, two passages at times `t, t'`
satisfy `((ν·v)(t' - t))² ≤ |ν|² |x(t') - x(t)|²`. -/
theorem helical_separation {c : K → Nat → K} {v ν : Nat → K} (hc : Planar n ν c) (t t' : K) :
    dot n ν v * (t' - t) * (dot n ν v * (t' - t)) ≤ dot n ν ν *
      dot n (fun i => ambient c v t' i - ambient c v t i)
        (fun i => ambient c v t' i - ambient c v t i) := by
  have e : dot n ν (fun i => ambient c v t' i - ambient c v t i) = dot n ν v * (t' - t) := by
    have : dot n ν (fun i => ambient c v t' i - ambient c v t i) =
        dot n ν (fun i => 1 * (c t' i - c t i) + (t' - t) * v i) :=
      dot_congr (fun _ _ => rfl) fun i _ => by
        show c t' i + t' * v i - (c t i + t * v i) = _; xring
    rw [this, dot_comb_right, hc t t']; xring
  have h := cauchy_schwarz (n := n) ν fun i => ambient c v t' i - ambient c v t i
  rw [e] at h; exact h

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The bound is attained at every internal return when the drift is along the normal. -/
theorem helical_separation_attained {c : K → Nat → K} {ν : Nat → K} (a : K) {t t' : K}
    (h : ∀ i, i < n → c t' i = c t i) :
    dot n ν ν * dot n (fun i => ambient c (fun i => a * ν i) t' i - ambient c (fun i => a * ν i) t i)
        (fun i => ambient c (fun i => a * ν i) t' i - ambient c (fun i => a * ν i) t i) =
      dot n ν (fun i => a * ν i) * (t' - t) * (dot n ν (fun i => a * ν i) * (t' - t)) := by
  have e : ∀ i, i < n → ambient c (fun i => a * ν i) t' i - ambient c (fun i => a * ν i) t i =
      (t' - t) * a * ν i := fun i hi => by
    show c t' i + t' * (a * ν i) - (c t i + t * (a * ν i)) = _; rw [h i hi]; xring
  rw [dot_congr e e, dot_smul, dot_comm ν (fun i => (t' - t) * a * ν i), dot_smul,
    dot_comm ν (fun i => a * ν i), dot_smul]
  xring

/-- No return. If the drift has a component along the orbit normal, no ambient point is ever
visited twice. -/
theorem helical_no_return {c : K → Nat → K} {v ν : Nat → K} (hc : Planar n ν c)
    (hv : dot n ν v ≠ 0) {t t' : K} (ht : t ≠ t') :
    ¬∀ i, i < n → ambient c v t' i = ambient c v t i := by
  intro h
  have b := helical_separation hc (v := v) t t'
  have z : Null n fun i => ambient c v t' i - ambient c v t i := fun i hi => by
    show ambient c v t' i - ambient c v t i = 0; rw [h i hi, sub_self]
  rw [dot_null z, mul_zero] at b
  rcases mul_eq_zero (eq_zero_of_mul_self b) with q | q
  · exact hv q
  · exact ht (eq_of_sub_zero q).symm

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Drift alone is not enough. A unit circular orbit with half-period 2 carried in its own
plane at speed 1 returns to its starting point after half a turn. -/
theorem in_plane_drift_can_return {c : K → Nat → K} (h0 : ∀ i, i < 3 → c 0 i = vec 1 0 0 i)
    (h2 : ∀ i, i < 3 → c 2 i = vec (-1) 0 0 i) :
    ∀ i, i < 3 → ambient c (vec 1 0 0) 2 i = ambient c (vec 1 0 0) 0 i := by
  intro i hi
  show c 2 i + 2 * vec 1 0 0 i = c 0 i + 0 * vec 1 0 0 i
  rw [h0 i hi, h2 i hi]; revert i
  refine lt_three ?_ ?_ ?_ <;> simp only [vec] <;> xring

end Orbits

section Frames
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Return is a property of a frame. For any two events at different times exactly one uniform
frame velocity `w` makes them happen at the same place. -/
theorem unique_frame_of_return {t t' : K} (ht : t' - t ≠ 0) (x x' w : Nat → K) :
    (∀ i, i < n → x' i - w i * t' = x i - w i * t) ↔
      ∀ i, i < n → w i = (x' i - x i) * (t' - t)⁻¹ := by
  have h := mul_inv ht
  constructor
  · intro k i hi
    have := k i hi
    xlc [(-(t' - t)⁻¹) • this; (-w i) • h]
  · intro k i hi
    rw [k i hi]; xlc [(-(x' i - x i)) • h]

end Frames

section Waves
attribute [local instance] Semiring.natCast
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

/-- Loss per cycle `g`, after `n` cycles: the retained energy obeys
`1 - n g ≤ (1 - g)ⁿ ≤ 1 / (1 + n g)`. The product `n g` alone decides. -/
theorem retained_energy_bounds {g : K} (h0 : 0 ≤ g) (h1 : g ≤ 1) : ∀ n : Nat,
    1 - (n : K) * g ≤ (1 - g) ^ n ∧ (1 + (n : K) * g) * (1 - g) ^ n ≤ 1
  | 0 => by
      rw [nc_zero, Semiring.pow_zero]
      exact ⟨le_of_eq (by xring), le_of_eq (by xring)⟩
  | n + 1 => by
      have ⟨a, b⟩ := retained_energy_bounds h0 h1 n
      have hn : (0 : K) ≤ (n : K) := by
        have : ∀ m : Nat, (0 : K) ≤ (m : K) := fun m => by
          induction m with
          | zero => rw [nc_zero]; exact le_refl 0
          | succ m im =>
              rw [Semiring.natCast_add, nc_one]; exact add_nonneg im (le_of_lt one_pos)
        exact this n
      have h1' := le_iff.1 h1
      have hg2 := mul_self_nonneg g
      have hP := pow_nonneg h1' n
      rw [Semiring.natCast_add, nc_one, Semiring.pow_succ]
      constructor
      · exact le_comb (add_nonneg (mul_nonneg (le_iff.1 a) h1') (mul_nonneg hn hg2)) rfl (by xring)
      · exact le_comb (add_nonneg (le_iff.1 b)
          (mul_nonneg (mul_nonneg (add_nonneg hn (le_of_lt one_pos)) hg2) hP)) rfl (by xring)

/-- The lossless limit is not uniform in time. At fixed `n` the loss is at most `n g`, so it
vanishes with `g`. Yet for every `g > 0`, however small, at least half the energy is gone once
`n g ≥ 1`. -/
theorem lossless_limit_not_uniform {g : K} (h0 : 0 < g) (h1 : g ≤ 1) :
    (∀ n : Nat, 1 - (1 - g) ^ n ≤ (n : K) * g) ∧
      ∀ n : Nat, 1 ≤ (n : K) * g → 2 * (1 - g) ^ n ≤ 1 := by
  constructor
  · intro n
    have a := (retained_energy_bounds (le_of_lt h0) h1 n).1
    exact le_comb (le_iff.1 a) rfl (by xring)
  · intro n hn
    have b := (retained_energy_bounds (le_of_lt h0) h1 n).2
    have hP := pow_nonneg (le_iff.1 h1) n
    exact le_comb (add_nonneg (le_iff.1 b) (mul_nonneg (le_iff.1 hn) hP)) rfl (by xring)

/-- The two iterated limits differ. In an Archimedean field no threshold `g₀ > 0` keeps more
than half the energy for all smaller losses and all times. -/
theorem no_uniform_lossless_threshold (arch : ∀ g : K, 0 < g → ∃ n : Nat, 1 ≤ (n : K) * g) :
    ¬∃ g₀ : K, 0 < g₀ ∧ g₀ ≤ 1 ∧ ∀ g, 0 < g → g ≤ g₀ → ∀ n : Nat, 1 < 2 * (1 - g) ^ n := by
  rintro ⟨g, h0, h1, h⟩
  have ⟨n, hn⟩ := arch g h0
  exact not_le_of_lt (h g h0 (le_refl g) n) ((lossless_limit_not_uniform h0 h1).2 n hn)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Exact discrete energy ledger of a damped oscillator under the midpoint rule with step `η`:
the wave loses `γ η ((p + p')/2)²`, the bath gains it, and the total is unchanged. -/
theorem midpoint_energy_ledger {q p q' p' b b' γ η : K} (h1 : 2 * (q' - q) = η * (p + p'))
    (h2 : 2 * (p' - p) = -(η * (q + q')) - γ * η * (p + p'))
    (h3 : 4 * (b' - b) = γ * η * ((p + p') * (p + p'))) :
    2 * (q' * q' + p' * p') - 2 * (q * q + p * p) = -(γ * η * ((p + p') * (p + p'))) ∧
      2 * (q' * q' + p' * p') + 4 * b' = 2 * (q * q + p * p) + 4 * b := by
  have a : 2 * (q' * q' + p' * p') - 2 * (q * q + p * p) =
      -(γ * η * ((p + p') * (p + p'))) := by
    xlc [(q + q') • h1; (p + p') • h2]
  exact ⟨a, by xlc [(1 : K) • a; (1 : K) • h3]⟩

end Waves

/-! ## Two further deletions: symmetry and locality -/

section Symmetry
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] {n : Nat}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- Conservation from symmetry, at one state. For a skew operator, the quantity with gradient
`c` is constant along the motion `J e` exactly when the energy is constant along `J c`, the
motion that this quantity generates. -/
theorem conserved_iff_symmetry {J : Nat → Nat → K} (hJ : Skew n J) (e c : Nat → K) :
    dot n (app n J e) c = 0 ↔ dot n (app n J c) e = 0 := by
  have h : dot n (app n J e) c = -dot n (app n J c) e := by
    rw [dot_comm (app n J e) c]; exact skew_adjoint hJ c e
  rw [h]
  constructor
  · intro k; xlc [(-1 : K) • k]
  · intro k; rw [k]; xring

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- With friction switched on, a symmetric quantity drifts at the exact rate `cᵀ M s`. Symmetry
of the energy alone no longer conserves anything except what `M` also annihilates. -/
theorem symmetric_quantity_drift {J M : Nat → Nat → K} (hJ : Skew n J) {e s c : Nat → K}
    (h : dot n (app n J c) e = 0) : dot n (flow n J M e s) c = dot n (app n M s) c := by
  rw [dot_flow, (conserved_iff_symmetry hJ e c).2 h]; xring

end Symmetry

section Locality
variable {X S : Type u}

/-- Sites whose state at time zero can matter at `x` after `t` steps, for neighbour relation `N`. -/
def Reach (N : X → X → Prop) : Nat → X → X → Prop
  | 0, x, y => x = y
  | t + 1, x, y => ∃ z, N x z ∧ Reach N t z y

/-- `t` applications of the update rule `F`. -/
def run (F : (X → S) → X → S) : Nat → (X → S) → X → S
  | 0, a => a
  | t + 1, a => F (run F t a)

/-- Finite signal speed is locality, on any set of sites. The value at `x` after `t` steps is
fixed by the initial data in the `t`-step cone, for all `t`, exactly when one update reads only
neighbours. Deleting locality therefore breaks the cone at the very first step. -/
theorem causal_cone_iff_local {N : X → X → Prop} {F : (X → S) → X → S} :
    (∀ t a b x, (∀ y, Reach N t x y → a y = b y) → run F t a x = run F t b x) ↔
      ∀ a b x, (∀ z, N x z → a z = b z) → F a x = F b x := by
  constructor
  · intro h a b x k
    exact h 1 a b x fun y ⟨z, hz, e⟩ => by
      have e' : z = y := e
      rw [← e']; exact k z hz
  · intro h t a b
    induction t with
    | zero => exact fun x k => k x rfl
    | succ t ih => exact fun x k => h _ _ x fun z hz => ih z fun y hy => k y ⟨z, hz, hy⟩

end Locality
end AxiomDeletion
