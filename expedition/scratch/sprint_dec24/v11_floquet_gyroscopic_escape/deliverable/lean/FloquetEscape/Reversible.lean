import FloquetEscape.Pulse
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 5. Reversible motion, gyroscopic certificates and damping -/

section Reversible
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- **Rotation defeats strict storage.** In any state space, let `B` be a symmetric form and `A` a flow with
`A (A x) = -om x` as seen by `B`, `om > 0`. Then the drift `B x (A x)` of the storage changes sign between
`x` and `A x`, so it is not negative on all nonzero states. -/
theorem rotation_defeats_storage {V : Type} (B : V → V → K) (sym : ∀ x y, B x y = B y x) (A : V → V) {om : K}
    (h0 : 0 < om) (hA : ∀ x y, B y (A (A x)) = -(om * B y x)) (x : V) :
    ¬ (B x (A x) < 0 ∧ B (A x) (A (A x)) < 0) := by
  rintro ⟨h1, h2⟩
  rw [hA, sym (A x) x] at h2
  have := mul_pos h0 (show 0 < -B x (A x) by grind)
  grind

/-- **Skew flow, any dimension.** For `J` skew and any symmetric `P` the drifts of the storage `x P x` at the
unit vectors add up to zero, so they are not all negative. -/
theorem skew_defeats_storage {n : Nat} (hn : 0 < n) (P J : Nat → Nat → K) (hP : ∀ i k, P i k = P k i)
    (hJ : ∀ i k, J i k = -J k i) :
    sum n (fun i => sum n fun k => P i k * J k i) = 0 ∧ ¬ ∀ i, i < n → sum n (fun k => P i k * J k i) < 0 := by
  have z : sum n (fun i => sum n fun k => P i k * J k i) = 0 := by
    have a := sum_comm (fun i k => P i k * J k i) n n
    have b : sum n (fun k => sum n fun i => P i k * J k i)
        = (-1) * sum n (fun i => sum n fun k => P i k * J k i) := by
      rw [← sum_mul]
      refine sum_congr fun k _ => ?_
      rw [← sum_mul]
      exact sum_congr fun i _ => by rw [hP i k, hJ k i]; grind
    rw [b] at a; grind
  refine ⟨z, fun h => ?_⟩
  have a := sum_eq_zero (f := fun i => (-1) * sum n (fun k => P i k * J k i)) (n := n)
    (fun i hi => by have := h i hi; grind) (by rw [sum_mul, z]; grind) 0 hn
  have := h 0 hn
  grind

/-- **The pair is needed.** With `J` skew, `J s = 0`, `M e = 0` and `M` symmetric, the motion `F = J e + M s`
keeps the energy and changes the entropy by `s M s`. -/
theorem metriplectic_pair {n : Nat} (J M : Nat → Nat → K) (e s : Nat → K) (hJ : ∀ i k, J i k = -J k i)
    (hM : ∀ i k, M i k = M k i) (hs : ∀ i, i < n → sum n (fun k => J i k * s k) = 0)
    (he : ∀ i, i < n → sum n (fun k => M i k * e k) = 0) :
    let F : Nat → K := fun i => sum n (fun k => J i k * e k) + sum n (fun k => M i k * s k)
    sum n (fun i => e i * F i) = 0
      ∧ sum n (fun i => s i * F i) = sum n (fun i => sum n fun k => s i * (M i k * s k)) := by
  -- moving a matrix from one side of a pairing to the other
  have move : ∀ (Q : Nat → Nat → K) (c : K) (x y : Nat → K), (∀ i k, Q i k = c * Q k i) →
      sum n (fun i => x i * sum n (fun k => Q i k * y k)) = c * sum n (fun i => y i * sum n (fun k => Q i k * x k)) := by
    intro Q c x y hQ
    have a : sum n (fun i => x i * sum n (fun k => Q i k * y k)) = sum n (fun i => sum n fun k => x i * (Q i k * y k)) :=
      sum_congr fun i _ => (sum_mul _ _ _).symm
    rw [a, sum_comm, ← sum_mul]
    refine sum_congr fun k _ => ?_
    rw [← sum_mul, ← sum_mul]
    exact sum_congr fun i _ => by rw [hQ i k]; grind
  have split : ∀ x : Nat → K, sum n (fun i => x i * (sum n (fun k => J i k * e k) + sum n (fun k => M i k * s k)))
      = sum n (fun i => x i * sum n (fun k => J i k * e k)) + sum n (fun i => x i * sum n (fun k => M i k * s k)) := by
    intro x; rw [← sum_add]; exact sum_congr fun i _ => by grind
  have null : ∀ (Q : Nat → Nat → K) (x y : Nat → K), (∀ i, i < n → sum n (fun k => Q i k * y k) = 0) →
      sum n (fun i => x i * sum n (fun k => Q i k * y k)) = 0 := by
    intro Q x y h
    exact (sum_congr fun i hi => by rw [h i hi]; grind).trans (sum_zero n)
  dsimp only
  constructor
  · rw [split, move M 1 e s (fun i k => by rw [hM i k]; grind), null M s e he]
    have a := move J (-1) e e (fun i k => by rw [hJ i k]; grind)
    grind
  · rw [split, move J (-1) s e (fun i k => by rw [hJ i k]; grind), null J e s hs]
    have a : sum n (fun i => s i * sum n (fun k => M i k * s k)) = sum n (fun i => sum n fun k => s i * (M i k * s k)) :=
      sum_congr fun i _ => (sum_mul _ _ _).symm
    rw [a]; grind
end Reversible

/-! ### Two degrees of freedom -/

/-- Position `(x, y)` and velocity `(u, v)`. -/
@[ext] structure Z4 (K : Type) where
  x : K
  y : K
  u : K
  v : K

/-- A quadratic form in `(x, y, u, v)`: the coefficients of the squares and of the doubled products. -/
structure Q4 (K : Type) where
  xx : K
  yy : K
  uu : K
  vv : K
  xy : K
  xu : K
  xv : K
  yu : K
  yv : K
  uv : K

/-- `x'' = a x - n y + g y' - d x'`, `y'' = b y + n x - g x' - e y'`: static stiffness `-diag(a, b)`, so positive
`a`, `b` are unstable directions; gyroscopic coupling `g`; damping `d`, `e`; circulatory force `n`. -/
structure Sys (K : Type) where
  a : K
  b : K
  g : K
  d : K
  e : K
  n : K

section TwoDof
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Z4
def nsq (z : Z4 K) : K := z.x * z.x + z.y * z.y + z.u * z.u + z.v * z.v
def zero : Z4 K := ⟨0, 0, 0, 0⟩
theorem nsq_nonneg (z : Z4 K) : 0 ≤ z.nsq := by
  have := sq_nonneg z.x; have := sq_nonneg z.y; have := sq_nonneg z.u; have := sq_nonneg z.v
  unfold nsq; grind
theorem nsq_pos {z : Z4 K} (h : z ≠ zero) : 0 < z.nsq := by
  have hx := sq_nonneg z.x; have hy := sq_nonneg z.y; have hu := sq_nonneg z.u; have hv := sq_nonneg z.v
  by_cases k : z.nsq = 0
  · unfold nsq at k
    have a : z.x * z.x = 0 := by grind
    have b : z.y * z.y = 0 := by grind
    have c : z.u * z.u = 0 := by grind
    have d : z.v * z.v = 0 := by grind
    exact absurd (Z4.ext (by show z.x = 0; grind) (by show z.y = 0; grind) (by show z.u = 0; grind)
      (by show z.v = 0; grind)) h
  · have := nsq_nonneg z; grind
/-- `z + c w`. -/
def along (z : Z4 K) (c : K) (w : Z4 K) : Z4 K := ⟨z.x + c * w.x, z.y + c * w.y, z.u + c * w.u, z.v + c * w.v⟩
end Z4

namespace Q4
/-- The symmetric bilinear form. -/
def pol (P : Q4 K) (z w : Z4 K) : K :=
  P.xx * (z.x * w.x) + P.yy * (z.y * w.y) + P.uu * (z.u * w.u) + P.vv * (z.v * w.v)
    + P.xy * (z.x * w.y + z.y * w.x) + P.xu * (z.x * w.u + z.u * w.x) + P.xv * (z.x * w.v + z.v * w.x)
    + P.yu * (z.y * w.u + z.u * w.y) + P.yv * (z.y * w.v + z.v * w.y) + P.uv * (z.u * w.v + z.v * w.u)
def val (P : Q4 K) (z : Z4 K) : K := P.pol z z
def size (P : Q4 K) : K := P.xx * P.xx + P.yy * P.yy + P.uu * P.uu + P.vv * P.vv + P.xy * P.xy
  + P.xu * P.xu + P.xv * P.xv + P.yu * P.yu + P.yv * P.yv + P.uv * P.uv + 4

theorem size_pos (P : Q4 K) : 0 < P.size := by
  have h1 := sq_nonneg P.xx; have h2 := sq_nonneg P.yy; have h3 := sq_nonneg P.uu; have h4 := sq_nonneg P.vv
  have h5 := sq_nonneg P.xy; have h6 := sq_nonneg P.xu; have h7 := sq_nonneg P.xv; have h8 := sq_nonneg P.yu
  have h9 := sq_nonneg P.yv; have h10 := sq_nonneg P.uv
  unfold size; grind

/-- `p a b * 2 ≤ p^2 a^2 + b^2` and `p a^2 ≤ (p^2 + 1) a^2`, summed over all coefficients. -/
theorem val_le (P : Q4 K) (z : Z4 K) : P.val z ≤ P.size * z.nsq := by
  have t : ∀ p a b s : K, 0 ≤ s → 2 * (p * (a * b)) ≤ p * p * (a * a + s) + b * b := fun p a b s hs => by
    have h1 := sq_nonneg (p * a - b)
    have h2 := mul_nonneg (sq_nonneg p) hs
    grind
  have q : ∀ p a s : K, 0 ≤ s → p * (a * a) ≤ p * p * (a * a + s) + a * a := fun p a s hs => by
    have h1 := sq_nonneg (p * a - a); have h2 := sq_nonneg (p * a); have h3 := sq_nonneg a
    have h4 := mul_nonneg (sq_nonneg p) hs
    grind
  have hx := sq_nonneg z.x; have hy := sq_nonneg z.y; have hu := sq_nonneg z.u; have hv := sq_nonneg z.v
  have h1 := q P.xx z.x (z.y * z.y + z.u * z.u + z.v * z.v) (by grind)
  have h2 := q P.yy z.y (z.x * z.x + z.u * z.u + z.v * z.v) (by grind)
  have h3 := q P.uu z.u (z.x * z.x + z.y * z.y + z.v * z.v) (by grind)
  have h4 := q P.vv z.v (z.x * z.x + z.y * z.y + z.u * z.u) (by grind)
  have h5 := t P.xy z.x z.y (z.y * z.y + z.u * z.u + z.v * z.v) (by grind)
  have h6 := t P.xu z.x z.u (z.y * z.y + z.u * z.u + z.v * z.v) (by grind)
  have h7 := t P.xv z.x z.v (z.y * z.y + z.u * z.u + z.v * z.v) (by grind)
  have h8 := t P.yu z.y z.u (z.x * z.x + z.u * z.u + z.v * z.v) (by grind)
  have h9 := t P.yv z.y z.v (z.x * z.x + z.u * z.u + z.v * z.v) (by grind)
  have h10 := t P.uv z.u z.v (z.x * z.x + z.y * z.y + z.v * z.v) (by grind)
  simp only [val, pol, size, Z4.nsq]
  grind
end Q4

/-- The vector field. -/
def Sys.flow (S : Sys K) (z : Z4 K) : Z4 K :=
  ⟨z.u, z.v, S.a * z.x - S.n * z.y + S.g * z.v - S.d * z.u, S.b * z.y + S.n * z.x - S.g * z.u - S.e * z.v⟩

/-- One implicit midpoint step of length `2 q`: the step from `z` to `w` is `2 q` times the field at the point
`m` halfway between them. This rational map keeps or lowers a quadratic form exactly when the flow does. -/
def Step (S : Sys K) (q : K) (z w : Z4 K) : Prop :=
  ∃ m : Z4 K, z = m.along (-q) (S.flow m) ∧ w = m.along q (S.flow m)

theorem step_is_midpoint {S : Sys K} {q : K} {z w : Z4 K} (h : Step S q z w) :
    ∃ m : Z4 K, 2 * m.x = z.x + w.x ∧ 2 * m.y = z.y + w.y ∧ 2 * m.u = z.u + w.u ∧ 2 * m.v = z.v + w.v
      ∧ w = z.along (2 * q) (S.flow m) := by
  obtain ⟨m, rfl, rfl⟩ := h
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Z4.along, Z4.mk.injEq]
  all_goals grind

/-- The change of any quadratic form over a step is `4 q` times its drift at the midpoint. -/
theorem step_val (P : Q4 K) (q : K) (m f : Z4 K) :
    P.val (m.along q f) - P.val (m.along (-q) f) = 4 * q * P.pol m f := by
  simp only [Q4.val, Q4.pol, Z4.along]; grind

/-- Orbits of the step map. -/
def Orbit (S : Sys K) (q : K) (z : Nat → Z4 K) : Prop := ∀ n, Step S q (z n) (z (n + 1))

def Sys.size (S : Sys K) : K :=
  S.a * S.a + S.b * S.b + S.g * S.g + S.d * S.d + S.e * S.e + S.n * S.n + 1

theorem Sys.size_pos (S : Sys K) : 0 < S.size := by
  have := sq_nonneg S.a; have := sq_nonneg S.b; have := sq_nonneg S.g; have := sq_nonneg S.d
  have := sq_nonneg S.e; have := sq_nonneg S.n
  unfold Sys.size; grind

/-- Cauchy's inequality for four terms. -/
theorem cauchy4 (a b c d x y u v : K) : (a * x + b * y + c * u + d * v) * (a * x + b * y + c * u + d * v)
    ≤ (a * a + b * b + c * c + d * d) * (x * x + y * y + u * u + v * v) := by
  have := sq_nonneg (a * y - b * x); have := sq_nonneg (a * u - c * x); have := sq_nonneg (a * v - d * x)
  have := sq_nonneg (b * u - c * y); have := sq_nonneg (b * v - d * y); have := sq_nonneg (c * v - d * u)
  grind

theorem flow_le (S : Sys K) (m : Z4 K) : (S.flow m).nsq ≤ 2 * (S.size * m.nsq) := by
  have h1 := cauchy4 S.a (-S.n) (-S.d) S.g m.x m.y m.u m.v
  have h2 := cauchy4 S.n S.b (-S.g) (-S.e) m.x m.y m.u m.v
  have nn := Z4.nsq_nonneg m
  have k := fun c : K => mul_nonneg (sq_nonneg c) nn
  have ka := k S.a; have kb := k S.b; have kg := k S.g; have kd := k S.d; have ke := k S.e; have kn := k S.n
  have hx := sq_nonneg m.x; have hy := sq_nonneg m.y; have hu := sq_nonneg m.u; have hv := sq_nonneg m.v
  simp only [Sys.flow, Sys.size, Z4.nsq] at *
  grind

/-- The start of a step is controlled by its midpoint. -/
theorem start_le (S : Sys K) (q : K) (m : Z4 K) :
    (m.along (-q) (S.flow m)).nsq ≤ (2 + 4 * (q * q * S.size)) * m.nsq := by
  have f := mul_le_mul_left (sq_nonneg q) (flow_le S m)
  generalize S.flow m = w at *
  have h1 := sq_nonneg (m.x + q * w.x); have h2 := sq_nonneg (m.y + q * w.y)
  have h3 := sq_nonneg (m.u + q * w.u); have h4 := sq_nonneg (m.v + q * w.v)
  simp only [Z4.nsq, Z4.along] at *
  grind

theorem below (a b : K) (ha : 0 < a) (hb : 0 < b) : ∃ c, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases Std.le_total (a := a) (b := b) with h | h
  · exact ⟨a, ha, by grind, h⟩
  · exact ⟨b, hb, h, by grind⟩

/-- **Growth certificate.** If the drift of `V` is at least `c` times the squared length, every orbit that
starts where `V` is positive leaves every ball and does not return. -/
theorem growth (Ar : Arch K) {S : Sys K} {q c : K} (hq : 0 < q) (hc : 0 < c) {V : Q4 K}
    (h : ∀ m, c * m.nsq ≤ V.pol m (S.flow m)) {z : Nat → Z4 K} (o : Orbit S q z) (h0 : 0 < V.val (z 0)) :
    Diverges fun n => (z n).nsq := by
  intro R
  let C := 2 + 4 * (q * q * S.size)
  have hC : 0 < C := by have := mul_pos (mul_pos hq hq) S.size_pos; grind
  have hCV := mul_pos V.size_pos hC
  have hk := div_pos (mul_pos (show 0 < 4 * q by grind) hc) hCV
  have hkm := mul_div_self (b := 4 * q * c) hCV
  generalize 4 * q * c / (V.size * C) = k at hk hkm
  have grow : ∀ n, pw (1 + k) n * V.val (z 0) ≤ V.val (z n) := by
    intro n
    induction n with
    | zero => show 1 * _ ≤ _; grind
    | succ n ih =>
      obtain ⟨m, e1, e2⟩ := o n
      have a := step_val V q m (S.flow m)
      rw [← e1, ← e2] at a
      have b := mul_le_mul_left (show 0 ≤ 4 * q by grind) (h m)
      have d := start_le S q m
      rw [← e1] at d
      have e := V.val_le (z n)
      have f := mul_le_mul_left (Std.le_of_lt V.size_pos) d
      -- so V (z n) is at most size * C * |m|^2, and k times that is 4 q c |m|^2
      have g : V.val (z n) ≤ V.size * C * m.nsq := by
        have : V.size * (C * m.nsq) = V.size * C * m.nsq := by grind
        rw [← this]; exact Std.le_trans e f
      have g' := mul_le_mul_left (Std.le_of_lt hk) g
      have g2 : k * (V.size * C * m.nsq) = 4 * q * c * m.nsq := by rw [← hkm]; grind
      rw [g2] at g'
      have p := pw_nonneg (r := 1 + k) (by grind) n
      have i := mul_le_mul_left (show 0 ≤ 1 + k by grind) ih
      show (1 + k) * pw (1 + k) n * _ ≤ _
      grind
  have r := div_pos V.size_pos h0
  obtain ⟨N, hN⟩ := pw_unbounded Ar hk (V.size / V.val (z 0) * (R * R + 1))
  refine ⟨N, fun n hle => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
  have hn := Std.lt_of_lt_of_le hN (pw_grow (show 1 ≤ 1 + k by grind) N j)
  generalize N + j = n at hn
  show R < (z n).nsq
  have a := mul_lt_mul_left h0 hn
  have b := grow n
  have c' := V.val_le (z n)
  have m := mul_div_self (b := V.size) h0
  have a2 : V.val (z 0) * (V.size / V.val (z 0) * (R * R + 1)) = V.size * (R * R + 1) := by rw [← m]; grind
  rw [a2] at a
  have s : 0 < V.size * ((z n).nsq - (R * R + 1)) := by grind
  have := pos_of_mul_pos V.size_pos s
  have := sq_nonneg (R - 1); have := sq_nonneg R
  grind

/-- **Decay certificate.** A form bounded below by the squared length whose drift is at most `-c` times the
squared length sends every orbit to zero, for every step length. -/
theorem decay (Ar : Arch K) {S : Sys K} {q c l : K} (hq : 0 < q) (hc : 0 < c) (hl : 0 < l) {V : Q4 K}
    (hV : ∀ z, l * z.nsq ≤ V.val z) (h : ∀ m, V.pol m (S.flow m) ≤ -(c * m.nsq)) {z : Nat → Z4 K}
    (o : Orbit S q z) : Vanishes fun n => (z n).nsq := by
  let C := 2 + 4 * (q * q * S.size)
  have hC : 0 < C := by have := mul_pos (mul_pos hq hq) S.size_pos; grind
  have hCV := mul_pos V.size_pos hC
  have hk := div_pos (mul_pos (show 0 < 4 * q by grind) hc) hCV
  have hkm := mul_div_self (b := 4 * q * c) hCV
  generalize 4 * q * c / (V.size * C) = k0 at hk hkm
  obtain ⟨k, k1, k2, k3⟩ := below k0 1 hk (by grind)
  have vn : ∀ z, 0 ≤ V.val z := fun z => by
    have := mul_nonneg (Std.le_of_lt hl) z.nsq_nonneg; have := hV z; grind
  have shrink : ∀ n, V.val (z n) ≤ pw (1 - k) n * V.val (z 0) := by
    intro n
    induction n with
    | zero => show _ ≤ 1 * _; grind
    | succ n ih =>
      obtain ⟨m, e1, e2⟩ := o n
      have a := step_val V q m (S.flow m)
      rw [← e1, ← e2] at a
      have b := mul_le_mul_left (show 0 ≤ 4 * q by grind) (h m)
      have d := start_le S q m
      rw [← e1] at d
      have e := V.val_le (z n)
      have f := mul_le_mul_left (Std.le_of_lt V.size_pos) d
      have g : V.val (z n) ≤ V.size * C * m.nsq := by
        have : V.size * (C * m.nsq) = V.size * C * m.nsq := by grind
        rw [← this]; exact Std.le_trans e f
      have g' := mul_le_mul_left (Std.le_of_lt hk) g
      have g2 : k0 * (V.size * C * m.nsq) = 4 * q * c * m.nsq := by rw [← hkm]; grind
      rw [g2] at g'
      have g3 := mul_nonneg (show 0 ≤ k0 - k by grind) (vn (z n))
      have i := mul_le_mul_left (show 0 ≤ 1 - k by grind) ih
      show _ ≤ (1 - k) * pw (1 - k) n * _
      grind
  intro e he
  have p : 0 < V.val (z 0) + 1 := by have := vn (z 0); grind
  obtain ⟨N, hN⟩ := pw_vanish Ar (show 0 ≤ 1 - k by grind) (by grind) (div_pos (mul_pos hl he) p)
  refine ⟨N, fun n hn => ?_⟩
  have a := (lt_div_iff p).1 (hN n hn)
  have b := shrink n
  have d := hV (z n)
  have f := pw_nonneg (r := 1 - k) (by grind) n
  have : 0 < l * (e - (z n).nsq) := by grind
  have := pos_of_mul_pos hl this
  show (z n).nsq < e
  grind

/-- **Boundedness certificate.** A conserved form bounded below by the squared length bounds every orbit
by its start, for every step length. -/
theorem bounded {S : Sys K} {q l : K} (hl : 0 < l) {V : Q4 K} (hV : ∀ z, l * z.nsq ≤ V.val z)
    (h : ∀ m, V.pol m (S.flow m) = 0) {z : Nat → Z4 K} (o : Orbit S q z) (n : Nat) :
    (z n).nsq ≤ V.size / l * (z 0).nsq := by
  have c : ∀ n, V.val (z n) = V.val (z 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨m, e1, e2⟩ := o n
      have a := step_val V q m (S.flow m)
      rw [← e1, ← e2, h] at a; grind
  have a := hV (z n); have b := V.val_le (z 0)
  rw [c] at a
  have m := mul_div_self (b := V.size) hl
  have : 0 ≤ l * (V.size / l * (z 0).nsq - (z n).nsq) := by
    have : l * (V.size / l * (z 0).nsq - (z n).nsq) = l * (V.size / l) * (z 0).nsq - l * (z n).nsq := by grind
    rw [this, m]; grind
  have := nonneg_of_mul_nonneg hl this
  grind

/-- Two linear equations with a positive determinant have a solution. -/
theorem cramer {A B G : K} (r1 r2 : K) (h : 0 < A * B + G * G) :
    ∃ x y, A * x - G * y = r1 ∧ G * x + B * y = r2 := by
  have e1 := mul_div_self (b := B * r1 + G * r2) h
  have e2 := mul_div_self (b := A * r2 - G * r1) h
  refine ⟨(B * r1 + G * r2) / (A * B + G * G), (A * r2 - G * r1) / (A * B + G * G), ?_, ?_⟩
  all_goals
    generalize (B * r1 + G * r2) / (A * B + G * G) = x at *
    generalize (A * r2 - G * r1) / (A * B + G * G) = y at *
  · have : (A * B + G * G) * (A * x - G * y - r1) = 0 := by
      have : (A * B + G * G) * (A * x - G * y - r1)
          = A * ((A * B + G * G) * x) - G * ((A * B + G * G) * y) - (A * B + G * G) * r1 := by grind
      rw [this, e1, e2]; grind
    have := eq_zero_of_mul h this
    grind
  · have : (A * B + G * G) * (G * x + B * y - r2) = 0 := by
      have : (A * B + G * G) * (G * x + B * y - r2)
          = G * ((A * B + G * G) * x) + B * ((A * B + G * G) * y) - (A * B + G * G) * r2 := by grind
      rw [this, e1, e2]; grind
    have := eq_zero_of_mul h this
    grind

/-- **Orbits exist.** The step can be solved from every state as soon as `q^2 a < 1` and `q^2 b < 1`, for
nonnegative damping and any gyroscopic and circulatory coupling. -/
theorem step_exists {S : Sys K} {q : K} (hq : 0 < q) (ha : q * q * S.a < 1) (hb : q * q * S.b < 1)
    (hd : 0 ≤ S.d) (he : 0 ≤ S.e) (z : Z4 K) : ∃ w, Step S q z w := by
  have pd := mul_nonneg (Std.le_of_lt hq) hd
  have pe := mul_nonneg (Std.le_of_lt hq) he
  have hD : 0 < (1 - q * q * S.a + q * S.d) * (1 - q * q * S.b + q * S.e)
      + (q * S.g - q * q * S.n) * (q * S.g - q * q * S.n) := by
    have := mul_pos (show 0 < 1 - q * q * S.a + q * S.d by grind) (show 0 < 1 - q * q * S.b + q * S.e by grind)
    have := sq_nonneg (q * S.g - q * q * S.n)
    grind
  obtain ⟨mu, mv, k1, k2⟩ := cramer (z.u + q * (S.a * z.x) - q * (S.n * z.y))
    (z.v + q * (S.b * z.y) + q * (S.n * z.x)) hD
  refine ⟨_, ⟨z.x + q * mu, z.y + q * mv, mu, mv⟩, ?_, rfl⟩
  refine Z4.ext ?_ ?_ ?_ ?_
  all_goals simp only [Z4.along, Sys.flow]
  all_goals grind

theorem orbit_exists {S : Sys K} {q : K} (hq : 0 < q) (ha : q * q * S.a < 1) (hb : q * q * S.b < 1)
    (hd : 0 ≤ S.d) (he : 0 ≤ S.e) (z0 : Z4 K) : ∃ z, z 0 = z0 ∧ Orbit S q z := by
  have h := fun z => step_exists hq ha hb hd he z
  let f := fun z => Classical.choose (h z)
  let z : Nat → Z4 K := fun n => Nat.rec z0 (fun _ y => f y) n
  exact ⟨z, rfl, fun n => Classical.choose_spec (h (z n))⟩
end TwoDof
end FloquetEscape
