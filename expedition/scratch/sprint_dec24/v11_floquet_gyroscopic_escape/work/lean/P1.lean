import P0
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 1. Planar maps: the trace-determinant test, quadratic certificates and orbits agree -/

/-- A vector of the plane. -/
@[ext] structure V2 (K : Type) where
  x : K
  y : K

/-- A 2 by 2 matrix, rows `(a, b)` and `(c, d)`. -/
@[ext] structure M2 (K : Type) where
  a : K
  b : K
  c : K
  d : K
deriving DecidableEq

/-- The quadratic form `p x^2 + 2 r x y + s y^2`. -/
@[ext] structure Q2 (K : Type) where
  p : K
  r : K
  s : K

section Planar
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace M2
def one : M2 K := ⟨1, 0, 0, 1⟩
def mul (A B : M2 K) : M2 K :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def tr (A : M2 K) : K := A.a + A.d
def det (A : M2 K) : K := A.a * A.d - A.b * A.c
/-- Discriminant of the characteristic polynomial: negative means a rotation-type map. -/
def disc (A : M2 K) : K := A.tr * A.tr - 4 * A.det
def app (A : M2 K) (v : V2 K) : V2 K := ⟨A.a * v.x + A.b * v.y, A.c * v.x + A.d * v.y⟩
/-- `A B - B A`. -/
def comm (A B : M2 K) : M2 K :=
  ⟨(mul A B).a - (mul B A).a, (mul A B).b - (mul B A).b, (mul A B).c - (mul B A).c, (mul A B).d - (mul B A).d⟩
/-- `(1 - t) A + t B`. -/
def blend (t : K) (A B : M2 K) : M2 K :=
  ⟨(1 - t) * A.a + t * B.a, (1 - t) * A.b + t * B.b, (1 - t) * A.c + t * B.c, (1 - t) * A.d + t * B.d⟩
def pow (A : M2 K) : Nat → M2 K
  | 0 => one
  | n + 1 => mul A (pow A n)
/-- The strict trace-determinant (Jury) test. -/
def Jury (A : M2 K) : Prop := A.det < 1 ∧ 0 < 1 + A.tr + A.det ∧ 0 < 1 - A.tr + A.det
end M2

namespace V2
def nsq (v : V2 K) : K := v.x * v.x + v.y * v.y
theorem nsq_nonneg (v : V2 K) : 0 ≤ v.nsq := by
  have := sq_nonneg v.x; have := sq_nonneg v.y; unfold nsq; grind
theorem nsq_pos {v : V2 K} (h : v ≠ ⟨0, 0⟩) : 0 < v.nsq := by
  have a := sq_nonneg v.x; have b := sq_nonneg v.y
  unfold nsq
  by_cases hx : v.x = 0
  · by_cases hy : v.y = 0
    · exact absurd (V2.ext hx hy) h
    · have := sq_pos hy; grind
  · have := sq_pos hx; grind
end V2

namespace Q2
def val (P : Q2 K) (v : V2 K) : K := P.p * (v.x * v.x) + 2 * (P.r * (v.x * v.y)) + P.s * (v.y * v.y)
/-- Positive leading minors. -/
def PD (P : Q2 K) : Prop := 0 < P.p ∧ 0 < P.p * P.s - P.r * P.r
/-- `Aᵀ P A`. -/
def pull (A : M2 K) (P : Q2 K) : Q2 K :=
  ⟨P.p * (A.a * A.a) + 2 * (P.r * (A.a * A.c)) + P.s * (A.c * A.c),
   P.p * (A.a * A.b) + P.r * (A.a * A.d + A.b * A.c) + P.s * (A.c * A.d),
   P.p * (A.b * A.b) + 2 * (P.r * (A.b * A.d)) + P.s * (A.d * A.d)⟩
def sub (P Q : Q2 K) : Q2 K := ⟨P.p - Q.p, P.r - Q.r, P.s - Q.s⟩
def add (P Q : Q2 K) : Q2 K := ⟨P.p + Q.p, P.r + Q.r, P.s + Q.s⟩

theorem val_pull (A : M2 K) (P : Q2 K) (v : V2 K) : (P.pull A).val v = P.val (A.app v) := by
  simp only [val, pull, M2.app]; grind
theorem val_sub (P Q : Q2 K) (v : V2 K) : (P.sub Q).val v = P.val v - Q.val v := by
  simp only [val, sub]; grind

theorem PD.s_pos {P : Q2 K} (h : P.PD) : 0 < P.s := by
  have := sq_nonneg P.r
  exact pos_of_mul_pos h.1 (by have := h.2; grind)

/-- Lower and upper bounds of a positive form by the squared length. -/
theorem lower (P : Q2 K) (v : V2 K) :
    (P.p * P.s - P.r * P.r) * v.nsq ≤ (P.p + P.s) * P.val v := by
  have a := sq_nonneg (P.p * v.x + P.r * v.y)
  have b := sq_nonneg (P.r * v.x + P.s * v.y)
  simp only [val, V2.nsq]; grind

theorem PD.upper {P : Q2 K} (h : P.PD) (v : V2 K) : P.val v ≤ (P.p + P.s) * v.nsq := by
  have s := h.s_pos
  have a := sq_nonneg (P.p * v.x + P.r * v.y)
  have b := sq_nonneg (P.p * v.y - P.r * v.x)
  have c := mul_nonneg (show 0 ≤ P.p * P.s - P.r * P.r by have := h.2; grind) (sq_nonneg v.x)
  have d := mul_nonneg (show 0 ≤ P.p * P.s - P.r * P.r by have := h.2; grind) (sq_nonneg v.y)
  have k : 0 ≤ P.p * ((P.p + P.s) * v.nsq - P.val v) := by simp only [val, V2.nsq]; grind
  have := nonneg_of_mul_nonneg h.1 k
  grind

theorem PD.pos {P : Q2 K} (h : P.PD) {v : V2 K} (hv : v ≠ ⟨0, 0⟩) : 0 < P.val v := by
  have a := lower P v
  have b := mul_pos h.2 (V2.nsq_pos hv)
  exact pos_of_mul_pos (show 0 < P.p + P.s by have := h.1; have := h.s_pos; grind) (by grind)

theorem PD.nonneg {P : Q2 K} (h : P.PD) (v : V2 K) : 0 ≤ P.val v := by
  have a := lower P v
  have b := mul_nonneg (show 0 ≤ P.p * P.s - P.r * P.r by have := h.2; grind) v.nsq_nonneg
  exact nonneg_of_mul_nonneg (show 0 < P.p + P.s by have := h.1; have := h.s_pos; grind) (by grind)

theorem PD.of_pos {P : Q2 K} (h : ∀ v : V2 K, v ≠ ⟨0, 0⟩ → 0 < P.val v) : P.PD := by
  have a := h ⟨1, 0⟩ (by intro e; have := congrArg V2.x e; simp only at this; grind)
  have hp : 0 < P.p := by simp only [val] at a; grind
  refine ⟨hp, ?_⟩
  have b := h ⟨-P.r, P.p⟩ (by intro e; have := congrArg V2.y e; simp only at this; grind)
  exact pos_of_mul_pos hp (by simp only [val] at b; grind)

theorem PD.add {P Q : Q2 K} (h : P.PD) (k : Q.PD) : (P.add Q).PD := .of_pos fun v hv => by
  have a := h.pos hv; have b := k.pos hv
  have e : (P.add Q).val v = P.val v + Q.val v := by simp only [val, Q2.add]; grind
  rw [e]; grind
end Q2

/-- `P` is a strict quadratic certificate for `A`: both `P` and `P - Aᵀ P A` are positive definite. -/
def Lyap (A : M2 K) (P : Q2 K) : Prop := P.PD ∧ (P.sub (P.pull A)).PD

namespace M2
theorem det_mul (A B : M2 K) : (mul A B).det = A.det * B.det := by simp only [det, mul]; grind
theorem tr_mul_comm (A B : M2 K) : (mul A B).tr = (mul B A).tr := by simp only [tr, mul]; grind
theorem mul_assoc (A B C : M2 K) : mul (mul A B) C = mul A (mul B C) := by
  simp only [mul, M2.mk.injEq]; grind
theorem one_mul (A : M2 K) : mul one A = A := by cases A; simp only [mul, one, M2.mk.injEq]; grind
theorem mul_one (A : M2 K) : mul A one = A := by cases A; simp only [mul, one, M2.mk.injEq]; grind
theorem app_mul (A B : M2 K) (v : V2 K) : (mul A B).app v = A.app (B.app v) := by
  simp only [app, mul, V2.mk.injEq]; grind
theorem app_one (v : V2 K) : (one : M2 K).app v = v := by cases v; simp only [app, one, V2.mk.injEq]; grind

/-- An explicit certificate built from trace and determinant alone. -/
def lyapOf (A : M2 K) : Q2 K :=
  let u := (1 + A.det) - A.tr * A.tr * (1 - A.det)
  let v := A.tr * A.det
  let w := 1 + A.det
  ⟨u - 2 * v * A.a + w * (A.a * A.a + A.c * A.c),
   w * (A.a * A.b + A.c * A.d) - v * (A.b + A.c),
   u - 2 * v * A.d + w * (A.b * A.b + A.d * A.d)⟩

/-- It decreases by exactly `(1 - det)((1 + det)^2 - tr^2)` times the squared length. -/
theorem lyapOf_drop (A : M2 K) (v : V2 K) :
    ((lyapOf A).sub ((lyapOf A).pull A)).val v
      = ((1 - A.det) * ((1 + A.tr + A.det) * (1 - A.tr + A.det))) * v.nsq := by
  simp only [Q2.val, Q2.sub, Q2.pull, lyapOf, tr, det, V2.nsq]; grind

theorem lyapOf_sos (A : M2 K) (v : V2 K) :
    (1 + A.det) * (lyapOf A).val v
      = (((1 + A.det) * (A.app v).x - A.tr * A.det * v.x) * ((1 + A.det) * (A.app v).x - A.tr * A.det * v.x)
        + ((1 + A.det) * (A.app v).y - A.tr * A.det * v.y) * ((1 + A.det) * (A.app v).y - A.tr * A.det * v.y))
        + ((1 + A.tr + A.det) * (1 - A.tr + A.det)) * v.nsq := by
  simp only [Q2.val, lyapOf, app, V2.nsq]; grind

theorem Jury.lyap {A : M2 K} (h : A.Jury) : Lyap A (lyapOf A) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := mul_pos h2 h3
  constructor
  · refine .of_pos fun v hv => ?_
    refine pos_of_mul_pos (a := 1 + A.det) (by grind) ?_
    rw [lyapOf_sos]
    have a := mul_pos e (V2.nsq_pos hv)
    have b := sq_nonneg ((1 + A.det) * (A.app v).x - A.tr * A.det * v.x)
    have c := sq_nonneg ((1 + A.det) * (A.app v).y - A.tr * A.det * v.y)
    grind
  · refine .of_pos fun v hv => ?_
    rw [lyapOf_drop]
    exact mul_pos (mul_pos (by grind) e) (V2.nsq_pos hv)

/-- The converse: a strict quadratic certificate forces the trace-determinant test. -/
theorem jury_of_lyap {A : M2 K} {P : Q2 K} (h : Lyap A P) : A.Jury := by
  obtain ⟨hp, hs⟩ := h
  have s0 := hs.s_pos
  obtain ⟨s1, s2⟩ := hs
  have p2 := hp.2
  -- determinant of the certificate drops
  -- the determinant of the form drops, so `det A ^ 2 < 1`
  have rn : ∀ v, 0 ≤ (P.pull A).val v := fun v => by rw [Q2.val_pull]; exact hp.nonneg _
  have m1 := rn ⟨-(P.sub (P.pull A)).r, (P.sub (P.pull A)).p⟩
  have m2 := rn ⟨1, 0⟩
  have m3 := mul_nonneg (Std.le_of_lt s2) (show 0 ≤ (P.pull A).p by simp only [Q2.val] at m2; grind)
  have m4 : 0 ≤ (P.sub (P.pull A)).p * ((P.sub (P.pull A)).p * (P.pull A).s
      + (P.sub (P.pull A)).s * (P.pull A).p - 2 * ((P.sub (P.pull A)).r * (P.pull A).r)) := by
    simp only [Q2.val] at m1; grind
  have m5 := nonneg_of_mul_nonneg s1 m4
  have m6 : (P.pull A).p * (P.pull A).s - (P.pull A).r * (P.pull A).r
      = (A.det * A.det) * (P.p * P.s - P.r * P.r) := by simp only [Q2.pull, det]; grind
  have m7 : 0 < (P.p * P.s - P.r * P.r) * (1 - A.det * A.det) := by
    simp only [Q2.sub] at m5 s2; grind
  have m8 := pos_of_mul_pos p2 m7
  obtain ⟨d1, d2⟩ := abs_lt_of_sq_lt (x := A.det) (c := 1) (by grind) (by grind)
  -- `(1 - A)ᵀ P (1 + A)` has positive definite symmetric part, so its determinant is positive
  have w : (P.p * P.s - P.r * P.r) * ((1 + A.tr + A.det) * (1 - A.tr + A.det))
      = ((P.sub (P.pull A)).p * (P.sub (P.pull A)).s - (P.sub (P.pull A)).r * (P.sub (P.pull A)).r)
        + (P.p * A.b + P.r * A.d - P.r * A.a - P.s * A.c) * (P.p * A.b + P.r * A.d - P.r * A.a - P.s * A.c) := by
    simp only [Q2.sub, Q2.pull, tr, det]; grind
  have k := sq_nonneg (P.p * A.b + P.r * A.d - P.r * A.a - P.s * A.c)
  have q := pos_of_mul_pos p2 (show 0 < (P.p * P.s - P.r * P.r) * ((1 + A.tr + A.det) * (1 - A.tr + A.det)) by
    rw [w]; grind)
  refine ⟨d2, ?_⟩
  rcases lt_or_le 0 (1 + A.tr + A.det) with h1 | h1
  · exact ⟨h1, pos_of_mul_pos h1 q⟩
  · have := mul_nonneg (a := -(1 + A.tr + A.det)) (b := 1 - A.tr + A.det) (by grind) (by grind)
    grind

/-- Exact duality in the plane, over every ordered field: the scalar test holds iff a strict
quadratic certificate exists. -/
theorem jury_iff_lyap (A : M2 K) : A.Jury ↔ ∃ P, Lyap A P :=
  ⟨fun h => ⟨_, h.lyap⟩, fun ⟨_, h⟩ => jury_of_lyap h⟩

theorem pow_app_succ (A : M2 K) (n : Nat) (v : V2 K) : (pow A (n + 1)).app v = A.app ((pow A n).app v) :=
  app_mul _ _ _

/-- A strict certificate gives one contraction factor for every vector. -/
theorem _root_.FloquetEscape.Lyap.rate {A : M2 K} {P : Q2 K} (h : Lyap A P) :
    ∃ r : K, 0 ≤ r ∧ r < 1 ∧ ∀ v, P.val (A.app v) ≤ r * P.val v := by
  obtain ⟨hp, hs⟩ := h
  have hz : ∀ v, (P.sub (P.pull A)).val v = P.val v - P.val (A.app v) := fun v => by
    rw [Q2.val_sub, Q2.val_pull]
  generalize P.sub (P.pull A) = S at hs hz
  have a : 0 < (S.p + S.s) * (P.p + P.s) := mul_pos
    (by have := hs.1; have := hs.s_pos; grind) (by have := hp.1; have := hp.s_pos; grind)
  have he := div_pos hs.2 a
  have hm := mul_div_self (b := S.p * S.s - S.r * S.r) a
  generalize (S.p * S.s - S.r * S.r) / ((S.p + S.s) * (P.p + P.s)) = e at he hm
  have key : ∀ v, P.val (A.app v) ≤ (1 - e) * P.val v := fun v => by
    have l := Q2.lower S v
    have u := mul_le_mul_left (Std.le_of_lt hs.2) (hp.upper v)
    have z := hz v
    have : 0 ≤ ((S.p + S.s) * (P.p + P.s)) * (S.val v - e * P.val v) := by
      have l' := mul_le_mul_left (c := P.p + P.s) (by have := hp.1; have := hp.s_pos; grind) l
      have m : (S.p + S.s) * (P.p + P.s) * (S.val v - e * P.val v)
          = (P.p + P.s) * ((S.p + S.s) * S.val v) - (S.p * S.s - S.r * S.r) * P.val v := by
        rw [← hm]; grind
      rw [m]; grind
    have := nonneg_of_mul_nonneg a this
    grind
  refine ⟨1 - e, ?_, by grind, key⟩
  have b := key ⟨1, 0⟩
  have c := hp.nonneg (A.app ⟨1, 0⟩)
  have d := hp.pos (v := ⟨1, 0⟩) (by intro h; have := congrArg V2.x h; simp only at this; grind)
  exact nonneg_of_mul_nonneg d (by grind)

theorem _root_.FloquetEscape.Lyap.pow_le {A : M2 K} {P : Q2 K} {r : K} (h0 : 0 ≤ r)
    (h : ∀ v, P.val (A.app v) ≤ r * P.val v) (v : V2 K) : ∀ n, P.val ((pow A n).app v) ≤ pw r n * P.val v
  | 0 => by show P.val (one.app v) ≤ 1 * P.val v; rw [app_one]; grind
  | n + 1 => by
    have i := mul_le_mul_left h0 (Lyap.pow_le h0 h v n)
    have j := h ((pow A n).app v)
    rw [pow_app_succ]
    show _ ≤ (r * pw r n) * _
    grind

/-- Summing a certificate of `A ^ (n+1)` along the orbit gives a certificate of `A`. -/
def orbitSum (A : M2 K) (P : Q2 K) : Nat → Q2 K
  | 0 => P
  | n + 1 => P.add ((orbitSum A P n).pull A)

theorem orbitSum_val (A : M2 K) (P : Q2 K) (v : V2 K) :
    ∀ n, (orbitSum A P n).val v = sum (n + 1) fun k => P.val ((pow A k).app v)
  | 0 => by show P.val v = 0 + P.val (one.app v); rw [app_one]; grind
  | n + 1 => by
    have e : ∀ m (f : Nat → K), sum (m + 1) f = f 0 + sum m (fun k => f (k + 1)) := by
      intro m f
      induction m with
      | zero => show 0 + f 0 = f 0 + 0; grind
      | succ m ih => show sum (m + 1) f + f (m + 1) = f 0 + (sum m _ + f (m + 1)); rw [ih]; grind
    have c : ∀ k, (pow A k).app (A.app v) = (pow A (k + 1)).app v := by
      intro k
      induction k with
      | zero => show one.app (A.app v) = (mul A one).app v; rw [app_one, mul_one]
      | succ k ih => rw [pow_app_succ, ih, ← pow_app_succ]
    have i := orbitSum_val A P (A.app v) n
    have a : (orbitSum A P (n + 1)).val v = P.val v + ((orbitSum A P n).pull A).val v := by
      simp only [orbitSum, Q2.val, Q2.add]; grind
    rw [a, Q2.val_pull, i, e (n + 1)]
    show _ = P.val (one.app v) + _
    rw [app_one]
    congr 1
    exact sum_congr fun k _ => by rw [c]

/-- If some positive power passes the test, so does the map itself. -/
theorem jury_of_pow {A : M2 K} {n : Nat} (h : (pow A (n + 1)).Jury) : A.Jury := by
  obtain ⟨hp, hs⟩ := h.lyap
  have ge : ∀ v : V2 K, v ≠ ⟨0, 0⟩ → 0 < (orbitSum A (lyapOf (pow A (n + 1))) n).val v := fun v hv => by
    rw [orbitSum_val]
    have a := sum_nonneg (n := n + 1) (f := fun k => (lyapOf (pow A (n + 1))).val ((pow A k).app v))
      fun k _ => hp.nonneg _
    have b := hp.pos hv
    by_cases z : sum (n + 1) (fun k => (lyapOf (pow A (n + 1))).val ((pow A k).app v)) = 0
    · have z0 : (lyapOf (pow A (n + 1))).val (one.app v) = 0 :=
        sum_eq_zero (fun k _ => hp.nonneg _) z 0 (Nat.succ_pos n)
      rw [app_one] at z0
      grind
    · grind
  refine jury_of_lyap (P := orbitSum A (lyapOf (pow A (n + 1))) n) ⟨.of_pos ge, .of_pos fun v hv => ?_⟩
  have d := hs.pos hv
  rw [Q2.val_sub, Q2.val_pull] at d ⊢
  have i := orbitSum_val A (lyapOf (pow A (n + 1))) v n
  have t := telescope (fun k => (lyapOf (pow A (n + 1))).val ((pow A k).app v)) (n + 1)
  have c : ∀ k, (pow A k).app (A.app v) = (pow A (k + 1)).app v := by
    intro k
    induction k with
    | zero => show one.app (A.app v) = (mul A one).app v; rw [app_one, mul_one]
    | succ k ih => rw [pow_app_succ, ih, ← pow_app_succ]
  have j : (orbitSum A (lyapOf (pow A (n + 1))) n).val (A.app v)
      = sum (n + 1) fun k => (lyapOf (pow A (n + 1))).val ((pow A (k + 1)).app v) := by
    rw [orbitSum_val]; exact sum_congr fun k _ => by rw [c]
  have s := sum_add (fun k => (lyapOf (pow A (n + 1))).val ((pow A k).app v)
    - (lyapOf (pow A (n + 1))).val ((pow A (k + 1)).app v))
    (fun k => (lyapOf (pow A (n + 1))).val ((pow A (k + 1)).app v)) (n + 1)
  rw [t] at s
  rw [i, j, ← sum_congr (n := n + 1) (f := fun k => (lyapOf (pow A (n + 1))).val ((pow A k).app v)
    - (lyapOf (pow A (n + 1))).val ((pow A (k + 1)).app v)
    + (lyapOf (pow A (n + 1))).val ((pow A (k + 1)).app v)) (fun k _ => by grind), s]
  simp only [pow, app_one] at d ⊢
  grind

/-- `f n` becomes and stays smaller than every positive number. -/
def _root_.FloquetEscape.Vanishes (f : Nat → K) : Prop := ∀ e, 0 < e → ∃ N, ∀ n, N ≤ n → f n < e

/-- `f n` becomes and stays larger than every bound. -/
def _root_.FloquetEscape.Diverges (f : Nat → K) : Prop := ∀ R, ∃ N, ∀ n, N ≤ n → R < f n

/-- **The test is the dynamics.** Every orbit of `A` tends to zero iff the test holds. -/
theorem jury_iff_vanishes (Ar : Arch K) (A : M2 K) :
    A.Jury ↔ ∀ v, Vanishes fun n => ((pow A n).app v).nsq := by
  constructor
  · intro h v e he
    have L := h.lyap
    obtain ⟨r, r0, r1, hr⟩ := Lyap.rate L
    let P := lyapOf A
    have p2 : 0 < P.p * P.s - P.r * P.r := L.1.2
    have ps : 0 < P.p + P.s := by have := L.1.1; have := L.1.s_pos; grind
    have c := L.1.nonneg v
    have k : 0 < (P.p + P.s) * (P.val v + 1) := mul_pos ps (by grind)
    obtain ⟨N, hN⟩ := pw_vanish Ar r0 r1 (div_pos (mul_pos p2 he) k)
    refine ⟨N, fun n hn => ?_⟩
    have a := (lt_div_iff k).1 (hN n hn)
    have b := mul_le_mul_left (Std.le_of_lt ps) (Lyap.pow_le r0 hr v n)
    have d := Q2.lower P ((pow A n).app v)
    have f := mul_nonneg (Std.le_of_lt ps) (pw_nonneg r0 n)
    have g : 0 < (P.p * P.s - P.r * P.r) * (e - ((pow A n).app v).nsq) := by grind
    have := pos_of_mul_pos p2 g
    show ((pow A n).app v).nsq < e
    grind
  · intro h
    obtain ⟨q, hq⟩ : ∃ q : K, 4 * q = 1 := ⟨4⁻¹, by grind⟩
    have q0 : 0 < q := by grind
    have q1 : 16 * (q * q) = 1 := by grind
    obtain ⟨N1, h1⟩ := h ⟨1, 0⟩ (q * q) (mul_pos q0 q0)
    obtain ⟨N2, h2⟩ := h ⟨0, 1⟩ (q * q) (mul_pos q0 q0)
    have a : ((pow A (N1 + N2 + 1)).app ⟨1, 0⟩).nsq < q * q := h1 _ (by omega)
    have b : ((pow A (N1 + N2 + 1)).app ⟨0, 1⟩).nsq < q * q := h2 _ (by omega)
    refine jury_of_pow (n := N1 + N2) ?_
    generalize pow A (N1 + N2 + 1) = B at a b
    have a' : B.a * B.a + B.c * B.c < q * q := by simp only [V2.nsq, app] at a; grind
    have b' : B.b * B.b + B.d * B.d < q * q := by simp only [V2.nsq, app] at b; grind
    have aa := sq_nonneg B.a; have ab := sq_nonneg B.b; have ac := sq_nonneg B.c; have ad := sq_nonneg B.d
    have ha := abs_lt_of_sq_lt (Std.le_of_lt q0) (x := B.a) (by grind)
    have hd := abs_lt_of_sq_lt (Std.le_of_lt q0) (x := B.d) (by grind)
    have t1 := sq_nonneg (B.a - B.d); have t2 := sq_nonneg (B.a + B.d)
    have t3 := sq_nonneg (B.b - B.c); have t4 := sq_nonneg (B.b + B.c)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [tr, det] <;> grind
/-- A direction stretched by a factor larger than one in size carries a diverging orbit. -/
theorem eigen_diverges (Ar : Arch K) {A : M2 K} {v : V2 K} {l : K} (hv : v ≠ ⟨0, 0⟩)
    (h : A.app v = ⟨l * v.x, l * v.y⟩) (hl : 1 < l * l) : Diverges fun n => ((pow A n).app v).nsq := by
  have e : ∀ n, (pow A n).app v = ⟨pw l n * v.x, pw l n * v.y⟩ := by
    intro n
    induction n with
    | zero => cases v; simp only [pow, app_one, pw, V2.mk.injEq]; grind
    | succ n ih =>
      rw [pow_app_succ, ih]
      simp only [app, V2.mk.injEq, pw] at h ⊢; grind
  have p : ∀ n, pw l n * pw l n = pw (l * l) n := by
    intro n
    induction n with
    | zero => show (1 : K) * 1 = 1; grind
    | succ n ih => show l * pw l n * (l * pw l n) = l * l * pw (l * l) n; rw [← ih]; grind
  intro R
  have k := V2.nsq_pos hv
  obtain ⟨N, hN⟩ := pw_unbounded Ar (show 0 < l * l - 1 by grind) (R / v.nsq)
  have o : 1 + (l * l - 1) = l * l := by grind
  rw [o] at hN
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
  have g := mul_lt_mul_left k (Std.lt_of_lt_of_le hN (pw_grow (Std.le_of_lt hl) N j))
  rw [mul_div_self k, ← p] at g
  show R < ((pow A (N + j)).app v).nsq
  rw [e]; simp only [V2.nsq] at g ⊢; grind
end M2
end Planar
end FloquetEscape
