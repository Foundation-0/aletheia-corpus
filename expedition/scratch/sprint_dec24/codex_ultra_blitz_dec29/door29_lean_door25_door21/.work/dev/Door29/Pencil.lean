import Door29.Rank

/-!
# The compact pencil argument

A pencil is taken over a real field R, then evaluated over a field K
that supplies an isotropic direction. The hypotheses on these fields
are stated explicitly in `Extension`. The two slice identities are
uniform for the two tensors, with c = 0 for compact octonions and
c = 1 for the imaginary cross product.
-/

namespace Door25.Pencil
open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (neg_zero neg_neg sub_eq_zero_iff add_neg_cancel)

variable {K R : Type} [Field K] [Field R] {n m r k : Nat}

abbrev V (K : Type) (n : Nat) := Fin n → K
abbrev Slice (K : Type) (n : Nat) := V K n → Mat K n n

def norm (x : V K n) : K := fsum (fun i => x i * x i)

def gram (c : K) (x : V K n) : Mat K n n :=
  fun i j => norm x * ident i j - c * x i * x j

def Laws (T : Slice K n) (c : K) : Prop :=
  ∀ x, mm (transpose (T x)) (T x) = gram c x ∧ mm (T x) (transpose (T x)) = gram c x

def Trivial (x : V K n) : Prop := ∀ i, x i = 0

/-- On a nonisotropic slice, every kernel vector lies on the input line. -/
theorem kernel_line {S : Mat K n n} {c : K} {x y : V K n}
    (h : mm (transpose S) S = gram c x) (hx : norm x ≠ 0)
    (hy : Trivial (mv S y)) : ∃ a, ∀ i, y i = a * x i := by
  let b := fsum (fun j => x j * y j)
  refine ⟨(norm x)⁻¹ * (c * b), fun i => ?_⟩
  have he : mv (gram c x) y i = 0 := by
    rw [← h, mv_mm, funext hy, mv_zero]
  have t : norm x * y i - c * x i * b = 0 := by
    simp only [mv, gram, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
      fsum_add, fsum_neg, fsum_mul_left, fsum_ident] at he
    simpa only [sub_eq_add_neg, mul_assoc] using he
  calc
    y i = (norm x)⁻¹ * (norm x * y i) := by rw [← mul_assoc, inv_mul_cancel hx, one_mul]
    _ = _ := by
      rw [sub_eq_zero_iff.mp t]
      simp only [mul_assoc, mul_left_comm, mul_comm]

theorem common_kernel {S T : Mat K n n} {c : K} {x y v : V K n}
    (hs : mm (transpose S) S = gram c x) (ht : mm (transpose T) T = gram c y)
    (hx : norm x ≠ 0) (hy : norm y ≠ 0) {p : Fin n} (hp : x p ≠ 0) (hp' : y p = 0)
    (hsv : Trivial (mv S v)) (htv : Trivial (mv T v)) : Trivial v := by
  obtain ⟨a, ha⟩ := kernel_line hs hx hsv
  obtain ⟨b, hb⟩ := kernel_line ht hy htv
  have h : a * x p = 0 := by rw [← ha, hb, hp', mul_zero]
  intro i
  rw [ha, (of_mul_eq_zero h).resolve_right hp, zero_mul]

/-- At an isotropic input SᵀS factors through one dimension. A rank
factorization of S and Sylvester give 2 rank(S) ≤ n + 1. -/
theorem isotropic_rank {S : Mat K n n} {c : K} {x : V K n}
    (hs : mm (transpose S) S = gram c x) (hz : norm x = 0) :
    ∃ (d : Nat) (X : Mat K n d) (Y : Mat K d n), S = mm X Y ∧ d + d ≤ n + 1 := by
  obtain ⟨d, X, Y, C, he, hi, hC⟩ := rank_factorization S
  obtain ⟨L, hL⟩ := hi.left_inverse
  have hR : mm (transpose X) (transpose L) = ident := by
    rw [← transpose_mm, hL, transpose_ident]
  let P : Mat K n 1 := fun i _ => -(c * x i)
  let Q : Mat K 1 n := fun _ j => x j
  have hg : gram c x = mm P Q := by
    funext i j
    simp only [gram, hz, zero_mul, sub_eq_add_neg, zero_add, mm, fsum, P, Q,
      neg_mul, add_zero]
  have hX : mm S C = X := by rw [he, mm_assoc, hC, mm_ident]
  have t : mm (transpose X) X = mm (mm (transpose C) P) (mm Q C) := by
    rw [← hX, transpose_mm, mm_assoc, ← mm_assoc (transpose S), hs, hg]
    simp only [mm_assoc]
  exact ⟨d, X, Y, he, sylvester hR hi t⟩

def scaled (U : Mat K n m) (s : V K m) : Mat K n m := fun i j => U i j * s j

theorem lift_null {U : Mat K n m} {a b : V K m} {v : V K n}
    (h : ∀ i, a i = 0 → b i = 0) (hv : Trivial (mv (transpose (scaled U a)) v)) :
    Trivial (mv (transpose (scaled U b)) v) := by
  have eq (s : V K m) (i : Fin m) :
      mv (transpose (scaled U s)) v i = s i * mv (transpose U) v i := by
    simp only [mv, transpose, scaled, mul_assoc, mul_left_comm _ (s i), fsum_mul_left]
  intro i
  have t := hv i
  rw [eq] at t ⊢
  rcases of_mul_eq_zero t with hz | hz
  · rw [h i hz, zero_mul]
  · rw [hz, mul_zero]

theorem pencil_budget {T : Slice K n} {c : K} (ht : Laws T c)
    {x y z : V K n} (hx : norm x ≠ 0) (hy : norm y ≠ 0) (hz : norm z = 0)
    {p : Fin n} (hp : x p ≠ 0) (hp' : y p = 0)
    {U : Mat K n m} {W : Mat K m n} {a b d : V K m}
    (h : ∀ i, d i = 0 → a i = 0 ∧ b i = 0)
    (e : T x = mm (scaled U a) W) (f : T y = mm (scaled U b) W)
    (g : T z = mm (scaled U d) W) : 3 * n ≤ 2 * m + 1 := by
  have hW : Independent W := by
    intro v hv
    apply common_kernel (ht x).1 (ht y).1 hx hy hp hp'
    · rw [e, mv_mm, funext hv, mv_zero]; exact fun _ => rfl
    · rw [f, mv_mm, funext hv, mv_zero]; exact fun _ => rfl
  have hU : Independent (transpose (scaled U d)) := by
    intro v hv
    apply common_kernel (S := transpose (T x)) (T := transpose (T y)) (ht x).2 (ht y).2 hx hy hp hp'
    · have ha := lift_null (U := U) (a := d) (b := a) (v := v) (fun i h0 => (h i h0).1) hv
      rw [e, transpose_mm, mv_mm, funext ha, mv_zero]; exact fun _ => rfl
    · have hb := lift_null (U := U) (a := d) (b := b) (v := v) (fun i h0 => (h i h0).2) hv
      rw [f, transpose_mm, mv_mm, funext hb, mv_zero]; exact fun _ => rfl
  obtain ⟨C, hC⟩ := transpose_right_inverse hU
  obtain ⟨u, X, Y, eq, rank⟩ := isotropic_rank (ht z).1 hz
  have := sylvester hC hW (g.symm.trans eq)
  omega

/-- Interface for the two base fields. The last condition asks only for roots
of the quadratics ∑(Xᵢ + tYᵢ)² with nonzero leading coefficient. -/
structure Extension (R K : Type) [Field R] [Field K] (n : Nat) where
  cast : R → K
  zero : cast 0 = 0
  faithful : ∀ a, cast a = 0 → a = 0
  add : ∀ a b, cast (a + b) = cast a + cast b
  mul : ∀ a b, cast (a * b) = cast a * cast b
  positive : ∀ x : V R n, norm (fun i => cast (x i)) = 0 → Trivial x
  roots : ∀ x y : V K n, norm y ≠ 0 → ∃ t : K, norm (fun i => x i + t * y i) = 0

def liftV (E : Extension R K n) (x : V R m) : V K m := fun i => E.cast (x i)

def liftM (E : Extension R K n) (A : Mat R m n) : Mat K m n := fun i => liftV E (A i)

theorem lift_sum (E : Extension R K n) (x : V R m) :
    E.cast (fsum x) = fsum (liftV E x) := by
  induction m with
  | zero => exact E.zero
  | succ m ih =>
    rw [fsum, E.add, ih]
    rfl

theorem lift_mv (E : Extension R K n) (A : Mat R m n) (x : V R n) :
    mv (liftM E A) (liftV E x) = liftV E (mv A x) := by
  funext i
  simp only [mv, liftM, liftV, lift_sum]
  apply congrArg fsum
  funext j
  exact (E.mul _ _).symm

/-- A nonzero null vector of fewer than n equations. -/
theorem kernel_vector (A : Mat R k n) (hk : k < n) :
    ∃ x : V R n, Trivial (mv A x) ∧ ∃ p, x p ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hi : Independent A := by
    intro x hx p
    exact Classical.byContradiction (fun hp => h ⟨x, hx, p, hp⟩)
  exact Nat.not_le_of_lt hk (independent_le hi)

/-- Intersect the kernel with one additional coordinate hyperplane to get
a second vector that is visibly independent over every extension. -/
theorem kernel_plane (A : Mat R k n) (hk : k+2 ≤ n) :
    ∃ (x y : V R n) (p q : Fin n), Trivial (mv A x) ∧ Trivial (mv A y) ∧
      x p ≠ 0 ∧ y p = 0 ∧ y q ≠ 0 := by
  obtain ⟨x, hx, p, hp⟩ := kernel_vector A (by omega)
  let B : Mat R (k+1) n := Fin.cases (motive := fun _ => V R n) (ident p) A
  obtain ⟨y, hy, q, hq⟩ := kernel_vector B (by omega)
  refine ⟨x, y, p, q, hx, ?_, hp, ?_, hq⟩
  · intro i
    have e := hy i.succ
    simpa only [mv, B, Fin.cases_succ] using e
  · have e := hy 0
    simpa only [mv, B, Fin.cases_zero, fsum_ident] using e

/-- No nonzero real two-coordinate form can vanish at the isotropic
parameter. Multiply by its second coefficient and use anisotropy. -/
theorem survives (E : Extension R K n) {x y : V R n} {t : K} {p : Fin n}
    (hp : x p ≠ 0) (hy : y p = 0)
    (hz : norm (fun i => E.cast (x i) + t * E.cast (y i)) = 0)
    {a b : R} (h : E.cast a + t * E.cast b = 0) : E.cast a = 0 ∧ E.cast b = 0 := by
  have ha : -(E.cast a) = t * E.cast b := by
    rw [← AddCommGroup.add_right_inj (E.cast a), add_neg_cancel, h]
  have em (a b : R) : E.cast (a - b) = E.cast a - E.cast b := by
    symm
    rw [AddCommGroup.sub_eq_iff, ← E.add, AddCommGroup.sub_add_cancel]
  let w : V R n := fun j => b * x j - a * y j
  have he (i : Fin n) :
      E.cast (w i) = E.cast b * (E.cast (x i) + t * E.cast (y i)) := by
    unfold w
    rw [em, E.mul, E.mul, sub_eq_add_neg, ← neg_mul, ha, left_distrib]
    rw [mul_assoc, mul_left_comm t]
  have h0 : norm (liftV E w) = 0 := by
    have eq (a b : K) : a * b * (a * b) = (a * a) * (b * b) := by
      simp only [mul_assoc, mul_left_comm]
    simp only [norm, liftV, he, eq, fsum_mul_left]
    exact (congrArg (fun v => E.cast b * E.cast b * v) hz).trans (mul_zero _)
  have hw := E.positive w h0 p
  change b * x p - a * y p = 0 at hw
  rw [sub_eq_zero_iff, hy, mul_zero] at hw
  have hb := (of_mul_eq_zero hw).resolve_right hp
  rw [hb, E.zero, mul_zero, add_zero] at h
  exact ⟨h, hb ▸ E.zero⟩

def RealAlgorithm (E : Extension R K n) (T : Slice K n)
    (A : Mat R r n) (U : Mat K n r) (W : Mat K r n) : Prop :=
  ∀ x, T x = mm (scaled U (mv (liftM E A) x)) W

theorem kill_first {U : Mat K n (k+m)} {W : Mat K (k+m) n} {s : V K (k+m)}
    (h : ∀ i : Fin k, s (i.castAdd m) = 0) :
    mm (scaled U s) W =
      mm (scaled (fun i j => U i (j.natAdd k)) (fun j : Fin m => s (j.natAdd k)))
        (fun j => W (j.natAdd k)) := by
  funext i j
  unfold mm
  rw [fsum_split]
  simp only [scaled, h, mul_zero, zero_mul, fsum_zero, zero_add]

theorem reduced_budget (E : Extension R K n) {T : Slice K n} {c : K} (ht : Laws T c)
    {A : Mat R (k+m) n} {U : Mat K n (k+m)} {W : Mat K (k+m) n}
    (ha : RealAlgorithm E T A U W) (hk : k+2 ≤ n) : 3 * n ≤ 2 * m + 1 := by
  let B : Mat R k n := fun i => A (i.castAdd m)
  obtain ⟨x, y, p, q, hx, hy, hp, hp', hq⟩ := kernel_plane B hk
  let X := liftV E x
  let Y := liftV E y
  have hX : norm X ≠ 0 := fun h => hp (E.positive x h p)
  have hY : norm Y ≠ 0 := fun h => hq (E.positive y h q)
  obtain ⟨t, hZ⟩ := E.roots X Y hY
  let Z := fun i => X i + t * Y i
  let s := fun v => mv (liftM E A) v
  have sx (i : Fin (k+m)) : s X i = E.cast (mv A x i) := congrFun (lift_mv E A x) i
  have sy (i : Fin (k+m)) : s Y i = E.cast (mv A y i) := congrFun (lift_mv E A y) i
  have sz (i : Fin (k+m)) : s Z i = s X i + t * s Y i := by
    unfold s Z
    rw [mv_add, mv_scale]
  have ax (i : Fin k) : s X (i.castAdd m) = 0 := by
    rw [sx, show mv A x (i.castAdd m) = 0 from hx i, E.zero]
  have ay (i : Fin k) : s Y (i.castAdd m) = 0 := by
    rw [sy, show mv A y (i.castAdd m) = 0 from hy i, E.zero]
  have az (i : Fin k) : s Z (i.castAdd m) = 0 := by rw [sz, ax, ay, mul_zero, add_zero]
  have live (i : Fin m) : s Z (i.natAdd k) = 0 →
      s X (i.natAdd k) = 0 ∧ s Y (i.natAdd k) = 0 := by
    rw [sz, sx, sy]
    exact survives E hp hp' hZ
  have hpx : X p ≠ 0 := fun h => hp (E.faithful _ h)
  have hpy : Y p = 0 := by simp only [Y, liftV, hp', E.zero]
  exact pencil_budget ht hX hY hZ hpx hpy live
    ((ha X).trans (kill_first ax)) ((ha Y).trans (kill_first ay)) ((ha Z).trans (kill_first az))

theorem lower (E : Extension R K n) {T : Slice K n} {c : K} (ht : Laws T c)
    {A : Mat R r n} {U : Mat K n r} {W : Mat K r n}
    (ha : RealAlgorithm E T A U W) (hn : 2 ≤ n) : 5 * n ≤ 2 * r + 5 := by
  generalize h : min r (n-2) = k
  have hk : k + 2 ≤ n := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k ≤ r by omega)
  subst r
  have := reduced_budget E ht ha hk
  omega

theorem compact_lower (E : Extension R K 8) {T : Slice K 8} (ht : Laws T 0)
    {A : Mat R r 8} {U : Mat K 8 r} {W : Mat K r 8}
    (ha : RealAlgorithm E T A U W) : 18 ≤ r := by
  have := lower E ht ha (by decide)
  omega

theorem fano_lower (E : Extension R K 7) {T : Slice K 7} (ht : Laws T 1)
    {A : Mat R r 7} {U : Mat K 7 r} {W : Mat K r 7}
    (ha : RealAlgorithm E T A U W) : 15 ≤ r := by
  have := lower E ht ha (by decide)
  omega

end Door25.Pencil
