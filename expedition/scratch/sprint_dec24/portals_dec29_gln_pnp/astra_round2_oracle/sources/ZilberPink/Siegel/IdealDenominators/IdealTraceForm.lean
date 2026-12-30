import ZilberPink.Siegel.IdealDenominators.IntegralEigenvalues

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.IntegralMatrixEigenvalues
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

section ring
variable {R : Type} [CommRing R]

def un (x : n × n → R) : Matrix n n R := Matrix.of fun i j => x (i, j)
def ap (v : Matrix (n × n) (n × n) R) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun Y := un (v *ᵥ fun q => Y q.1 q.2)
  map_add' Y Z := congrArg un (Matrix.mulVec_add v (fun q => Y q.1 q.2) fun q => Z q.1 q.2)
  map_smul' a Y := congrArg un (Matrix.mulVec_smul v a fun q => Y q.1 q.2)

omit [DecidableEq n] in
theorem ap_apply (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) (i j : n) :
    ap v Y i j = ∑ q : n × n, v (i, j) q * Y q.1 q.2 := rfl
omit [DecidableEq n] in
theorem ap_un_eq_un_mulVec (v : Matrix (n × n) (n × n) R) (x : n × n → R) : ap v (un x) = un (v *ᵥ x) := rfl
omit [DecidableEq n] in
theorem ap_mul (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : ap (v * w) Y = ap v (ap w Y) :=
  congrArg un (Matrix.mulVec_mulVec _ v w).symm
theorem ap_one (Y : Matrix n n R) : ap (1 : Matrix (n × n) (n × n) R) Y = Y :=
  congrArg un (Matrix.one_mulVec _)
omit [DecidableEq n] in
theorem ap_sub (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : ap (v - w) Y = ap v Y - ap w Y :=
  congrArg un (Matrix.sub_mulVec v w _)
omit [DecidableEq n] in
theorem ap_smul (a : R) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : ap (a • v) Y = a • ap v Y :=
  congrArg un (Matrix.smul_mulVec a v _)
omit [DecidableEq n] in
theorem ap_zero (Y : Matrix n n R) : ap (0 : Matrix (n × n) (n × n) R) Y = 0 :=
  congrArg un (Matrix.zero_mulVec _)
theorem ap_single (v : Matrix (n × n) (n × n) R) (p q : n × n) :
    ap v (single q.1 q.2 1) p.1 p.2 = v p q := by
  rw [ap_apply, Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [Matrix.single_apply_of_ne, mul_zero]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1.symm h2.symm)
  · simp
theorem ap_ext {v w : Matrix (n × n) (n × n) R} (h : ∀ Y, ap v Y = ap w Y) : v = w := by
  ext p q
  rw [← ap_single v, ← ap_single w, h]
omit [DecidableEq n] in
theorem ap_map {S : Type} [CommRing S] (f : R →+* S) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) :
    (ap v Y).map f = ap (v.map f) (Y.map f) := by
  ext i j
  simp only [Matrix.map_apply, ap_apply, map_sum, map_mul]

def lr (A B : Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun p q => A p.1 q.1 * B q.2 p.2
omit [DecidableEq n] in
theorem ap_lr (A B Y : Matrix n n R) : ap (lr A B) Y = A * Y * B := by
  ext i j
  simp only [ap_apply, lr, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
def ad (A : Matrix n n R) : Matrix (n × n) (n × n) R := lr A 1 - lr 1 A
theorem ap_ad (A Y : Matrix n n R) : ap (ad A) Y = A * Y - Y * A := by
  rw [ad, ap_sub, ap_lr, ap_lr, Matrix.mul_one, Matrix.one_mul]
omit [Fintype n] in
theorem ad_add (A B : Matrix n n R) : ad (A + B) = ad A + ad B := by
  ext p q
  simp only [ad, lr, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  ring
omit [Fintype n] in
theorem ad_smul (a : R) (A : Matrix n n R) : ad (a • A) = a • ad A := by
  ext p q
  simp only [ad, lr, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring
omit [Fintype n] in
theorem ad_map {S : Type} [CommRing S] (f : R →+* S) (A : Matrix n n R) : (ad A).map f = ad (A.map f) := by
  ext p q
  simp only [ad, lr, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, Matrix.one_apply,
    apply_ite f, map_one, map_zero]

theorem eq_sum (x : Matrix n n R) : x = ∑ q : n × n, x q.1 q.2 • single q.1 q.2 (1 : R) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single x

theorem trace_bilin (K : Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R) (T : Matrix (n × n) (n × n) R)
    (hT : ∀ p q, T p q = K (single q.1 q.2 1) (single p.2 p.1 1)) (x y : Matrix n n R) :
    (ap T x * y).trace = K x y := by
  have h1 : ∀ i j, ap T x i j = K x (single j i 1) := by
    intro i j
    conv_rhs => rw [eq_sum x]
    simp only [ap_apply, hT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  conv_rhs => rw [eq_sum y]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h1, map_sum, map_smul, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
theorem trace_commutator_mul₂ (x u z : Matrix n n R) : ((x * u - u * x) * z).trace = (x * (u * z - z * u)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm u (x * z), Matrix.mul_assoc]
end ring

structure Inv (st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (b : n × n → Matrix n n ℝ) : Prop where
  mul : ∀ x y, st (x * y) = st y * st x
  inv : ∀ x, st (st x) = x
  sym : ∀ x y, (x * st y).trace = (y * st x).trace
  nn : ∀ x, 0 ≤ (x * st x).trace
  eq0 : ∀ x, (x * st x).trace = 0 → x = 0
  cs : ∀ x y, (x * st y).trace ^ 2 ≤ (x * st x).trace * (y * st y).trace
  sub : ∀ x y, (x * y * st (x * y)).trace ≤ (x * st x).trace * (y * st y).trace
  one : ∀ p, (b p * st (b p)).trace = 1
  tr : ∀ v : Matrix (n × n) (n × n) ℝ, v.trace = ∑ p, (ap v (b p) * st (b p)).trace
  span : ∀ v : Matrix (n × n) (n × n) ℝ, (∀ p, ap v (b p) = 0) → v = 0

omit [DecidableEq n] in
theorem tr_tt (x y : Matrix n n ℝ) : (x * yᵀ).trace = ∑ p : n × n, x p.1 p.2 * y p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]

theorem tr_single (x : Matrix n n ℝ) (p : n × n) : (x * (single p.1 p.2 (1 : ℝ))ᵀ).trace = x p.1 p.2 := by
  rw [Matrix.transpose_single, Matrix.trace_mul_single]
  simp

theorem exists_inv (P P' : Matrix n n ℝ) (h1 : P * P' = 1) (h2 : P' * P = 1) :
    ∃ st b, Inv st b ∧ ∀ x : Matrix n n ℝ, Pᵀ * P * st x = xᵀ * (Pᵀ * P) := by
  have c1 : ∀ x : Matrix n n ℝ, P * (P' * x) = x := fun x => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have c2 : ∀ x : Matrix n n ℝ, P' * (P * x) = x := fun x => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have c3 : ∀ x : Matrix n n ℝ, Pᵀ * (P'ᵀ * x) = x := fun x => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.one_mul]
  let st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun x => P' * ((P * (x * P'))ᵀ * P)
      map_add' := fun x y => by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply] }
  have hst : ∀ x, st x = P' * ((P * (x * P'))ᵀ * P) := fun _ => rfl
  have ht : ∀ x y, (x * st y).trace = (P * (x * P') * (P * (y * P'))ᵀ).trace := by
    intro x y
    rw [hst, Matrix.mul_assoc P, Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have hb : ∀ x : Matrix n n ℝ, P * (P' * (x * P) * P') = x := fun x => by
    simp only [Matrix.mul_assoc, c1, h1, Matrix.mul_one]
  have hm : ∀ x y : Matrix n n ℝ, P * (x * y * P') = P * (x * P') * (P * (y * P')) := fun x y => by
    simp only [Matrix.mul_assoc, c2]
  refine ⟨st, fun p => P' * (single p.1 p.2 1 * P), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [hst, hst, hst, hm, Matrix.transpose_mul (P * (x * P'))]
    simp only [Matrix.mul_assoc, c1]
  · intro x
    rw [hst, hst x, hb, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
  · intro x y
    rw [ht, ht, tr_tt, tr_tt]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro x
    rw [ht, tr_tt]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · intro x hx
    rw [ht, tr_tt, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at hx
    have h3 : P * (x * P') = 0 := by
      ext i j
      exact mul_self_eq_zero.1 (hx (i, j) (Finset.mem_univ _))
    have h4 : x = P' * (P * (x * P')) * P := by simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [h4, h3, Matrix.mul_zero, Matrix.zero_mul]
  · intro x y
    rw [ht, ht, ht, tr_tt, tr_tt, tr_tt]
    simp only [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro x y
    rw [ht, ht, ht, hm, tr_tt, tr_tt, tr_tt]
    generalize P * (x * P') = A
    generalize P * (y * P') = B
    simp only [← sq, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro p
    rw [ht, hb, tr_single, Matrix.single_apply_same]
  · intro v
    have h3 : lr P' P * lr P P' = 1 := ap_ext fun Y => by
      rw [ap_mul, ap_lr, ap_lr, ap_one]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    have h4 : v.trace = (lr P P' * (v * lr P' P)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_one]
    rw [h4, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ht, hb, tr_single, Matrix.diag_apply, ← ap_single (lr P P' * (v * lr P' P)), ap_mul, ap_mul, ap_lr, ap_lr]
    simp only [Matrix.mul_assoc]
  · intro v hv
    have h3 : v * lr P' P = 0 := by
      ext p q
      rw [← ap_single (v * lr P' P), ap_mul, ap_lr, Matrix.mul_assoc, hv q]
      rfl
    refine ap_ext fun Y => ?_
    have h4 : Y = ap (lr P' P) (P * (Y * P')) := by
      rw [ap_lr]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [ap_zero, h4, ← ap_mul, h3, ap_zero]
  · intro x
    rw [hst]
    simp only [Matrix.mul_assoc, c1, Matrix.transpose_mul, c3]

end SiegelZilberPink.IntegralMatrixEigenvalues
