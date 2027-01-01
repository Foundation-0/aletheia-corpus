import Ising.PaperII.Planar.Onsager.Definitions

set_option autoImplicit false

/-!
# Onsager's formula: algebra behind the factorization (stage P2U)

Facts about an arbitrary `ℂ`-algebra `A` used in the free-fermion factorization `p2U_amp_prod`.
States are elements of the left module `A` (in the application, matrices supported on the column
of the vacuum).

* `p2U_ferm_prod_eigen`: for commuting involutions `J_1, …, J_r`, an eigenvector of `Σ J_j` with
  eigenvalue `λ` is an eigenvector of `∏ (cosh K + sinh K J_j)` with eigenvalue `exp(K λ)`. This
  replaces the matrix exponential.
* `p2U_ferm_list_eigen`, `p2U_ferm_list_semiconj`: how an operator acts on an ordered product of
  commuting factors, one factor per pair of momenta.
* `p2U_ferm_pair_vac`, `p2U_ferm_pair_occ`: the action of the quadratic form of one pair of
  momenta on the empty and on the occupied pair.
-/

open Finset Matrix

namespace Ising3D

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- If `J_1, …, J_r` are commuting involutions and `(Σ J_j) v = λ v`, then
`∏ (cosh K + sinh K J_j) v = exp(K λ) v`. Induction on `r`: split `v` into the two eigenvectors
`v ± J_1 v` of `J_1`. -/
theorem p2U_ferm_prod_eigen (K : ℂ) (l : List A) (hc : ∀ a ∈ l, ∀ b ∈ l, Commute a b)
    (hsq : ∀ a ∈ l, a * a = 1) (lam : ℂ) (v : A) (hv : l.sum * v = lam • v) :
    (l.map fun a ↦ Complex.cosh K • (1 : A) + Complex.sinh K • a).prod * v =
      Complex.exp (K * lam) • v := by
  induction l generalizing lam v with
  | nil =>
    simp only [List.sum_nil, zero_mul] at hv
    simp only [List.map_nil, List.prod_nil, one_mul]
    by_cases h : lam = 0
    · simp [h]
    · have : v = 0 := by
        have h2 := congrArg (fun w ↦ lam⁻¹ • w) hv
        simpa [smul_smul, inv_mul_cancel₀ h] using h2.symm
      simp [this]
  | cons a l ih =>
    have ha : a * a = 1 := hsq a (by simp)
    have hcl : ∀ b ∈ l, ∀ c ∈ l, Commute b c := fun b hb c hc' ↦
      hc b (by simp [hb]) c (by simp [hc'])
    have hsl : ∀ b ∈ l, b * b = 1 := fun b hb ↦ hsq b (by simp [hb])
    have hcomm : Commute a l.sum := Commute.list_sum_right _ _ fun b hb ↦
      hc a (by simp) b (by simp [hb])
    rw [List.sum_cons, add_mul] at hv
    have hs : l.sum * v = lam • v - a * v := by rw [← hv]; abel
    have hsa : l.sum * (a * v) = lam • (a * v) - v := by
      rw [← mul_assoc, ← hcomm.eq, mul_assoc, hs, mul_sub, mul_smul_comm, ← mul_assoc, ha, one_mul]
    have h1 := ih hcl hsl (lam - 1) (v + a * v) (by
      rw [mul_add, hs, hsa, sub_smul, one_smul, smul_add]; abel)
    have h2 := ih hcl hsl (lam + 1) (v - a * v) (by
      rw [mul_sub, hs, hsa, add_smul, one_smul, smul_sub]; abel)
    rw [List.map_cons, List.prod_cons, mul_assoc]
    set P := (l.map fun a ↦ Complex.cosh K • (1 : A) + Complex.sinh K • a).prod
    have hv2 : v = (2⁻¹ : ℂ) • ((v + a * v) + (v - a * v)) := by
      rw [add_add_sub_cancel, ← two_smul ℂ v, smul_smul]; norm_num
    have hP : P * v = (2⁻¹ : ℂ) • (Complex.exp (K * (lam - 1)) • (v + a * v) +
        Complex.exp (K * (lam + 1)) • (v - a * v)) := by
      conv_lhs => rw [hv2]
      rw [mul_smul_comm, mul_add, h1, h2]
    have e1 : (Complex.cosh K + Complex.sinh K) * Complex.exp (K * (lam - 1)) =
        Complex.exp (K * lam) := by
      rw [Complex.cosh_add_sinh, ← Complex.exp_add]; ring_nf
    have e2 : (Complex.cosh K - Complex.sinh K) * Complex.exp (K * (lam + 1)) =
        Complex.exp (K * lam) := by
      rw [Complex.cosh_sub_sinh, ← Complex.exp_add]; ring_nf
    have haav : a * (a * v) = v := by rw [← mul_assoc, ha, one_mul]
    have e3 : Complex.exp (K * lam) • v = (2⁻¹ : ℂ) •
        (((Complex.cosh K + Complex.sinh K) * Complex.exp (K * (lam - 1))) • (v + a * v) +
        ((Complex.cosh K - Complex.sinh K) * Complex.exp (K * (lam + 1))) • (v - a * v)) := by
      rw [e1, e2, ← smul_add, smul_comm, ← hv2]
    rw [hP, e3]
    generalize Complex.exp (K * (lam - 1)) = E1
    generalize Complex.exp (K * (lam + 1)) = E2
    simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, haav]
    module

/-- If `h` commutes with the factors `g_i`, `i ≠ p`, and `g_p v` is an eigenvector of `h`, then so
is `(∏_i g_i) v`, with the same eigenvalue (the factors commute). -/
theorem p2U_ferm_list_eigen {κ : Type*} (g : κ → A) (hg : ∀ i j, Commute (g i) (g j))
    (h : A) (p : κ) (hh : ∀ i, i ≠ p → Commute h (g i)) (v : A) (mu : ℂ)
    (hv : h * (g p * v) = mu • (g p * v)) (l : List κ) (hl : l.Nodup) (hp : p ∈ l) :
    h * ((l.map g).prod * v) = mu • ((l.map g).prod * v) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    rw [List.nodup_cons] at hl
    by_cases hap : a = p
    · subst hap
      have h1 : Commute (g a) (l.map g).prod := Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact hg a b
      have h2 : Commute h (l.map g).prod := Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hh b fun hba ↦ hl.1 (hba ▸ hb)
      rw [h1.eq, mul_assoc, ← mul_assoc h, h2.eq, mul_assoc, hv, mul_smul_comm]
    · have hpl : p ∈ l := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h'.symm hap
        · exact h'
      rw [mul_assoc, ← mul_assoc h, (hh a hap).eq, mul_assoc, ih hl.2 hpl, mul_smul_comm]

omit [Algebra ℂ A] in
/-- If `T g_i = g'_i T` for every `i`, then `T ∏ g_i = (∏ g'_i) T`. -/
theorem p2U_ferm_list_semiconj {κ : Type*} (T : A) (g g' : κ → A)
    (h : ∀ i, T * g i = g' i * T) (l : List κ) :
    T * (l.map g).prod = (l.map g').prod * T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, h, mul_assoc,
      ih, mul_assoc]

omit [Algebra ℂ A] in
/-- An element that anticommutes with `x` and `y` commutes with `x y`. -/
theorem p2U_ferm_commute_of_anticomm {a x y : A} (hx : a * x + x * a = 0)
    (hy : a * y + y * a = 0) : Commute a (x * y) := by
  have hx' : a * x = -(x * a) := eq_neg_of_add_eq_zero_left hx
  have hy' : a * y = -(y * a) := eq_neg_of_add_eq_zero_left hy
  rw [Commute, SemiconjBy, ← mul_assoc, hx', neg_mul, mul_assoc, hy', mul_neg, neg_neg, mul_assoc]

/-- The quadratic form of one pair of momenta, for creators `x`, `y` and annihilators `x'`, `y'` of
the two real modes `cos(θ j)`, `sin(θ j)`:
`h = -(1/q) [(x' - x)(C (x' + x) + S (y' + y)) + (y' - y)(C (y' + y) - S (x' + x))]`, with
`C = cos θ`, `S = sin θ`. -/
noncomputable def p2U_ferm_h (q C S : ℂ) (x y x' y' : A) : A :=
  -(q⁻¹ • ((x' - x) * (C • (x' + x) + S • (y' + y)) +
    (y' - y) * (C • (y' + y) - S • (x' + x))))

/-- On the empty pair, `h v = -2C v + 2S (q⁻¹ x y) v`. -/
theorem p2U_ferm_pair_vac {q C S : ℂ} (hq : q ≠ 0) {x y x' y' v : A} (hxx : x * x = 0)
    (hyy : y * y = 0) (hxy : x * y + y * x = 0) (hx'x : x' * x + x * x' = q • 1)
    (hy'y : y' * y + y * y' = q • 1) (hx'y : x' * y + y * x' = 0) (hy'x : y' * x + x * y' = 0)
    (hx'v : x' * v = 0) (hy'v : y' * v = 0) :
    p2U_ferm_h q C S x y x' y' * v = (-2 * C) • v + (2 * S) • ((q⁻¹ • (x * y)) * v) := by
  have e1 : x' * (x * v) = q • v := by
    rw [← mul_assoc, eq_sub_of_add_eq hx'x, sub_mul, mul_assoc, hx'v]; simp
  have e2 : y' * (y * v) = q • v := by
    rw [← mul_assoc, eq_sub_of_add_eq hy'y, sub_mul, mul_assoc, hy'v]; simp
  have e3 : x' * (y * v) = 0 := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left hx'y, neg_mul, mul_assoc, hx'v]; simp
  have e4 : y' * (x * v) = 0 := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left hy'x, neg_mul, mul_assoc, hy'v]; simp
  have e5 : x * (x * v) = 0 := by rw [← mul_assoc, hxx, zero_mul]
  have e6 : y * (y * v) = 0 := by rw [← mul_assoc, hyy, zero_mul]
  have e7 : y * (x * v) = -(x * (y * v)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right hxy, neg_mul, mul_assoc]
  simp only [p2U_ferm_h, neg_mul, smul_mul_assoc, add_mul, sub_mul, mul_assoc, hx'v, hy'v,
    mul_add, mul_sub, mul_smul_comm, e1, e2, e3, e4, e5, e6, e7, mul_zero, sub_zero, zero_add,
    zero_sub, smul_neg]
  match_scalars <;> field_simp <;> ring

/-- On the occupied pair, `h (q⁻¹ x y) v = 2S v + 2C (q⁻¹ x y) v`. -/
theorem p2U_ferm_pair_occ {q C S : ℂ} (hq : q ≠ 0) {x y x' y' v : A} (hxx : x * x = 0)
    (hyy : y * y = 0) (hxy : x * y + y * x = 0) (hx'x : x' * x + x * x' = q • 1)
    (hy'y : y' * y + y * y' = q • 1) (hx'y : x' * y + y * x' = 0) (hy'x : y' * x + x * y' = 0)
    (hx'v : x' * v = 0) (hy'v : y' * v = 0) :
    p2U_ferm_h q C S x y x' y' * ((q⁻¹ • (x * y)) * v) =
      (2 * S) • v + (2 * C) • ((q⁻¹ • (x * y)) * v) := by
  have r1 : ∀ w : A, x' * (x * w) = q • w - x * (x' * w) := fun w ↦ by
    rw [← mul_assoc, eq_sub_of_add_eq hx'x, sub_mul, mul_assoc]; simp
  have r2 : ∀ w : A, y' * (y * w) = q • w - y * (y' * w) := fun w ↦ by
    rw [← mul_assoc, eq_sub_of_add_eq hy'y, sub_mul, mul_assoc]; simp
  have r3 : ∀ w : A, x' * (y * w) = -(y * (x' * w)) := fun w ↦ by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left hx'y, neg_mul, mul_assoc]
  have r4 : ∀ w : A, y' * (x * w) = -(x * (y' * w)) := fun w ↦ by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left hy'x, neg_mul, mul_assoc]
  have r5 : ∀ w : A, x * (x * w) = 0 := fun w ↦ by rw [← mul_assoc, hxx, zero_mul]
  have r6 : ∀ w : A, y * (y * w) = 0 := fun w ↦ by rw [← mul_assoc, hyy, zero_mul]
  have r7 : ∀ w : A, y * (x * w) = -(x * (y * w)) := fun w ↦ by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right hxy, neg_mul, mul_assoc]
  simp only [p2U_ferm_h, neg_mul, smul_mul_assoc, add_mul, sub_mul, mul_assoc, hx'v, hy'v,
    mul_add, mul_sub, mul_smul_comm, r1, r2, r3, r4, r5, r6, r7, mul_zero, smul_zero, mul_neg,
    neg_zero, sub_zero, add_zero, zero_sub, smul_neg]
  match_scalars <;> field_simp <;> ring

end Algebra

end Ising3D
