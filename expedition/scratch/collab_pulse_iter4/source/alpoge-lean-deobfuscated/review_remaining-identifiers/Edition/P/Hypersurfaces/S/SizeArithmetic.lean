/- Reading edition
Shows the size predicate holds for small integers, zero and one, and is preserved under
finite sums and products with explicit growth, then bounds sizes of roots of bounded
relations.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.A.AlgebraicSizeArithmeticAndRoots
set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta.SizeArithmetic
open SmoothHypersurfaces2.AlgebraicSize Module
variable {L : Type} [Field L] {A : ℝ}
theorem int (z : ℤ) (a : 1 ≤ A) (h : (z.natAbs : ℝ) ≤ A) : Size2 A (z : L) := by
  refine ⟨⟨1, one_pos, by rwa [Nat.cast_one], (natCast_bounded 1).mul (isIntegral_algebraMap (R := ℤ) (A := L) (x := z))⟩, fun ι => ?_⟩
  rwa [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
theorem size_zero (a : 1 ≤ A) : Size2 A (0 : L) := by
  have h := int (L := L) 0 a (by simpa using zero_le_one.trans a)
  rwa [Int.cast_zero] at h
theorem size_one2 (a : 1 ≤ A) : Size2 A (1 : L) := by
  have h := int (L := L) 1 a (by simpa using a)
  rwa [Int.cast_one] at h
theorem size_finset_sum {κ : Type} (x : κ → L) (h : ∀ i, Size2 A (x i)) (s : Finset κ) : Size2 ((A * 2) ^ s.card) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact size_zero (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ, ← mul_assoc, add_comm (x a)]
    exact add ih (h a)
theorem size_finset_prod {κ : Type} (x : κ → L) (h : ∀ i, Size2 A (x i)) (s : Finset κ) : Size2 (A ^ s.card) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact size_one2 (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul (h a) ih
theorem size_of_val {p b σ : ℕ} (hb : b ≤ σ) (hp : p ≤ σ) (A2 : 2 ≤ A) {y : Fin p → L} (h : ∀ i, Size2 A (y i)) {t : L} (v : Val b y t) : Size2 (A ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) t := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := v
  have A1 : 1 ≤ A := one_le_two.trans A2
  have q : ∀ w : Fin b → Option (Fin p), Size2 (A ^ b * A ^ b) (MvPolynomial.aeval y (MvPolynomial.C (a w) * ∏ j, (w j).elim 1 MvPolynomial.X : MvPolynomial (Fin p) ℤ)) := fun w => by
    rw [map_mul, map_prod, MvPolynomial.aeval_C, eq_intCast]
    have l : ((a w).natAbs : ℝ) ≤ 2 ^ b := by exact_mod_cast (ha w).trans b.lt_two_pow_self.le
    refine mul (int _ (one_le_pow₀ A1) (l.trans (pow_le_pow_left₀ zero_le_two A2 b))) (mono (size_finset_prod (A := A) _ (fun j => ?_) _) (by rw [Finset.card_univ, Fintype.card_fin]))
    cases w j with
    | none => simpa using size_one2 A1
    | some i => simpa using h i
  rw [wordPolynomial, map_sum]
  refine mono (size_finset_sum _ q _) ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left A2 (by positivity)) _).trans ?_
  rw [← pow_add, ← pow_succ, ← pow_mul]
  exact pow_le_pow_right₀ A1 (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.succ_le_succ hp) b).trans (Nat.pow_le_pow_right σ.succ_pos hb)))
end SmoothHypersurfaces2.Vojta.SizeArithmetic
namespace SmoothHypersurfaces2.Vojta.SizeArithmetic
theorem exists_polynomial_of_nonzero_coeff_vector {L : Type} [Field L] {b : ℕ} (a : Fin b → L) (a0 : a ≠ 0) : ∃ f : Polynomial L, f ≠ 0 ∧ f.natDegree ≤ b ∧ (∀ i, f.coeff i = 0 ∨ ∃ k, f.coeff i = a k) ∧
    ∀ t, f.eval t = ∑ k, a k * t ^ (k : ℕ) := by
  have c : ∀ k : Fin b, (∑ k : Fin b, Polynomial.monomial k (a k)).coeff k = a k := fun k => by
    simp [Polynomial.coeff_monomial, Fin.val_inj]
  refine ⟨∑ k : Fin b, Polynomial.monomial k (a k), fun z => a0 (funext fun k => by rw [← c, z]; rfl),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_monomial_le _).trans k.2.le, fun i => ?_, fun t => by simp [Polynomial.eval_finsetSum]⟩
  by_cases h : i < b
  · exact .inr ⟨⟨i, h⟩, c ⟨i, h⟩⟩
  · have n : ∀ k : Fin b, (k : ℕ) ≠ i := fun k q => h (q ▸ k.2)
    exact .inl (by simp [Polynomial.coeff_monomial, n])
theorem size_factor_mul_le_pow (s σ r : ℕ) (hRPos24 : 0 < r) : s * (σ + 1 + (2 * r + 1) + 1) ≤ (2 * r) ^ (s + (σ + 5)) := by
  have u : 1 < 2 * r := by omega
  have a := (Nat.lt_pow_self (n := σ + 4) u).le
  rw [pow_add, pow_succ]
  exact Nat.mul_le_mul (Nat.lt_pow_self u).le (le_trans (by nlinarith) (Nat.mul_le_mul_right _ a))
end SmoothHypersurfaces2.Vojta.SizeArithmetic
open SmoothHypersurfaces2.AlgebraicSize SmoothHypersurfaces2.Vojta.SizeArithmetic in
theorem SmoothHypersurfaces2.Vojta.computable_size_bound_of_relation : SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → SmoothHypersurfaces2.Vojta.HeightScaleEstimates → SmoothHypersurfaces2.Vojta.WordPolynomialBounds → SmoothHypersurfaces2.Vojta.AnnihilatedElementSizeBound := by
  intro hPrimrecIff _ _
  refine ⟨fun σ => (σ + (σ + 1)) * (σ + 1) ^ σ + (σ + 5), ((hPrimrecIff _ _).1 ((hPrimrecIff _ _).1 ((hPrimrecIff _ _).1 Primrec.id Primrec.succ).1 ((hPrimrecIff _ _).1 Primrec.succ Primrec.id).2.2.1).2.1
    ((hPrimrecIff _ _).1 Primrec.id (Primrec.const 5)).1).1.to_comp, fun σ b hb p hp L _ _ a y H H1 ha al => ?_⟩
  obtain ⟨c, c0, hc, e⟩ := al
  obtain ⟨f, hfProp, dg, co, ev⟩ := exists_polynomial_of_nonzero_coeff_vector c c0
  have G2 : 2 ≤ 2 * H := by linarith
  have hOneLe2H : 1 ≤ 2 * H := by linarith
  refine mono (size_root_of_coeff_bounds (A := (2 * H) ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) (m := σ) le_rfl (G2.trans (le_self_pow₀ hOneLe2H (by positivity))) hfProp (dg.trans hb) (fun i _ => ?_) ((ev y).trans e)) ?_
  · rcases co i with q | ⟨k, q⟩
    · rw [q]
      exact size_zero (one_le_pow₀ hOneLe2H)
    · rw [q]
      exact size_of_val hb hp G2 (fun j => mono (ha j) (by linarith)) (hc k)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLe2H (size_factor_mul_le_pow _ σ _ Module.finrank_pos)
