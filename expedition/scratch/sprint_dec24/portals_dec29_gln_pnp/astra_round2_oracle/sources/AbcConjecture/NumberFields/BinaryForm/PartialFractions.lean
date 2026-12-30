module
public import AbcConjecture.NumberFields.BinaryForm.LevelZero
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm

open Finset

section OneVariable

open Polynomial

variable {K : Type} [Field K]

theorem exists_sum_mul_prod_pow_X_sub_C {q : ℕ} (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  classical
  have : Nonempty (Fin q) := ⟨v₀⟩
  have hq : 1 ≤ q := Fin.pos v₀
  have hqe : (q - 1) * e + e = q * e := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    ring
  set L : Fin q → K[X] := fun w => (X - C (θ w)) ^ e
  have hmon : ∀ w, (L w).Monic := fun w => (monic_X_sub_C _).pow _
  have hLdeg : ∀ w, (L w).natDegree = e := fun w => by simp [L]
  have hcop : Pairwise (Function.onFun IsCoprime L) := fun a b hab =>
    (pairwise_coprime_X_sub_C hθ hab).pow
  obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr hcop
  set f : Fin q → K[X] := fun v => ∏ w ∈ univ.erase v, L w
  have hμ' : ∑ v, μ v * f v = 1 := by simpa [f, Finset.compl_singleton] using hμ
  have hfmon : ∀ v, (f v).Monic := fun v => monic_prod_of_monic _ _ fun w _ => hmon w
  have hfdeg : ∀ v, (f v).natDegree = (q - 1) * e := fun v => by
    rw [natDegree_prod_of_monic _ _ fun w _ => hmon w]
    simp [hLdeg, Finset.card_erase_of_mem]
  have hF : ∀ v, L v * f v = ∏ w, L w := fun v => Finset.mul_prod_erase _ _ (mem_univ v)
  set R : Fin q → K[X] := fun v => (p * μ v) %ₘ L v
  set Q : Fin q → K[X] := fun v => (p * μ v) /ₘ L v
  set S : K[X] := (∑ v, Q v) * L v₀
  set r : Fin q → K[X] := fun v => R v + if v = v₀ then S else 0
  have hsum : p = ∑ v, r v * f v := by
    calc p = p * ∑ v, μ v * f v := by rw [hμ', mul_one]
      _ = ∑ v, (p * μ v) * f v := by
            rw [Finset.mul_sum]
            simp only [mul_assoc]
      _ = ∑ v, (R v + L v * Q v) * f v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [modByMonic_add_div]
      _ = ∑ v, R v * f v + (∑ v, Q v) * ∏ w, L w := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hF v]; ring
      _ = ∑ v, r v * f v := by
            simp only [r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', mem_univ, ite_true, S, ← hF v₀]
            ring
  have hRdeg : ∀ v, (R v).natDegree + (q - 1) * e ≤ N := fun v => by
    by_cases h0 : R v = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt (p * μ v) (hmon v))
      rw [hLdeg] at this
      omega
  refine ⟨r, fun v => ?_, hsum⟩
  by_cases hv : v = v₀
  · subst hv
    have hrest : r v * f v = p - ∑ w ∈ univ.erase v, R w * f w := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [hsum]
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [r, Finset.ne_of_mem_erase hw]
    have hle : (r v * f v).natDegree ≤ N := by
      rw [hrest]
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      exact (natDegree_mul_le).trans (by rw [hfdeg]; exact hRdeg w)
    by_cases h0 : r v = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul h0 (hfmon v).ne_zero, hfdeg] at hle
      omega
  · have : r v = R v := by simp [r, hv]
    rw [this]
    have := hRdeg v
    omega

end OneVariable

open MvPolynomial

variable {K : Type} [Field K]

def dehomogenize : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![1, Polynomial.X]

def homogenize (M : ℕ) : Polynomial K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i
  map_add' p p' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]

theorem homogenize_apply (M : ℕ) (p : Polynomial K) :
    homogenize M p = ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i := rfl

theorem isHomogeneous_homogenize (M : ℕ) (p : Polynomial K) : (homogenize M p).IsHomogeneous M := by
  rw [homogenize_apply]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := ((isHomogeneous_C (Fin 2) (p.coeff i)).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (M - i))).mul
    (isHomogeneous_X_pow (R := K) (1 : Fin 2) i)
  convert this using 1
  omega

theorem dehomogenize_homogenize {M : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ M) :
    dehomogenize (homogenize M p) = p := by
  rw [homogenize_apply, map_sum]
  conv_rhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dehomogenize, Polynomial.C_mul_X_pow_eq_monomial]

theorem natDegree_dehomogenize_homogenize_le (M : ℕ) (p : Polynomial K) :
    (dehomogenize (homogenize M p)).natDegree ≤ M := by
  rw [homogenize_apply, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simpa [dehomogenize, Polynomial.C_eq_algebraMap] using
    (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'

theorem homogenize_dehomogenize {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    homogenize M (dehomogenize P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = M := by
    have := hP (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [Fin.sum_univ_two] using this
  have hdehom : dehomogenize (monomial d (P.coeff d)) = Polynomial.C (P.coeff d) * Polynomial.X ^ (d 1) := by
    simp [dehomogenize, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.C_eq_algebraMap]
  rw [hdehom, homogenize_apply, Finset.sum_eq_single (d 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show M - d 1 = d 0 by omega, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem natDegree_dehomogenize_le {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    (dehomogenize P).natDegree ≤ M := by
  rw [← homogenize_dehomogenize hP]
  exact natDegree_dehomogenize_homogenize_le M _

theorem dehomogenize_coLinear {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    dehomogenize (coLinear g₀ θ v) =
      Polynomial.C g₀ * ∏ w ∈ univ.erase v, (Polynomial.X - Polynomial.C (θ w)) := by
  simp [dehomogenize, coLinear, map_prod, Polynomial.C_eq_algebraMap]

theorem isHomogeneous_coLinear {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    (coLinear g₀ θ v).IsHomogeneous (q - 1) := by
  have hlin : ∀ w, (X 1 - C (θ w) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := fun w =>
    (isHomogeneous_X K 1).sub (by simpa using (isHomogeneous_C (Fin 2) (θ w)).mul (isHomogeneous_X K 0))
  have := (isHomogeneous_C (Fin 2) g₀).mul (IsHomogeneous.prod (univ.erase v) (fun w => X 1 - C (θ w) * X 0) (fun _ => 1) fun w _ => hlin w)
  unfold coLinear
  convert this using 1
  simp [Finset.card_erase_of_mem]

theorem partialFractions : PartialFractions := by
  intro K _ q e N g₀ θ hq hg₀ hθ hN P hP
  classical
  set v₀ : Fin q := ⟨0, hq⟩
  obtain ⟨r, hr, hsum⟩ := exists_sum_mul_prod_pow_X_sub_C e N θ v₀ hθ hN (dehomogenize P)
    (natDegree_dehomogenize_le hP)
  set h : Fin q → MvPolynomial (Fin 2) K :=
    fun v => homogenize (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v) with hh
  refine ⟨h, fun v => isHomogeneous_homogenize _ _, ?_⟩
  have hdeg : ∀ v, (Polynomial.C (g₀ ^ e)⁻¹ * r v).natDegree ≤ N - (q - 1) * e := fun v =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hr v)
  have hRHS : (∑ v, h v * coLinear g₀ θ v ^ e).IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    have := (isHomogeneous_homogenize (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v)).mul
      ((isHomogeneous_coLinear g₀ θ v).pow e)
    convert this using 1
    have : (q - 1) * e ≤ q * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  rw [← homogenize_dehomogenize hP, ← homogenize_dehomogenize hRHS]
  congr 1
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hne : g₀ ^ e ≠ 0 := pow_ne_zero _ hg₀
  rw [map_mul, map_pow, hh, dehomogenize_homogenize (hdeg v), dehomogenize_coLinear, mul_pow,
    Finset.prod_pow, ← Polynomial.C_pow, mul_comm (Polynomial.C (g₀ ^ e)⁻¹) (r v), mul_assoc,
    ← mul_assoc (Polynomial.C (g₀ ^ e)⁻¹), ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1,
    one_mul]

end AbcNumberFields.BinaryForm
