/- Reading edition
Encodes multi-indices as derivative words, defines Taylor functionals on polynomials, and
shows generalized Wronskians transform under a change of frame by a power of the frame
determinant via symmetric power matrices.
-/

import P.PureShimura.I.IteratedDirectionalDerivatives

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.Z.wittDen
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : smallCols s → Fin s → smallCols s} {p : smallCols s} {f g : smallCols s → ℂ}

def dyadicScale (ν : Fin s →₀ ℕ) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν a) a
@[to_additive] theorem prod_wd {M : Type} [CommMonoid M] (g : Fin s → M) (ν : Fin s →₀ ℕ) :
    ((dyadicScale ν).map g).prod = ∏ a, g a ^ ν a := by
  rw [Fin.prod_univ_def, dyadicScale]
  induction List.finRange s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
      List.map_cons, List.prod_cons]
theorem length_wordOf (ν : Fin s →₀ ℕ) : (dyadicScale ν).length = ν.degree := by
  rw [dyadicScale, List.length_flatMap, ← Fin.sum_univ_def, Finsupp.degree_eq_sum]; simp
theorem count_wordOf (ν : Fin s →₀ ℕ) (b : Fin s) : (dyadicScale ν).count b = ν b := by
  rw [dyadicScale, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def multiIndexToFinsupp (ν : MultiIndex2 s i) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => ν.1 a
theorem toFinsupp_injective3 : Function.Injective (multiIndexToFinsupp : MultiIndex2 s i → _) := fun _ _ e => Subtype.ext (funext fun a => Fin.ext (DFunLike.congr_fun e a))
theorem degree_toFinsupp_le (ν : MultiIndex2 s i) : (multiIndexToFinsupp ν).degree ≤ i := (Finsupp.degree_eq_sum _).trans_le ν.2
theorem exists_toFinsupp_eq {α : Fin s →₀ ℕ} (h : α.degree ≤ i) : ∃ ν : MultiIndex2 s i, multiIndexToFinsupp ν = α := ⟨⟨fun a => ⟨α a, Nat.lt_succ_of_le
  ((Finsupp.le_degree a α).trans h)⟩, (Finsupp.degree_eq_sum α).ge.trans h⟩, Finsupp.ext fun _ => rfl⟩
abbrev Poly2 (s : ℕ) := MvPolynomial (Fin s) ℂ
def S (f : smallCols s → ℂ) (p : smallCols s) : Poly2 s →ₗ[ℂ] ℂ := (basisMonomials _ _).constr ℂ fun ν => saturation5 (standard_statement s) (dyadicScale ν) f p
theorem taylor_monomial2 (ν : Fin s →₀ ℕ) : S f p (monomial ν 1) = saturation5 (standard_statement s) (dyadicScale ν) f p := (basisMonomials _ _).constr_basis ℂ _ ν
theorem derivative_pairing_mul_X (hf : AnalyticAt ℂ f p) (b : Fin s) (P : Poly2 s) : S (saturation5 (standard_statement s) [b] f) p P = S f p (P * X b) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => rw [add_mul, map_add, map_add, h, k]
  | monomial ν c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_smul, map_smul, ← pow_one (X b),
      ← monomial_add_single, taylor_monomial2, taylor_monomial2, ← map_mem2]
    exact congrArg _ (iteratedDeriv_perm_eventuallyEq hf (List.perm_iff_count.2 fun a => by
      simp [count_wordOf, List.count_singleton, Finsupp.single_apply])).self_of_nhds
def ActiveKeysBounded (k : ℕ) (R : Poly2 s) : Prop := ∀ α : Fin s →₀ ℕ, k ≤ α.degree → R.coeff α = 0
theorem linearMap_eq_sum_coeff_monomial {P : Poly2 s} (h : ActiveKeysBounded (i + 1) P) (T : Poly2 s →ₗ[ℂ] ℂ) :
    T P = ∑ μ : MultiIndex2 s i, P.coeff (multiIndexToFinsupp μ) * T (monomial (multiIndexToFinsupp μ) 1) := by
  simp only [← smul_eq_mul, ← map_smul T, ← map_sum T]
  refine congrArg T (MvPolynomial.ext _ _ fun α => ?_)
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  rcases le_or_gt α.degree i with l | l
  · obtain ⟨ν, rfl⟩ := exists_toFinsupp_eq l
    simp [toFinsupp_injective3.eq_iff]
  · exact (h α l).trans (Finset.sum_eq_zero fun μ _ => by rw [if_neg fun e : multiIndexToFinsupp μ = α => (degree_toFinsupp_le μ).not_gt (e ▸ l), smul_zero]).symm
theorem prod_map_isHomogeneous (M : Matrix (Fin s) (Fin s) ℂ) (l : List (Fin s)) : (l.map M.toMvPolynomial).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons a l ih => rw [List.length_cons, add_comm]; exact (M.toMvPolynomial_isHomogeneous a).mul ih
theorem sym (hA : AnalyticAt ℂ A p) (l : List (Fin s)) : ∀ h, AnalyticAt ℂ h p → ∃ R, ActiveKeysBounded l.length R ∧ ∀ f, AnalyticAt ℂ f p →
    saturation5 A l (fun w => h w * f w) p = S f p (C (h p) * (l.map (of (A p)).toMvPolynomial).prod + R) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h _ => ⟨0, fun _ _ => rfl, fun f _ => by
      rw [add_zero, C_mul', map_smul, List.map_nil, List.prod_nil, ← C_1, C_apply, taylor_monomial2,
        List.eq_nil_of_length_eq_zero (length_wordOf 0)]; rfl⟩
  | append_singleton l a ih =>
    intro h hh
    have hMulAnalytic := fun b => hh.fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA a) b)
    have hAnalytic := fun f (hf : AnalyticAt ℂ f p) b => hAnalytic2 (A := standard_statement s) analyticAt_const hf [b]
    obtain ⟨R, r1, r2⟩ := ih _ (hAnalytic2 hA hh [a])
    choose Q hFirstProduct hSecondProduct using fun b => ih _ (hMulAnalytic b)
    refine ⟨C (saturation5 A [a] h p) * (l.map (of (A p)).toMvPolynomial).prod + R + ∑ b, Q b * X b, fun α e => ?_, fun f hf => ?_⟩
    · rw [List.length_append, List.length_singleton] at e
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ((prod_map_isHomogeneous _ l).C_mul _).coeff_eq_zero (by omega), r1 α (by omega), coeff_sum, zero_add, zero_add]
      refine Finset.sum_eq_zero fun b _ => notMem_support_iff.1 fun m => ?_
      rw [support_mul_X, Finset.mem_map] at m
      obtain ⟨β, m, rfl⟩ := m
      exact mem_support_iff.1 m (hFirstProduct b β (by simpa using e))
    · rw [map_mem2, (hLiftCongr (deriv_mul_eventuallyEq hh hf a) l).self_of_nhds, add hA ((hAnalytic2 hA hh _).fun_mul hf) (hh.fun_mul (hAnalytic2 hA hf _)), r2 f hf,
        show (fun w => h w * saturation5 A [a] f w) = fun w => ∑ b, 1 * (h w * A w a b * saturation5 (standard_statement s) [b] f w) from funext fun w =>
          (congrArg _ (continuousLinearMap_apply_eq_sum _ _)).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => by
            rw [one_mul, mul_right_comm, ← mul_assoc]; rfl)),
        (ratio_scalar_descends _ _ hA (fun b _ => (hMulAnalytic b).fun_mul (hAnalytic f hf b)) l).self_of_nhds]
      simp only [one_mul, hSecondProduct _ _ (hAnalytic f hf _), derivative_pairing_mul_X hf, ← map_sum, ← map_add]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, toMvPolynomial, add_left_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg (fun x => S f p (_ + x)) (Finset.sum_congr rfl fun b _ => by
        rw [← C_mul_X_eq_monomial, map_mul, of_apply]; ring)
def monomialSubstMatrix (i : ℕ) (M : Matrix (Fin s) (Fin s) ℂ) : Matrix (MultiIndex2 s i) (MultiIndex2 s i) ℂ :=
  of fun μ ν => (bind₁ M.toMvPolynomial (monomial (multiIndexToFinsupp ν) 1)).coeff (multiIndexToFinsupp μ)
theorem bind_monomial_eq_prod (g : Fin s → Poly2 s) (ν : Fin s →₀ ℕ) : bind₁ g (monomial ν 1) = ((dyadicScale ν).map g).prod := by
  rw [prod_wd]
  exact (aeval_monomial g ν 1).trans (by rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _])
theorem symPowDet_mul (M M' : Matrix (Fin s) (Fin s) ℂ) : (monomialSubstMatrix i (M * M')).det = (monomialSubstMatrix i M).det * (monomialSubstMatrix i M').det := by
  rw [mul_comm, ← det_mul]
  refine congrArg det (Matrix.ext fun μ ν => ?_)
  rw [monomialSubstMatrix, of_apply, funext (toMvPolynomial_mul M M'), ← bind₁_bind₁]
  exact (linearMap_eq_sum_coeff_monomial (i := i) (fun α e => by
    rw [bind_monomial_eq_prod]; exact (prod_map_isHomogeneous M _).coeff_eq_zero (((length_wordOf _).trans_le (degree_toFinsupp_le ν)).trans_lt e).ne')
    (lcoeff ℂ (multiIndexToFinsupp μ) ∘ₗ (bind₁ M'.toMvPolynomial).toLinearMap)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem ratIndicator (s i : ℕ) : ∃ m, ∀ M : Matrix (Fin s) (Fin s) ℂ, (monomialSubstMatrix i M).det = M.det ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, ∑ ν : MultiIndex2 s i, multiIndexToFinsupp ν a = m := by
    rcases isEmpty_or_nonempty (Fin s) with _ | ⟨⟨b⟩⟩
    · exact ⟨0, isEmptyElim⟩
    refine ⟨∑ ν : MultiIndex2 s i, multiIndexToFinsupp ν b, fun a => Fintype.sum_bijective (fun ν : MultiIndex2 s i => (⟨fun c => ν.1 (Equiv.swap a b c),
      (Equiv.sum_comp (Equiv.swap a b) fun c => (ν.1 c : ℕ)).trans_le ν.2⟩ : MultiIndex2 s i)) (Function.Involutive.bijective fun ν =>
        Subtype.ext (funext fun c => congrArg ν.1 (Equiv.swap_apply_self a b c))) _ _ fun ν => ?_⟩
    simp [multiIndexToFinsupp]
  have d : ∀ D : Fin s → ℂ, (monomialSubstMatrix i (diagonal D)).det = (diagonal D).det ^ m := fun D => by
    have : monomialSubstMatrix i (diagonal D) = diagonal fun ν => ∏ a, D a ^ multiIndexToFinsupp ν a := Matrix.ext fun μ ν => by
      have e : ∀ a, (diagonal D).toMvPolynomial a = C (D a) * X a := fun a => (Finset.sum_eq_single a
        (fun b _ n => by rw [diagonal_apply_ne' _ n, map_zero]) (by simp)).trans (by rw [diagonal_apply_eq, C_mul_X_eq_monomial])
      rw [monomialSubstMatrix, of_apply, bind_monomial_eq_prod, prod_wd]
      simp only [e, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← prod_wd X, ← bind_monomial_eq_prod, bind₁_X_left, AlgHom.id_apply, coeff_C_mul, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | n
      exacts [by simp, by rw [if_neg (toFinsupp_injective3.ne n), mul_zero, diagonal_apply_ne' _ n]]
    rw [this, det_diagonal, det_diagonal, Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_pow_eq_pow_sum, hm]
  refine ⟨m, fun M => diagonal_transvection_induction (fun M => (monomialSubstMatrix i M).det = M.det ^ m) M (fun D _ => d D)
    (fun ⟨a, b, n, c⟩ => ?_) fun M M' h h' => by rw [symPowDet_mul, h, h', det_mul, mul_pow]⟩
  have e1 := symPowDet_mul (i := i) (transvection a b c) (transvection a b (-c))
  have e2 := symPowDet_mul (i := i) (transvection a b c * transvection a b c) (diagonal (Pi.mulSingle a 2))
  rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero, ← diagonal_one, d, diagonal_one, det_one,
    one_pow] at e1
  rw [show transvection a b c * transvection a b c * diagonal (Pi.mulSingle a 2) = diagonal (Pi.mulSingle a 2) * transvection a b c by
    rw [transvection_mul_transvection_same _ _ n]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [transvection, n, n.symm, two_mul]
    rw [transvection, transvection, Matrix.add_apply, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h]
    rcases eq_or_ne x y with rfl | h <;> simp [h], symPowDet_mul, symPowDet_mul, mul_comm, d,
    mul_left_inj' (pow_ne_zero _ (by rw [det_diagonal, Finset.prod_pi_mulSingle']; simp)), left_eq_mul₀ (left_ne_zero_of_mul_eq_one e1.symm)] at e2
  rw [TransvectionStruct.det, one_pow]
  exact e2

theorem wronskian_frame_change : WronskianDeterminant := fun s i => (ratIndicator s i).imp fun m hm A h f p hA hh hf => by
  choose R r1 r2 using fun ν : MultiIndex2 s i => sym hA (dyadicScale (multiIndexToFinsupp ν)) h hh
  simp only [length_wordOf, ← bind_monomial_eq_prod] at r1 r2
  have z : ∀ (ν : MultiIndex2 s i) α, (multiIndexToFinsupp ν).degree < α.degree → (bind₁ (of (A p)).toMvPolynomial (monomial (multiIndexToFinsupp ν) 1)).coeff α = 0 :=
    fun ν α e => by rw [bind_monomial_eq_prod]; exact (prod_map_isHomogeneous _ _).coeff_eq_zero ((length_wordOf _).trans_lt e).ne'
  have t : (h p • monomialSubstMatrix i (of (A p))).BlockTriangular fun ν => (multiIndexToFinsupp ν).degree := fun μ ν e => mul_eq_zero_of_right _ (z ν _ e)
  have t' := t.add (N := of fun μ ν => (R ν).coeff (multiIndexToFinsupp μ)) fun μ ν e => r1 ν _ e.le
  have e := t.det.trans (.trans (Finset.prod_congr rfl fun k _ => congrArg det (Matrix.ext fun μ ν =>
    (add_eq_left.2 (r1 ν _ (ν.2.trans μ.2.symm).le)).symm)) t'.det.symm)
  rw [← hm, mul_comm _ (_ ^ _), ← det_smul, e, ← det_transpose, generalizedWronskian, generalizedWronskian, ← det_mul]
  refine congrArg det (Matrix.ext fun ν μ => (r2 ν _ (hf μ)).trans ((linearMap_eq_sum_coeff_monomial (i := i) (fun α e => ?_) _).trans
    (Finset.sum_congr rfl fun l _ => by rw [taylor_monomial2, MvPolynomial.coeff_add, coeff_C_mul]; rfl)))
  rw [MvPolynomial.coeff_add, coeff_C_mul, z ν α ((degree_toFinsupp_le ν).trans_lt e), r1 ν α ((degree_toFinsupp_le ν).trans (Nat.le_of_succ_le e)), mul_zero, add_zero]

end PureShimura2.Z.wittDen
