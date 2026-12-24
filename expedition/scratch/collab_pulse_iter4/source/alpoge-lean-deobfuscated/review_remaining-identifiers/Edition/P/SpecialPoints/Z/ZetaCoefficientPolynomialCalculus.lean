/- Reading edition
Develops arithmetic for polynomials whose coefficients are bounded integer expressions in
ζ, covering iterate monotonicity, ring operations, determinants, derivatives, finiteness
counts, and specialization of coefficients and degrees.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.AdditionalResults.I.IntegerPolynomialSizeBounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem AdmissibleGrowthFunction.le_apply2 (h : AdmissibleGrowthFunction ζ F) (R : ℕ) : R ≤ F R := (Setup6.standardProductBasis le_rfl).trans (h.inducedMap.le R)
theorem AdmissibleGrowthFunction.le (h : AdmissibleGrowthFunction ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.le_apply2 k R
theorem AdmissibleGrowthFunction.mono (h : AdmissibleGrowthFunction ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.le_apply2 l R
theorem AdmissibleGrowthFunction.hundred_le_lam (h : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 R) (k : ℕ) : ScaleAtLeast65536 (F^[k] R) := le_trans b (h.le k R)
theorem AdmissibleGrowthFunction.iterate_mono7 (h : AdmissibleGrowthFunction ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.inducedMap.mono.iterate k l
theorem iterate_iterate_eq_add (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem AdmissibleGrowthFunction.le_iterate_succ_of_level_bound (h : AdmissibleGrowthFunction ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (Setup6.up p l).trans ((h.inducedMap.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem AdmissibleGrowthFunction.le_iterate_succ_of_tower_bound (h : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 R) {x : ℕ} (p : x ≤ AlgebraicHeight.scale2^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.le_iterate_succ_of_level_bound (j := 1) (p.trans (AlgebraicHeight.iterate_le_A_one_of_large (h.hundred_le_lam b k) l))
theorem AdmissibleGrowthFunction.apply_zero_le_iterate_succ (h : AdmissibleGrowthFunction ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.inducedMap.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem AdmissibleGrowthFunction.parameter_count_le_iterate_succ (h : AdmissibleGrowthFunction ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.apply_zero_le_iterate_succ k R)

abbrev exponentSum3 (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev specializeParameters : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def HasBoundedPolynomialLift : Prop := ∃ P, GrowthBounds.HasBoundedEqualityExpansion.SizeAtMost2 d L P ∧ Q = specializeParameters ζ P
theorem eval_monomial_sumElim (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : specializeParameters ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem degree_sumElim2 (u : τ →₀ ℕ) (w : κ →₀ ℕ) : exponentSum3 (u.sumElim w) = exponentSum3 u + exponentSum3 w := Finsupp.sum_sumElim _ _ _
theorem exists_sumElim_eq (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem sumElim_inj_iff {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem assemble_auxiliary_height_bound {P : MvPolynomial κ ℤ} (h : GrowthBounds.HasBoundedEqualityExpansion.SizeAtMost2 d L P) (a : d ≤ R) (b : L ≤ R) : SizeAtMost2 R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem HasBoundedPolynomialLift.to_uniform_bound (h : HasBoundedPolynomialLift ζ d L Q) (a : d ≤ R) (b : L ≤ R) : isDefinable ζ R Q := h.imp fun _ h => ⟨assemble_auxiliary_height_bound h.1 a b, h.2⟩
theorem isDefinable.mono (h : isDefinable ζ R Q) (l : R ≤ R') : isDefinable ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem isDefinable.has_bounded_polynomial_lift [Fintype κ] (h : isDefinable ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : HasBoundedPolynomialLift ζ R (AlgebraicHeight.scale2^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (AlgebraicHeight.val_prod_le_add (AlgebraicHeight.support_card_and_exponent_bounds (by simpa using n) (h.1.1.trans l)) (l.trans (AlgebraicHeight.scale_le_level_bound _)))⟩, h.2⟩
theorem isDefinable.lift_bound [Fintype κ] (h : isDefinable ζ R Q) (o : AdmissibleGrowthFunction ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    HasBoundedPolynomialLift ζ R (AlgebraicHeight.scale2^[3] (F^[k + 1] R')) Q :=
  h.has_bounded_polynomial_lift (R' := AlgebraicHeight.scale2 (F^[k + 1] R')) (l.trans (AlgebraicHeight.scale_le_level_bound _)) (by nlinarith [AlgebraicHeight.square_le_bound (F^[k + 1] R'), o.parameter_count_le_iterate_succ k R'])
namespace HasBoundedPolynomialLift
theorem mono (h : HasBoundedPolynomialLift ζ d L Q) (a : d ≤ d') (b : L ≤ L') : HasBoundedPolynomialLift ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem zero13 : HasBoundedPolynomialLift ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .zero13 _ _, (map_zero _).symm⟩
theorem one2 : HasBoundedPolynomialLift ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .one2, (map_one _).symm⟩
theorem X (i : κ) : HasBoundedPolynomialLift ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : HasBoundedPolynomialLift ζ d L Q) (h' : HasBoundedPolynomialLift ζ d L' Q') : HasBoundedPolynomialLift ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem sub2 (h : HasBoundedPolynomialLift ζ d L Q) (h' : HasBoundedPolynomialLift ζ d L' Q') : HasBoundedPolynomialLift ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.sub2 h', (map_sub _ _ _).symm⟩
theorem mul (h : HasBoundedPolynomialLift ζ d L Q) (h' : HasBoundedPolynomialLift ζ d' L' Q') : HasBoundedPolynomialLift ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem neg2 (h : HasBoundedPolynomialLift ζ d L Q) : HasBoundedPolynomialLift ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.neg2, (map_neg _ _).symm⟩
theorem pow (h : HasBoundedPolynomialLift ζ d L Q) (n : ℕ) : HasBoundedPolynomialLift ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : HasBoundedPolynomialLift ζ d L Q) (c : ℤ) : HasBoundedPolynomialLift ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : HasBoundedPolynomialLift ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (one2 (ζ := ζ) (κ := κ)).smul c
theorem nat_cast (c : ℕ) : HasBoundedPolynomialLift ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem sum2 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, HasBoundedPolynomialLift ζ d (L i) (p i)) : HasBoundedPolynomialLift ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .sum2 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem abelianProd {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, HasBoundedPolynomialLift ζ (d i) (L i) (p i)) :
    HasBoundedPolynomialLift ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .abelianProd S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, HasBoundedPolynomialLift ζ d L (M i j)) :
    HasBoundedPolynomialLift ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem monomial3 (w : κ →₀ ℕ) : HasBoundedPolynomialLift ζ (exponentSum3 w) 1 (monomial w 1) :=
  ⟨_, (GrowthBounds.HasBoundedEqualityExpansion.SizeAtMost2.monomial_one (Finsupp.sumElim 0 w)).mono (by rw [← exponentSum3, degree_sumElim2]; simp) le_rfl, by rw [eval_monomial_sumElim]; simp⟩
theorem ratio_scalar_descends (h : HasBoundedPolynomialLift ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + exponentSum3 w ≤ d → ∃ e, k + e ≤ d' ∧ HasBoundedPolynomialLift ζ e L' (ψ (monomial w 1))) : HasBoundedPolynomialLift ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (sum2 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := exists_sumElim_eq m
  obtain ⟨e, l, z⟩ := g w (exponentSum3 u) ((degree_sumElim2 u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : HasBoundedPolynomialLift ζ (exponentSum3 u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (GrowthBounds.HasBoundedEqualityExpansion.SizeAtMost2.monomial_one (u.sumElim 0)).mono (by rw [← exponentSum3, degree_sumElim2]; simp) le_rfl, by rw [eval_monomial_sumElim]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [eval_monomial_sumElim, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : HasBoundedPolynomialLift ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, HasBoundedPolynomialLift ζ d' L' (g i)) :
    HasBoundedPolynomialLift ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.ratio_scalar_descends (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨exponentSum3 w * d', by nlinarith, by
  have := abelianProd w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show HasBoundedPolynomialLift ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : HasBoundedPolynomialLift ζ d L Q) (e : κ → τ) : HasBoundedPolynomialLift ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem pderiv2 (h : HasBoundedPolynomialLift ζ d L Q) (i : κ) : HasBoundedPolynomialLift ζ d (L * d) (pderiv i Q) := h.ratio_scalar_descends (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨exponentSum3 w, l, by
  have := ((nat_cast (w i)).mul (monomial3 (ζ := ζ) (w - .single i 1))).mono (d' := exponentSum3 w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show HasBoundedPolynomialLift ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem option_equiv_left_coeff {Q : MvPolynomial (Option κ) ℂ} (h : HasBoundedPolynomialLift ζ d L Q) (i : ℕ) : HasBoundedPolynomialLift ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.ratio_scalar_descends (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨exponentSum3 w, l, by
    show HasBoundedPolynomialLift ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(monomial3 _).mono (by rw [exponentSum3, exponentSum3, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, zero13]⟩
  rwa [mul_one] at this
theorem norm_eval_le (h : HasBoundedPolynomialLift ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end HasBoundedPolynomialLift

theorem isDefinable.degree_and_coeff_bounds (h : isDefinable ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → exponentSum3 w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, SizeAtMost2 R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @exists_sumElim_eq κ (Fin s)
  have q : (specializeParameters ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), eval_monomial_sumElim, coeff_monomial]
  have l : ∀ m ∈ P.support, exponentSum3 (u m) + exponentSum3 (v m) ≤ R := fun m q => by rw [← degree_sumElim2, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (sumElim_inj_iff.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem isDefinable.indexWeight (h : isDefinable ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.degree_and_coeff_bounds w).1 c
theorem HasBoundedPolynomialLift.indexWeight (h : HasBoundedPolynomialLift ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := exists_sumElim_eq m
  rw [eval_monomial_sumElim]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((degree_sumElim2 u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem isDefinable.lo (h : isDefinable ζ R Q) (o : AdmissibleGrowthFunction ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.degree_and_coeff_bounds w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem isDefinable.of_bounded_coeffs (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, SizeAtMost2 R P ∧ aeval ζ P = Q.coeff w) : isDefinable ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((degree_sumElim2 u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := exists_sumElim_eq m
    simp only [coeff_sum, coeff_monomial, sumElim_inj_iff, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (eval_monomial_sumElim _ _ _).symm
theorem isDefinable.of_coeffs_subset (h : isDefinable ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    isDefinable ζ (R + d) Q' := .of_bounded_coeffs a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.degree_and_coeff_bounds v).2
open Setup6 in
theorem finite_and_card_le_of_size_at_most {σ : Type} [Fintype σ] (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, SizeAtMost2 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (constantLift b (a := 1) (by norm_num))
  exact Setup6.scale2 b (.trans (by omega) (ad b o (standardProductBasis le_rfl))) (Setup6.scale2 b o (standardProductBasis n))
theorem finite_bounded_zeta_polys [Fintype κ] (b : ScaleAtLeast65536 R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ isDefinable ζ R Q := by
  obtain ⟨f, c⟩ := finite_and_card_le_of_size_at_most b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | SizeAtMost2 R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | SizeAtMost2 R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | SizeAtMost2 R P} => specializeParameters ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem generic_fiber_eq_map_option_equiv_left : eval2 T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold eval2
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem specialize_coeff (i : ℕ) : (eval2 T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [generic_fiber_eq_map_option_equiv_left, Polynomial.coeff_map]
theorem specialize_natDegree_le : (eval2 T p).natDegree ≤ T.totalDegree := by
  rw [generic_fiber_eq_map_option_equiv_left]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem eval_generic_fiber (y : ℂ) : (eval2 T p).eval y = eval (fun o => o.elim y p) T := by
  unfold eval2
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem derivative_generic_fiber : (eval2 T p).derivative = eval2 (pderiv none T) p := by
  unfold eval2
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end PureShimuraBounds2.HeightSizeComparisons
