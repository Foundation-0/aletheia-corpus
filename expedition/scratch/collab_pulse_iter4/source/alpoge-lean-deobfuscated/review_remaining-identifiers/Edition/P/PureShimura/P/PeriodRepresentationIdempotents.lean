/- Reading edition
Studies real casts of rational representation matrices, showing they are anti-intertwining
for the form, commute with fixed idempotents, and satisfy trace bounds on adapted
projector data.
-/

import P.PureShimura.S.SymplecticNormsAndIntegralMatrices
import P.PureShimura.I.IntegralLiftSpanConjugation
import P.PureShimura.P.PositiveFormsForCartanInvolutions
import P.SpecialSubvarieties.C.ComplexStructureRigidity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix Siegel2 SubmoduleModel NormedSpace
open W (reindexRat realSquareMatrix FrameworkConditions IsTrivialOn Pair hasBoundedDenominator)
open SubdataAndModularForms (symplecticTrace Db hPolar neatCompatibleMonoid ApproximableFamily taggedConsistencyRows)
open SubdataAndModularForms.A
variable {D : Datum2} {m g g' X Y : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a e' : SquareMatrix m ℚ} {z A : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {h : SquareMatrix D.n ℝ} {x y v : Vec2 D.n ℝ} {q : ℚ} {i : Fin 2} {l α : SquareMatrix D.n ℚ}
theorem realCast_mul2 {n : ℕ} (b c : SquareMatrix n ℚ) : realSquareMatrix (b * c) = realSquareMatrix b * realSquareMatrix c := map_mul ratMatrixToRealHom b c
theorem trace_ratCast3 (b : SquareMatrix m ℚ) : (realSquareMatrix b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem coordIndex5.r {b b' : SquareMatrix m ℚ} (j : coordIndex5 ψ b b') : coordIndex5 (realSquareMatrix ψ) (realSquareMatrix b) (realSquareMatrix b') := (realCast_mul2 bᵀ ψ).symm.trans ((congrArg realSquareMatrix j).trans (realCast_mul2 _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem commute_of_fixed_vector (f : reindexRat (t i) v = v) : Commute (rhoCombination ρ v) (realSquareMatrix (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (realSquareMatrix (e i)) ∘ₗ rhoLinear ρ ∘ₗ (realSquareMatrix (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (realSquareMatrix (e i)) ∘ₗ rhoLinear ρ ∘ₗ (realSquareMatrix (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = countable_algebraicClosure_rat (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [countable_algebraicClosure_rat, c]
      have := congrArg realSquareMatrix (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [realCast_mul2, realCast_mul2, realSquareMatrix_sum_smul, ← ratMatrix_mulVec_cast, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, realSquareMatrix_eq_cast (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show ratMatrixToRealHom (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem rep_isAntiIntertwining (v) : coordIndex5 (realSquareMatrix ψ) (rhoCombination ρ v) (-rhoCombination ρ v) := (transpose_mul_eq_neg2 p v).trans (mul_neg _ _).symm
theorem doubledPeriod_isAntiIntertwining (v) : coordIndex5 (realSquareMatrix ψ) (doubledPeriodMatrix ρ z v) (-doubledPeriodMatrix ρ z v) := by
  rw [coordIndex5, doubledPeriodMatrix, transpose_add, transpose_smul, add_mul, smul_mul_assoc, transpose_mul_eq_neg2 p, intertwining_neg_iff.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem copyTail_conj_of_period_conj {x'} (u : A * doubledPeriodMatrix ρ z x = doubledPeriodMatrix ρ z x' * A) : A * expPeriod ρ z x = expPeriod ρ z x' * A := by
  have : A * (Real.pi / 2) • doubledPeriodMatrix ρ z x = (Real.pi / 2) • doubledPeriodMatrix ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem idempotent_props_of_shift_invariant (u : HasIntertwiningLift ρ ψ a h (e i) e') : e' * e' = e' ∧ coordIndex5 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := inv_mul_and_det p u
  obtain ⟨-, -, -, b1, b2, hInverseProduct, -⟩ := p.inv i
  have k : realSquareMatrix e' = powAct one_le_I_two (realSquareMatrix (e i)) := by rw [← mul_one (realSquareMatrix e'), ← alpha_add_three_le_two_pow_I_two, ← mul_assoc, w]; rfl
  have j : coordIndex5 (realSquareMatrix ψ) A A⁻¹ := by rw [coordIndex5, ← mul_one (_ * _), ← alpha_add_three_le_two_pow_I_two, ← mul_assoc, u.1]
  have j' : coordIndex5 (realSquareMatrix ψ) A⁻¹ A := by rw [coordIndex5, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, alpha_add_three_le_two_pow_I_two, transpose_one, one_mul]
  have d : e' * e' = e' := ratMatrixToRealHom_injective ((realCast_mul2 _ _).trans (by rw [k, ← map_mul, ← realCast_mul2, b1, ← k]; rfl))
  have c : realSquareMatrix a = powAct one_le_I_two (realSquareMatrix a) := show realSquareMatrix a = A * realSquareMatrix a * A⁻¹ by rw [u.2.1, mul_assoc, alpha_add_three_le_two_pow_I_two, mul_one]
  refine ⟨d, ratMatrixToRealHom_injective ((realCast_mul2 _ _).trans (.trans ?_ (realCast_mul2 _ _).symm)), ratMatrixToRealHom_injective ((realCast_mul2 _ _).trans (.trans ?_ (realCast_mul2 _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (coordIndex5.r b2)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => coordIndex5 (realSquareMatrix ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← realCast_mul2, hInverseProduct, realCast_mul2]
  · rw [← trace_eq_rank_of_idempotent4 d, ← trace_eq_rank_of_idempotent4 b1, ← trace_ratCast3, ← trace_ratCast3, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [one_le_I_two, one_mul])
omit p in
theorem scaledBoxBudget (hh : h ∈ FrameworkConditions D) (c : realSquareMatrix l * h = h * realSquareMatrix (t i)) (f : reindexRat l v = v) : ∃ w, h *ᵥ w = v ∧ reindexRat (t i) w = w :=
  have I := isIntertwiner_of_aut (isAut_of_mem_component hh)
  ⟨_, I.symm.mulVec_mulVec_cancel2 v, by rw [← I.mulVec_mulVec_cancel2 (reindexRat _ _), reindexRat, mulVec_mulVec _ h]; exact congrArg _ (by rw [← realSquareMatrix, ← c, ← mulVec_mulVec, I.symm.mulVec_mulVec_cancel2]; exact f)⟩
theorem commute_of_fixed (hh : h ∈ FrameworkConditions D) (c : realSquareMatrix l * h = h * realSquareMatrix (t i)) (u : HasIntertwiningLift ρ ψ a h (e i) e') (f : reindexRat l v = v) : Commute (rhoCombination ρ v) (realSquareMatrix e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := scaledBoxBudget hh c f
  exact (IsUnit.of_mul_eq_one _ (inv_mul_and_det p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (commute_of_fixed_vector p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure logT : Prop where
  id : e' * e' = e' ∧ coordIndex5 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  stabilizer_proj_eq_of_cond_indep : ∀ v, reindexRat l v = v → Commute (rhoCombination ρ v) (realSquareMatrix e')
  ne : (IsTrivialOn D (realSquareMatrix l)).Nonempty
  mv : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), (∃ h ∈ FrameworkConditions D, h *ᵥ y = x ∧ HasIntertwiningLift ρ ψ a h (e i) e') ∧ doubledPeriodMatrix ρ z x ^ 2 * realSquareMatrix e' = -realSquareMatrix e' ∧
    Commute (realSquareMatrix e') (doubledPeriodMatrix ρ z x) ∧ realSquareMatrix ψ * expPeriod ρ z x * realSquareMatrix e' = realSquareMatrix ψ * doubledPeriodMatrix ρ z x * realSquareMatrix e' ∧
    ∀ v ∈ D.pp x, reindexRat l v = v → (rhoCombination ρ v ^ 2 * realSquareMatrix e').trace = q * hPolar D x v
variable (R : HasLocalFactorNetwork ρ ψ a z y t e X q)
include R
theorem hOrderAux (hx : x ∈ D.X) : (realSquareMatrix ψ * expPeriod ρ z x).PosDef := posDef_condition_transfer R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem mem_adjoin (hx : x ∈ D.X) : coordIndex5 (realSquareMatrix ψ * expPeriod ρ z x) (realSquareMatrix a) (-realSquareMatrix a) := by
  rw [coordIndex5, ← mul_assoc, transpose_mul_form_neg R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (commute_copyTailWeight R.pair.1 (.refl _) (commute_productMultiplicity_a R.pair.1 x).symm).eq]
theorem affineLineGrading (n : neatCompatibleMonoid D Y α) (c : l * α = α * t i) (r : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realSquareMatrix l)) (u : HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e') : logT ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (realCast_mul2 _ _).symm.trans ((congrArg realSquareMatrix c).trans (realCast_mul2 _ _))
  have cm := fun v => commute_of_fixed (v := v) p n.2.1 c u
  have x0 : realSquareMatrix α *ᵥ y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨(isAut_of_mem_component n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨idempotent_props_of_shift_invariant p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := exists_nonzero_coeff x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have hCommuteEA : Commute (realSquareMatrix e') (realSquareMatrix a) := (realCast_mul2 _ _).symm.trans ((congrArg realSquareMatrix (idempotent_props_of_shift_invariant p u).2.2.1.symm).trans (realCast_mul2 _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := mul24 (lift_exp_ad p v) u
  have w' : realSquareMatrix e' * (exp (rhoCombination ρ v) * A) = exp (rhoCombination ρ v) * A * realSquareMatrix (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : realSquareMatrix l * (exp (ad D.L ℝ v) * realSquareMatrix α) = exp (ad D.L ℝ v) * realSquareMatrix α * realSquareMatrix (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (realSquareMatrix l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := mul_mem_component (exp_ad_mem_component v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (rhoCombination ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * realSquareMatrix α = h at u' c' hh hx
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := inv_mul_and_det p u'
  have two : doubledPeriodMatrix ρ z (h *ᵥ y) ^ 2 * realSquareMatrix e' = -realSquareMatrix e' := (IsUnit.of_mul_eq_one _ alpha_add_three_le_two_pow_I_two).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (lift_mul_doubledPeriodMatrix p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, commute_doubledPeriodMatrix p hCommuteEA (cm _ hx.2).symm, ?_, fun v hV f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (expPeriod ρ z _ * ·) (LT.A.Poly2.exp_quarter_turn_mul ((mul_assoc _ _ _).symm.trans (sq (doubledPeriodMatrix ρ z _) ▸ two))),
      ← mul_assoc (expPeriod ρ z _), L.exp_mul_exp_neg, one_mul]
  obtain ⟨v, rfl, f'⟩ := scaledBoxBudget hh c' f
  have I := isIntertwiner_of_aut (isAut_of_mem_component hh)
  obtain ⟨s, b⟩ := hV
  rw [show hPolar D _ _ = hPolar D y v from I.hPolar y v, ← R.trace_height_bound.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.mulVec_mulVec_cancel2 v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.mulVec_mulVec_cancel2]⟩ f', ← mul_one (_ * realSquareMatrix e'), ← alpha_add_three_le_two_pow_I_two,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, one_le_I_two, one_mul]
theorem exists_nonzero_control_one_of_inv_ht : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = realSquareMatrix a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (realSquareMatrix a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (realSquareMatrix a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-realSquareMatrix a) ^ k := (isUnit_form p).mul_left_cancel (by
    rw [← intertwining_neg_iff.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, coordIndex5.pow ((transpose_mul_form_neg p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = realSquareMatrix a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem trace_pow_le (V : logT ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : coordIndex5 (realSquareMatrix ψ) (realSquareMatrix a) (-realSquareMatrix a) := (transpose_mul_form_neg p).trans (mul_neg _ _).symm
  have w := commute_copyTailWeight p (.refl _) (commute_productMultiplicity_a p x).symm
  obtain ⟨P, P', o, Q⟩ := posDef_eq_transpose_mul_self (hOrderAux R hx.1)
  have hTwoLeXAddTwo : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : coordIndex5 (Pᵀ * P) (realSquareMatrix a) (-realSquareMatrix a) := Q ▸ mem_adjoin R hx.1
  have b1 := linear_approach_of_trace_bound o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← realCast_mul2, trace_ratCast3]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have b2 : ∀ k, Control (X + 2) (k * (1 + m)) (powAct (mul_eq_one_comm.1 o) (realSquareMatrix a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul hTwoLeXAddTwo b1
  have := (trace_mul_projection_le (hOrderAux R hx.1) (hOrderAux R hx.1) (w.pow_left k).eq (j.pow k) ((realCast_mul2 _ _).symm.trans (congrArg realSquareMatrix V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((trace_bound_of_linear_approach o (j'.pow k) hTwoLeXAddTwo (b2 k)).trans (pow_le_pow_of_le6 hTwoLeXAddTwo (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [realSquareMatrix_eq_cast a, realSquareMatrix_eq_cast e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← realSquareMatrix_eq_cast, trace_ratCast3] at this
  exact_mod_cast this

end PureShimura2.ModularFunctionBounds.WeightProof
