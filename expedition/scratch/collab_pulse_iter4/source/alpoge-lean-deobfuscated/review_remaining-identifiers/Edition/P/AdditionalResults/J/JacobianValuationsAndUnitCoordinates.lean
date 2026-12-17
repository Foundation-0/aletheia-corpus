/- Reading edition
Relates ordinary and logarithmic Jacobian determinants, constructs coordinates of
valuation one, and derives valuation comparisons for logarithmic forms and algebraic field
extensions.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.J.JacobianBoundsAtAllValuations
import P.AdditionalResults.L.LogJacobianTriangularFormula
set_option autoImplicit false

namespace PartialHomomorphisms.JacobianValuationComparisons
open MvPolynomial IntermediateField Set DerivationHeights.Frame2.J DerivationHeights.Val BoundContext UniformBounds2 UniformBounds2.ValuationDescent2
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m A : ℕ} {g : K}

theorem hundred_le_lam {ι : Type} [Fintype ι] (O : ValuationSubring K) {a : ι → K} (h : a ≠ 0) : ∃ l, a l ≠ 0 ∧ ∀ l', O.valuation (a l') ≤ O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (a l)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 (show a i ≠ 0 from hi)).trans_le (hl i)), hl⟩

section
variable {z u w : Fin n → K} {D : Fin n → Derivation k K K}

theorem coordinate_ne_zero_of_log_jacobian_ne_zero (h : logJacobianDet2 D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

theorem jacobian_eq_prod_mul_log_jacobian (h : ∀ j, u j ≠ 0) : map_log_jacobian_det D u = (∏ j, u j) * logJacobianDet2 D u := by
  rw [logJacobian_eq_transpose]
  exact LogJacobianValuations.jacobian_eq_prod_mul_log_jacobian h

theorem log_jacobian_val_eq_of_units {O : ValuationSubring K} (h : ∀ j, O.valuation (u j) = 1) : O.valuation (logJacobianDet2 D u) = O.valuation (map_log_jacobian_det D u) := by
  rw [jacobian_eq_prod_mul_log_jacobian fun j => (Valuation.pos_iff _).1 (one_pos.trans_eq (h j).symm), map_mul, map_prod, Finset.prod_eq_one fun j _ => h j, one_mul]

theorem exists_units_with_log_jacobian_val {O : ValuationSubring K} (h : ∀ j, u j ∈ O) (h0 : map_log_jacobian_det D u ≠ 0) :
    ∃ y : Fin n → K, logJacobianDet2 D y ≠ 0 ∧ (∀ j, O.valuation (y j) = 1) ∧ O.valuation (logJacobianDet2 D y) = O.valuation (map_log_jacobian_det D u) := by
  have : ∀ j, ∃ y, O.valuation y = 1 ∧ ∀ a, D a y = D a (u j) := fun j => by
    rcases ((O.valuation_le_one_iff _).2 (h j)).lt_or_eq with l | l
    · exact ⟨1 + u j, O.valuation.map_one_add_of_lt l, fun a => by simp⟩
    · exact ⟨u j, l, fun _ => rfl⟩
  choose y one_le_y hCoordEq30 using this
  have e : map_log_jacobian_det D y = map_log_jacobian_det D u := congrArg Matrix.det (Matrix.ext fun a b => hCoordEq30 b a)
  have t : O.valuation (logJacobianDet2 D y) = O.valuation (map_log_jacobian_det D u) := (log_jacobian_val_eq_of_units one_le_y).trans (congrArg _ e)
  exact ⟨y, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 h0).trans_eq t.symm), one_le_y, t⟩

theorem exists_integral_nonzero_jacobian (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) (O : ValuationSubring K) : ∃ u : Fin n → K, (∀ j, u j ∈ O) ∧ map_log_jacobian_det D u ≠ 0 := by
  have : ∀ j, ∃ y, y ∈ O ∧ ∃ c : K, c ≠ 0 ∧ ∀ a, D a y = c * D a (z j) := fun j => by
    rcases O.mem_or_inv_mem (z j) with h | h
    · exact ⟨z j, h, 1, one_ne_zero, fun a => (one_mul _).symm⟩
    · exact ⟨(z j)⁻¹, h, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (f.tb.1.ne_zero j))), fun a => by
        rw [Derivation.leibniz_inv, smul_eq_mul]⟩
  choose y isType_option c c0 e using this
  refine ⟨y, isType_option, ?_⟩
  have d : (Matrix.of fun a b => D a (y b)) = Matrix.diagonal c := Matrix.ext fun a b => by
    rw [Matrix.of_apply, e, f.dual, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [map_log_jacobian_det, d, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => c0 j

theorem exists_prime_valuation_of_not_integral (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) {V : ValuationSubring K} (relativeDimensionGain : IsDiscreteValuationRingOver k V) (w : Fin n → K) {y : K}
    (hy : 1 < V.valuation y) : HasLogJacobianValuationBound D V 1 (logJacobianDet2 D w) (V.valuation y) := by
  obtain h | ⟨u, i, coordWeight, un⟩ := hJacobianOrBasis k K f.fg _ z D f V relativeDimensionGain
  · exact (h _).mono hy.le
  by_cases w0 : logJacobianDet2 D w = 0
  · exact ⟨0, fun _ => zero_mem V, by rw [w0, map_zero]; exact zero_le⟩
  obtain ⟨-, hUSpec, -, -, j, -⟩ := hAdaptedBasisProps k K f.fg _ V u i coordWeight
  obtain ⟨E, d⟩ := (hDualDerivations k K f.fg _ u coordWeight.1).1.exists
  have c : map_log_jacobian_det D w = map_log_jacobian_det D u * map_log_jacobian_det E w := ((hDualDerivations k K f.fg _ u coordWeight.1).2 z D f).2 E d w
  have l : V.valuation (map_log_jacobian_det E w * u i) ≤ ∏ j, V.valuation (w j) := (j E d w).1
  have hValYPos : 0 < V.valuation y := one_pos.trans hy
  have t : 1 ≤ V.valuation y * V.valuation (u i) := by
    have s := un.2.2 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy)
    rw [map_inv₀] at s
    exact (mul_inv_cancel₀ hValYPos.ne').symm.trans_le (mul_le_mul' le_rfl s)
  rw [← map_prod, map_mul] at l
  refine ⟨u, hUSpec, le_of_mul_le_mul_left ?_ ((Valuation.pos_iff V.valuation).2 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => coordinate_ne_zero_of_log_jacobian_ne_zero w0 j))⟩
  calc V.valuation (∏ j, w j) * V.valuation (logJacobianDet2 D w) = V.valuation (map_log_jacobian_det D u) * V.valuation (map_log_jacobian_det E w) := by
        rw [← map_mul, ← jacobian_eq_prod_mul_log_jacobian (coordinate_ne_zero_of_log_jacobian_ne_zero w0), c, map_mul]
    _ ≤ V.valuation (map_log_jacobian_det D u) * V.valuation (map_log_jacobian_det E w) * (V.valuation y * V.valuation (u i)) := le_mul_of_one_le_right' t
    _ = V.valuation (map_log_jacobian_det E w) * V.valuation (u i) * (V.valuation y * V.valuation (map_log_jacobian_det D u) ^ 1) := by
        rw [pow_one]
        ac_rfl
    _ ≤ _ := mul_le_mul' l le_rfl

variable {ι α : Type} [Fintype ι] [Fintype α] {J : Set ι} {x : ι → K} {a : α → K} {j : ι}

omit [Fintype ι] in
theorem exists_larger_val_of_not_adapted {V : ValuationSubring K} (hj : j ∈ J) (o : ¬ IsAdapted J V.valuation x) : ∃ i, V.valuation (x j) < V.valuation (x i) := by
  by_contra! H
  exact o ⟨j, hj, H⟩

theorem tagged_index_div_of_log (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) (hL : Log2 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (l : α) :
    TaggedIndex D m (fun V => UniformBounds2.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V ^ (m + 1)) (g / a l) := by
  intro V relativeDimensionGain
  obtain ⟨l', w, hwMem14, h⟩ := hL V relativeDimensionGain.1 relativeDimensionGain.2
  replace h : V.valuation g ≤ V.valuation (a l' * logJacobianDet2 D w ^ m) := h
  have key : HasLogJacobianValuationBound D V 1 (logJacobianDet2 D w) (UniformBounds2.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V) := by
    by_cases o : IsAdapted J V.valuation x
    · refine ⟨w, fun i => (V.valuation_le_one_iff _).1 (hwMem14 o i).le, ?_⟩
      rw [pow_one, log_jacobian_val_eq_of_units (hwMem14 o)]
      exact le_mul_of_one_le_left' (one_le_height7 _ _)
    · obtain ⟨i, hi⟩ := exists_larger_val_of_not_adapted hj o
      refine (exists_prime_valuation_of_not_integral hDualDerivations hAdaptedBasisProps hJacobianOrBasis f relativeDimensionGain w (y := x i / x j) ?_).mono (valuation_le_inv_height (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inl i))
      rwa [map_div₀, one_lt_div₀ ((Valuation.pos_iff _).2 xj)]
  obtain ⟨u, hU, e⟩ := key
  refine ⟨u, hU, ?_⟩
  rw [pow_one] at e
  calc V.valuation (g / a l) = V.valuation g * V.valuation (a l)⁻¹ := by rw [div_eq_mul_inv, map_mul]
    _ ≤ V.valuation (a l' * logJacobianDet2 D w ^ m) * V.valuation (a l)⁻¹ := mul_le_mul' h le_rfl
    _ = V.valuation (a l' / a l) * V.valuation (logJacobianDet2 D w) ^ m := by
        rw [div_eq_mul_inv, map_mul, map_mul, map_pow, mul_right_comm]
    _ ≤ _ * (_ * V.valuation (map_log_jacobian_det D u)) ^ m :=
        mul_le_mul' (valuation_le_inv_height (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inr l')) (pow_le_pow_left' e m)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ']

omit [Fintype ι] [Fintype α] in
theorem exists_valuation_pow_mul_lt_of_log_jacobian_bound {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {M : Γ} {V : ValuationSubring K} (relativeDimensionGain : IsDiscreteValuationRingOver k V)
    (e : V.valuation.IsEquiv ν) (h : ∀ w : Fin n → K, ∃ t, ν (map_log_jacobian_det D w) = M * t ∧ t ≤ ν (∏ j, w j) ∧ ((∀ j, w j ∈ V) → t < 1))
    (hL : Log2 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (hStepAux5 : g ≠ 0) (m0 : 0 < m) (hAPos10 : 0 < A) :
    ∃ l i, ν (g ^ A * x j) < M ^ (m * A) * ν (a l ^ A * x i) := by
  obtain ⟨l, w, hwMem14, hw⟩ := hL V relativeDimensionGain.1 relativeDimensionGain.2
  replace hw : ν g ≤ ν (a l * logJacobianDet2 D w ^ m) := (e _ _).1 hw
  have nz : a l * logJacobianDet2 D w ^ m ≠ 0 := (Valuation.pos_iff ν).1 (((Valuation.pos_iff ν).2 hStepAux5).trans_le hw)
  have al : 0 < ν (a l) := (Valuation.pos_iff ν).2 (left_ne_zero_of_mul nz)
  have lw : logJacobianDet2 D w ≠ 0 := ne_zero_pow m0.ne' (right_ne_zero_of_mul nz)
  have hNuPos : 0 < ν (logJacobianDet2 D w) := (Valuation.pos_iff ν).2 lw
  obtain ⟨t, t1, t2, hTProp⟩ := h w
  rw [jacobian_eq_prod_mul_log_jacobian (coordinate_ne_zero_of_log_jacobian_ne_zero lw), map_mul] at t1
  have P0 : 0 < ν (∏ j, w j) := (Valuation.pos_iff ν).2 (Finset.prod_ne_zero_iff.2 fun j _ => coordinate_ne_zero_of_log_jacobian_ne_zero lw j)
  have le : ν (logJacobianDet2 D w) ≤ M := le_of_mul_le_mul_left (t1.trans_le ((mul_le_mul' le_rfl t2).trans_eq (mul_comm _ _))) P0
  obtain ⟨i, hi⟩ : ∃ i, ν (logJacobianDet2 D w) ^ (m * A) * ν (x j) < M ^ (m * A) * ν (x i) := by
    by_cases o : IsAdapted J V.valuation x
    · have p1 : ν (∏ j, w j) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => e.eq_one_iff_eq_one.1 (hwMem14 o j)
      rw [p1, one_mul] at t1
      have lt : ν (logJacobianDet2 D w) < M := t1.trans_lt (mul_lt_of_lt_one_right (hNuPos.trans_le le) (hTProp fun j => (V.valuation_le_one_iff _).1 (hwMem14 o j).le))
      exact ⟨j, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (mul_pos m0 hAPos10).ne') ((Valuation.pos_iff ν).2 xj)⟩
    · obtain ⟨i, hi⟩ := exists_larger_val_of_not_adapted hj o
      exact ⟨i, (mul_lt_mul_of_pos_left (e.lt_iff_lt.1 hi) (pow_pos hNuPos _)).trans_le (mul_le_mul' (pow_le_pow_left' le _) le_rfl)⟩
  refine ⟨l, i, ?_⟩
  calc ν (g ^ A * x j) = ν g ^ A * ν (x j) := by rw [map_mul, map_pow]
    _ ≤ ν (a l * logJacobianDet2 D w ^ m) ^ A * ν (x j) := mul_le_mul' (pow_le_pow_left' hw A) le_rfl
    _ = ν (a l) ^ A * (ν (logJacobianDet2 D w) ^ (m * A) * ν (x j)) := by rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
    _ < ν (a l) ^ A * (M ^ (m * A) * ν (x i)) := mul_lt_mul_of_pos_left hi (pow_pos al A)
    _ = _ := by rw [map_mul, map_pow, mul_left_comm]

end

theorem jacobian_factor_over_extension (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRingOver k V ∧ (∀ a b, V.valuation a ≤ V.valuation b ↔ U.valuation (algebraMap K L a) ≤ U.valuation (algebraMap K L b)) ∧
      ∀ w : Fin (n + 1) → K, ∃ t, U.valuation (algebraMap K L (map_log_jacobian_det D w)) = U.valuation (hLabel D' u) * t ∧
        t ≤ U.valuation (algebraMap K L (∏ j, w j)) ∧ ((∀ j, w j ∈ V) → t < 1) := by
  obtain ⟨R, hFinDim, huMem⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, huMem i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : FinitelyGeneratedExtension k R := fg_top_iff.2 (.comp k K R)
  have e := LogJacobianValuations.valuation_comap_is_equiv (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := LogJacobianValuations.indicator2 (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨relativeDimensionGain, -, -, -, j, -⟩ := hAdaptedBasisProps k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (hDualDerivations k R fg _ v tb).1.exists
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  refine ⟨(U.comap (algebraMap R L)).comap (algebraMap K R), ⟨GT.RationalFieldVanishing.isDiscreteValuationRing_of_uniformizer (K := K) _ relativeDimensionGain.1, fun c =>
      show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ relativeDimensionGain.2 c⟩,
    fun a b => (LogJacobianValuations.valuation_comap_is_equiv (algebraMap K R) (U.comap (algebraMap R L)) a b).trans (e (algebraMap K R a) (algebraMap K R b)),
    fun w => ⟨U.valuation (IsScalarTower.toAlgHom k R L (map_log_jacobian_det E (algebraMap K R ∘ w) * v 0)), ?_, ?_,
      fun hLtOne => e.lt_one_iff_lt_one.1 ((j E d _).2 hLtOne)⟩⟩
  · rw [(jacobian_algebraMap c w).symm.trans (jacobian_comp_eq_mul d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), LogJacobianValuations.jacobian_eq_prod_mul_log_jacobian (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  · have r : (∏ i, (U.comap (algebraMap R L)).valuation ((algebraMap K R ∘ w) i)) =
        (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ i, w i)) := by
      rw [map_prod, map_prod]
      rfl
    exact (e (map_log_jacobian_det E (algebraMap K R ∘ w) * v 0) (algebraMap K R (∏ i, w i))).1 ((j E d (algebraMap K R ∘ w)).1.trans_eq r)

end PartialHomomorphisms.JacobianValuationComparisons
