/- Reading edition
Bounds integral change of basis matrices, establishes invariance properties under
arithmetic actions, and combines these estimates with auxiliary counting hypotheses.
-/

import P.SpecialPoints.T.ThetaSetupBoundCalculus
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.H.HomogeneousPolynomialScaling
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.ArithmeticActionCounting
open Matrix PureShimura2 PureShimura2.L PureShimura2.Datum2 Filter
open ThetaChartSetup (quadratic_form_bound_antitone change_of_basis_bound_antitone counting_bound_mono counting_scale_mono exists_finset_bounded_matrices)
open Siegel2 (partitionEntropy intMatrixToReal2)
open AlgebraicHeight renaming scale2 → q

section
variable {n x : ℕ} {M N Y : SquareMatrix n ℤ} (l : n ≤ x)
include l
theorem det_eq_sum_vandermonde_div (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast AlgebraicHeight.val_prod_le_add ((Nat.factorial_le l).trans (AlgebraicHeight.factorial_le_tensorPow x)) (AlgebraicHeight.twice_pow_le (by omega) (by omega))
theorem zero_add_shift_eq_mixed_add_zero (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (ThetaChartSetup.val_prod_le_add u v i j).trans (Nat.cast_le.2 (AlgebraicHeight.val_prod_le_add (l.trans (AlgebraicHeight.scale_le_level_bound x)) (AlgebraicHeight.val_prod_le_add le_rfl le_rfl)))
theorem two_mul_add_one_pow_sq_le_comp : (2 * x + 1) ^ (n * n) ≤ q (q x) := AlgebraicHeight.twice_pow_le (by nlinarith [AlgebraicHeight.square_le_bound x]) ((AlgebraicHeight.val_prod_le_add l l).trans (by omega))
theorem on (i j) : |(1 : SquareMatrix n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem abs_entry_le_of_mul_eq (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine det_eq_sum_vandermonde_div l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := zero_add_shift_eq_mixed_add_zero (l.trans (AlgebraicHeight.ground_le_iterated_scale 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (AlgebraicHeight.ground_le_iterated_scale 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : Datum2} {γ : IntGL D.n}
theorem scaledBoxBudget (γ : IntGL D.n) (y) : act2 γ⁻¹ (act2 γ y) = y := by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
theorem inj (γ : IntGL D.n) : Function.Injective (act2 γ) := Function.LeftInverse.injective (scaledBoxBudget γ)
theorem small (sg : IntegralBasisChangeBound) {R : ℕ} {P y} (b : ScaleAtLeast65536 R) (n : D.n ≤ R) (p : CellAssignment R P) (a : IsAut2 D.L D.y₀ γ) (h : D.IntegralChangeOfBasis P (1 / R) y)
    (k : HasBoundedKillingFormReduction R (act2 γ y)) : CellAssignment (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := PureShimuraBounds2.F.LevelReduction.integralChangeOfBasis_smul a h
  have un : ∀ g : IntGL D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have hAbsDetEq : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := Setup6.standardProductBasis le_rfl
  have r2 : R ≤ A 2 R := Setup6.standardProductBasis le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (hAbsDetEq ▸ abs_ne_zero.2 d))
    (hAbsDetEq ▸ (det_eq_sum_vandermonde_div n s).trans (Nat.cast_le.2 (AlgebraicHeight.iterate_le_A_one_of_large (k := 2) b))) (quadratic_form_bound_antitone w c) (by
      have : intMatrixToReal2 P₀ = hgZero2 ℝ (γ * P) * intMatrixToReal2 U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using quadratic_form_bound_antitone w' c)
  rw [Setup6.A_comp_eq_add] at u
  have hHeightTrans := n.trans r2
  have i := abs_entry_le_of_mul_eq (Y := γ⁻¹.1) (hHeightTrans.trans (AlgebraicHeight.ground_le_iterated_scale 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (zero_add_shift_eq_mixed_add_zero hHeightTrans (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (AlgebraicHeight.ground_le_iterated_scale 2 _)))
  have hHeightBound := hHeightTrans.trans (AlgebraicHeight.ground_le_iterated_scale 6 _)
  exact fun r s => ⟨abs_entry_le_of_mul_eq hHeightBound γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on hHeightBound) i r s, (i r s).trans (Nat.cast_le.2 (AlgebraicHeight.ground_le_iterated_scale 4 _))⟩

theorem cancels_on_steps_conj (a : IsAut2 D.L D.y₀ γ) {v y} (h : D.PreservesPeriodFlag v y) : D.PreservesPeriodFlag (hgZero2 ℂ γ * v * hgZero2 ℂ γ⁻¹) (act2 γ y) := by
  have e : D.complexAdjoint (act2 γ y) = hgZero2 ℂ γ * D.complexAdjoint y * hgZero2 ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [permutationTags, act2, mulVec, dotProduct])).trans (ad_mul_vec_eq_conjugate a (permutationTags y))
  have m : ∀ x y, hgZero2 ℂ γ * x * hgZero2 ℂ γ⁻¹ * (hgZero2 ℂ γ * y * hgZero2 ℂ γ⁻¹) = hgZero2 ℂ γ * (x * y) * hgZero2 ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (hgZero2 ℂ γ⁻¹), (cast_integral_matrix_inv_products γ).2, one_mul]
  have o : ∀ x, 1 - hgZero2 ℂ γ * x * hgZero2 ℂ γ⁻¹ = hgZero2 ℂ γ * (1 - x) * hgZero2 ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (cast_integral_matrix_inv_products γ).1]
  have p : D.pm (act2 γ y) = hgZero2 ℂ γ * D.pm y * hgZero2 ℂ γ⁻¹ := by
    rw [Datum2.pm, Datum2.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.bracket2 (act2 γ y) = hgZero2 ℂ γ * D.bracket2 y * hgZero2 ℂ γ⁻¹ := by
    rw [Datum2.bracket2, Datum2.bracket2, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem arithmetic_action_preserves_curve (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (a : IsAut2 D.L D.y₀ γ) {y} (h : D.LocalModelGrowth y) : D.LocalModelGrowth fun t => act2 γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem growthRate (tb : Siegel2.HolomorphicTranscendenceDegreeRules) {n r : ℕ} (g g' : SquareMatrix n ℂ) {w : ℂ → SquareMatrix n ℂ} (h : Siegel2.IsHolomorphicAtIdentity (partitionEntropy w)) (k : Siegel2.HasTranscendenceDegreeAtMost r (partitionEntropy w)) :
    Siegel2.IsHolomorphicAtIdentity (partitionEntropy fun t => g * w t * g') ∧ Siegel2.HasTranscendenceDegreeAtMost r (partitionEntropy fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, partitionEntropy (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : Siegel2.IsHolomorphicAtIdentity (partitionEntropy fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, partitionEntropy (fun t => g * w t * g') t p = MvPolynomial.eval (partitionEntropy w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem withTensor {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem counting_bound_of_action_estimates (lv : PureShimura2.F.CanonicalHeights2) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (tb : Siegel2.HolomorphicTranscendenceDegreeRules) (sg : IntegralBasisChangeBound) : CountingBoundTransfer := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 hWCond T S v T1 hS hc
  classical
  have hCongruenceCond : ∀ {γ}, γ ∈ D.level2 M → IsAut2 D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have hActionMem : ∀ γ ∈ D.level2 M, ∀ y ∈ W, act2 γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := hWCond
    intro γ m y u
    have x : act2 γ y ∈ D.X := (hCongruenceCond m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, PureShimuraBounds2.B.Upper.eval_smul_of_homogeneous j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, hnLeA, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.IntegralChangeOfBasis P (1 / R) y → ∃ γ ∈ D.level2 M, 𝔉 (act2 γ y) ∧ CellAssignment a γ :=
    ⟨_, (Setup6.standardProductBasis n).trans (AlgebraicHeight.ground_le_iterated_scale 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((AlgebraicHeight.iterate_le_A_one_of_large (b.trans (Setup6.standardProductBasis le_rfl)) (by decide)).trans_eq Setup6.A_comp_eq_add),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (hCongruenceCond u.1) r u.2.2⟩⟩
  choose! γ g1 g2 hComp10 using k
  obtain ⟨G, hGCond, G2⟩ := exists_finset_bounded_matrices D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (AlgebraicHeight.twice_pow_le (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have hTNonneg := zero_le_one.trans T1
  obtain ⟨g, hgMem, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.level2 M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (hComp10 p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((withTensor ((AlgebraicHeight.val_prod_le_add ((G.card_filter_le _).trans (hGCond.trans (two_mul_add_one_pow_sq_le_comp hnLeA))) le_rfl).trans a3) K1 hTNonneg
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 hgMem
  rw [G2] at s
  have mp : ∀ u : SquareMatrix D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = hgZero2 ℂ g * u.map Int.cast * hgZero2 ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, hComparisonAux, y, w, ar, hw, hWitnessCond, hWitnessAux, r1, hComparisonBound⟩ := cn δ e W e0 hWCond _ ((S.filter (γ · = g)).image (act2 g))
    (fun z => g.1 * v (act2 g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [scaledBoxBudget, mp]
      refine ⟨hActionMem _ m z h1, o' ▸ g2 z h2, cancels_on_steps_conj (hCongruenceCond m) h3, fun i j => ?_⟩
      have := ThetaChartSetup.val_prod_le_add (ThetaChartSetup.val_prod_le_add (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor hTNonneg, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (AlgebraicHeight.val_prod_le_add (AlgebraicHeight.val_prod_le_add hnLeA le_rfl) (AlgebraicHeight.val_prod_le_add hnLeA le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le hTNonneg) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 hComparisonAux
  have r := growthRate tb (hgZero2 ℂ g⁻¹) (hgZero2 ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, arithmetic_action_preserves_curve ho (hCongruenceCond (inv_mem m)) ar, r.1, by rw [hWitnessCond, scaledBoxBudget], ?_, r.2,
    fun t o => ⟨hActionMem _ (inv_mem m) _ (hComparisonBound t o).1, cancels_on_steps_conj (hCongruenceCond (inv_mem m)) (hComparisonBound t o).2⟩⟩
  rw [hWitnessAux, scaledBoxBudget, mp, ← mul_assoc, ← mul_assoc, (cast_integral_matrix_inv_products g).2, one_mul, mul_assoc, (cast_integral_matrix_inv_products g⁻¹).1, mul_one]

theorem counting_consequence_of_index_bound (lv : PureShimura2.F.CanonicalHeights2) (idx : HasLocalProductExpansion.ComponentBoundsTransfer) : FinitenessFromComparisonInputs := fun hComparisonInput li ge a0 re hIndexInput D C M M0 hMCond => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 hMCond (C.base M M0 hMCond).1
  obtain ⟨c, PP, c0, r⟩ := PureShimuraBounds2.F.LevelReduction.exists_level_reduction_cover lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨hbCond, -⟩, hIndexBound, hReciprocalBound, hAllParamBounds2⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, CellAssignment b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le hReciprocalBound
  choose E e using fun P => hIndexInput D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (integerLogHeight (hxPolar F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, hAllParamBounds⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (hAllParamBounds P m) (sq_nonneg _)), k.2⟩,
      counting_bound_mono (hComparisonInput D M _ _ _ M0 hMCond (C.base M M0 hMCond).1 s ζ F b f hbCond hIndexBound P (hAllParamBounds2 P m)) (counting_scale_mono a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, change_of_basis_bound_antitone w ((one_div_le p c0).2 hReciprocalBound)⟩

end PureShimuraBounds2.HeightSizeComparisons.ArithmeticActionCounting
