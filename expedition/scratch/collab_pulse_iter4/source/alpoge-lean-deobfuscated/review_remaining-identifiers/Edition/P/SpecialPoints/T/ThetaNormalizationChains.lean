/- Reading edition
Defines a five-part numeric chain condition and uses invariance of weighted theta norms
under congruence subgroups with upper and lower estimates to assemble the theta
normalization bound at the iterated scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.T.ThetaLowerBoundAndDependency
import P.PureShimura.T.ThetaSizeBoundsOnSiegelSets
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3
open PureShimura2 PureShimura2.Z Matrix
open EntrywiseAnalyticAt (blockMinGram)
open H (modularAction)
variable {F : ℕ → ℕ} {S : Scheme2} {D : Datum2} {C : D.ThetaFamilyData} {R a b c d e k : ℕ} {x y : Vec2 D.n ℝ}

def HasLocalProductExpansion (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem chainStep_of_tensorPow (h : 9 ≤ a) : HasLocalProductExpansion a (AlgebraicHeight.scale2^[2] a) := by
  have l1 : AlgebraicHeight.scale2 a ≤ AlgebraicHeight.scale2^[2] a := AlgebraicHeight.scale_le_level_bound _
  have haBound := AlgebraicHeight.square_le_bound a
  refine ⟨h, le_trans (le_trans (by nlinarith only) haBound) l1, le_trans ((pow_three a).ge.trans (AlgebraicHeight.twice_pow_le (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, AlgebraicHeight.twice_pow_le (x := AlgebraicHeight.scale2 a) (le_trans (le_trans (by nlinarith only) haBound)
      (Nat.le_add_right _ _)) ((AlgebraicHeight.scale_le_level_bound a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (AlgebraicHeight.twice_pow_le (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem HasLocalProductExpansion.up (h : HasLocalProductExpansion a b) (l : b ≤ c) : HasLocalProductExpansion a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem intStep (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D R) (j : ℕ) : HasLocalProductExpansion (F^[j] R) (F^[j + 1] R) :=
  have B := (bounded_datum_iterate g s j).1
  (chainStep_of_tensorPow (le_trans (by decide) B)).up ((AlgebraicHeight.iterate_le_A_one_of_large B).trans (A_iterate_le_iterate g R))
theorem cusp_of_orders_11223 (g : MonotoneWithAckermannLowerBound F) (gatherAt : PureShimuraBounds2.AdaptedPolynomialBasis F) (hBase51 : uniformLevelPointsInCusps F) : ThetaModularProducts (hxPolar F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (gatherAt D R s).1 y m; ⟨γ, p, hBase51 D _ b (bounded_datum_iterate g s 1) (iterate_le_of_scale_le (j := 2) g l) _ q⟩
theorem lowerBound_scale (g : MonotoneWithAckermannLowerBound F) (hBase51 : uniformLevelPointsInCusps F) (cn : scaleFactor5 F) : uniformLevelPointsNormBound (hxPolar F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := hBase51 D R _ s le_rfl y m
  have := (cn D _ b (bounded_datum_iterate g s 1) (iterate_le_of_scale_le (j := 2) g l) a q).sys _ (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms p (Lower.mem_domain_of_mem_profile r)) γ⁻¹
    (Lower.isAut_unipotent_real (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at this
  exact this r
theorem upper_of_chainStep (h : HasLocalProductExpansion a b) (up : ThetaNormCuspDecay a C) : ReductionFromThetaNorm b C := fun y m Y hY e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem zero_add_shift_eq_mixed_add_zero (g : MonotoneWithAckermannLowerBound F) (up : DimensionUltraproduct F S) : growthProp (hxPolar F) S := fun D R _ s l => upper_of_chainStep ((intStep g s 1).up (iterate_le_of_scale_le g l)) (up D R _ s le_rfl)
theorem lower_of_chain (hRLeA : R ≤ a) (h1 : HasLocalProductExpansion a c) (h2 : HasLocalProductExpansion d e) (ad : a ≤ d) (h3 : HasLocalProductExpansion e k) (h4 : HasLocalProductExpansion k b) (up : ThetaNormCuspDecay a C) (lo : ThetaNormLowerBound a C) (cn : CuspDataEstimates D c d) :
    ThetaNormPowerComparison R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨witness, k1_2, -, -, hTail⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (boundedCoordinates_mono q (by omega))).center2
  refine ⟨α * castMap2 γ, Lattice5.chartData_mul_arithAut ⟨i.1, fun j j' => let ⟨_, z, _, z', thirdVec⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.EqualityExpansion.den z z' thirdVec)⟩
    (Lower.isAut_unipotent_real p), t.trans ?_⟩
  rw [Lattice5.actOn_intCast_eq_arithmeticAction]
  have hAMulExpLeB : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 witness))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast hTail)
  refine le_trans ?_ (mul_le_mul hAMulExpLeB (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (Lower.mem_domain_of_mem_profile r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖act2 γ y‖ / c) ≤ ‖act2 γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans hRLeA)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖modularAction D α (act2 γ y)‖))
  linarith
theorem dependsOn (g : MonotoneWithAckermannLowerBound F) (up : DimensionUltraproduct F S) (lo : unitCombination F S) (cn : scaleFactor5 F) : PowerGrowthBound (hxPolar F) S := fun D R _ s l =>
  lower_of_chain (J.ground_iterate_mono_count g zero_le_one R) (intStep g s 1) (intStep g s 3) (J.ground_iterate_mono_count g (by omega) R) (intStep g s 4) ((intStep g s 5).up (iterate_le_of_scale_le g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance)
include cn
theorem weighted_norm_le (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem weighted_norm_invariant (f : ∀ i, D.IsAutomorphicForm 3 k (C.θ 3 · i)) {γ : IntGL D.n} (p : γ ∈ D.level2 3) (m : y ∈ D.X) :
    ‖C.θ 3 (act2 γ y)‖ ^ 2 * blockMinGram D (act2 γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k := by
  rw [show C.θ 3 (act2 γ y) = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (Lower.isAut_unipotent_real p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem normalization_of_chain (hRLeA : R ≤ a) (h1 : HasLocalProductExpansion a c) (h2 : HasLocalProductExpansion c d) (h3 : HasLocalProductExpansion d b) (up : ThetaNormCuspDecay a C) (nu : ThetaNormTwoSided a C) : ThetaWeightedProductBound R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, finiteness_branch_of_auxiliary_results, -⟩ := h2
  have m' := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (Lower.isAut_unipotent_real p) m
  refine ⟨γ, p, ?_⟩
  rw [← weighted_norm_invariant cn f p m]
  have hStepAux5 : 0 ≤ blockMinGram D (act2 γ y) := norm_nonneg _
  have v1 := (weighted_norm_le (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (growth_mul_le le_rfl)))
  generalize act2 γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * blockMinGram D z ^ k) ≤ bracket2 (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (linear_le_growth one_le_two) growth_pos.le).trans (growth_mul_le le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [one_le_growth (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((growth_pow_le (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans finiteness_branch_of_auxiliary_results) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem normalization_scale (g : MonotoneWithAckermannLowerBound F) (up : DimensionUltraproduct F S) (nu : FrameDeterminantBounds F S) : ThetaDecayBeatsPolynomial (hxPolar F) S := fun D R _ s l =>
  normalization_of_chain cn (J.ground_iterate_mono_count g zero_le_one R) (intStep g s 1) (intStep g s 2) ((intStep g s 3).up (iterate_le_of_scale_le g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem theta_norm_sq_comparison (bs : scaleFactor5.ExpansionTermIndex 3 k (C.θ 3)) (haAux7 : k ≤ a) (h1 : HasLocalProductExpansion a c) (h2 : HasLocalProductExpansion c d) (h3 : HasLocalProductExpansion d e) (isFormula_set_eq : AutomorphicTranslateBound D a c) (hk : ThetaWeightedInvariance c d C)
    (co : CoordinateGrowthBounds D c) (m : x ∈ boundedLocus D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * blockMinGram D x ^ k) * bracket2 c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, finiteness_branch_of_auxiliary_results, -⟩ := h2
  have hStepAux5 : ∀ x, 0 ≤ blockMinGram D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * blockMinGram D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (hStepAux5 x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) growth_pos.le)).2 fun i =>
    isFormula_set_eq k haAux7 _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖modularAction D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have hScaleEq22 := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (growth_le_of_norm_le v3 finiteness_branch_of_auxiliary_results) (hStepAux5 _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) hScaleEq22).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem hNuNonneg {r : ℕ → ℕ} (h : ∀ j, HasLocalProductExpansion (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : IsPlaneNorm C 3 (r 1)) (hk : ∀ j, ThetaWeightedInvariance (r j) (r (j + 1)) C)
    (isFormula_set_eq : AutomorphicTranslateBound D (r 5) (r 6)) (hBase51 : CuspCovering D (r 1)) (c1 : ∀ j, CuspDataEstimates D (r j) (r (j + 1))) (co : CoordinateGrowthBounds D (r 6)) (hyPos : ‖D.y₀‖ ≤ r 5) :
    ThetaNormTwoSided b C := fun y m => by
  obtain ⟨k, k1_2, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have hR1LeR2 : 4 * r 1 + 4 ≤ r 2 := o 1
  have hR2LeR3 : 4 * r 2 + 4 ≤ r 3 := o 2
  have hR3LeR4 : 4 * r 3 + 4 ≤ r 4 := o 3
  have hR4LeR5 : 4 * r 4 + 4 ≤ r 5 := o 4
  have hR5LeR6 : 4 * r 5 + 4 ≤ r 6 := o 5
  have hR6LeR7 : 4 * r 6 + 4 ≤ r 7 := o 6
  have hR7LeR8 : 4 * r 7 + 4 ≤ r 8 := o 7
  have hR8LeR9 : 4 * r 8 + 4 ≤ r 9 := o 8
  have one_le_gamma_one : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ boundedLocus D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => theta_norm_sq_comparison bs (by omega) (h 5) (h 6) (h 7) isFormula_set_eq (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * blockMinGram D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ EntrywiseAnalyticAt.P.base_point_mem_domain
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ growth_pos.le (growth_le_of_norm_le (b := r 8)
        (hyPos.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := hBase51 y m
      obtain ⟨α, i, z⟩ := (c1 3 u (boundedCoordinates_mono t (by omega))).center2
      have v1 : ‖act2 γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (Lower.isAut_unipotent_real p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast hR4LeR5) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖modularAction D α (act2 γ y)‖ ≤ r 4 + _ := z _ v
      have hScaleEq22 : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (modularAction D α (act2 γ y)) (i.1.2.2.2 _ (Lower.mem_domain_of_mem_profile v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← weighted_norm_invariant cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (Lower.mem_domain_of_mem_profile v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, hyPos⟩ y m).trans ?_) (mul_pos growth_pos growth_pos).le) (growth_mul_le (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((weighted_norm_le cn EntrywiseAnalyticAt.P.base_point_mem_domain).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((natCast_le_growth (by omega)).trans (le_self_pow₀ one_le_growth two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, hTwoPowLe, hLtTwoPowSucc⟩ := exists_nat_pow_near (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ bracket2 (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (hTwoPowLe.trans (le_mul_of_one_le_left (zero_le_one.trans (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (hLtTwoPowSucc.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (natCast_le_growth (y := y) (by omega))
      (mul_le_mul v1 (weighted_norm_le cn m) (w y) growth_pos.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) growth_pos.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg growth_pos.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((growth_mul_le (by omega)).trans (le_self_pow₀ one_le_growth two_ne_zero)) (sq_nonneg _)
theorem nu2 (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (hk : ProjectiveHeightLaws F S) (isFormula_set_eq : boundedPointVanishingCriterion F) (hBase51 : ThetaModularProducts F) (c1 : scaleFactor5 F) (co : ProjectiveThetaImageInvariance F) (sz : QuadraticFormGrowthAtPeriodPoints F) : FrameDeterminantBounds (hxPolar F) S :=
  fun D R _ s l => hNuNonneg cn (r := fun j => F^[j] R) (intStep g s) (iterate_le_of_scale_le g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => forAllPeriodPoints.at hk g s j (j + 1)) (isFormula_set_eq.at g s 5 6) (hBase51 D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3
