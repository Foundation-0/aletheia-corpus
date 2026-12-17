/- Reading edition
Develops exponential growth bounds for functions on complex vectors, closes them under
sums, products and powers, and proves absolute summability and linearity of shifted
lattice theta series built from them.
-/

import P.AdditionalResults.T.ThetaSeriesFrameworkStatements
import P.Siegel.T.ThetaSeriesSummabilityLemmas
import P.Siegel.S.SymmetricMatrixLinearityAndNorms

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P.M
open Siegel2 Matrix Complex Filter Topology Siegel2.AnalyticUniformization.ThetaSummability Siegel2.AnalyticUniformization.SymCoords
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule thetaGradient thetaTerm7 ExpSeriesAnalyticity)
variable {g : ℕ}

abbrev ofRealVec (u : Fin g → ℝ) : sameValueAt g := fun i => u i
theorem norm_real_vector_cast_le (u : Fin g → ℝ) : ‖ofRealVec u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem exp_growth_of_bound {F : sameValueAt g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (ofRealVec u)‖ ≤ A * Real.exp (B * ‖u‖)) : HasExpGrowthOnReals F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem exists_exp_growth_constant {F : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (ofRealVec u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem norm_dotProduct_le2 (w : sameValueAt g) (u : Fin g → ℝ) : ‖ofRealVec u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (norm_dotProduct_le3 _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact norm_real_vector_cast_le u)
theorem exp_growth_const (z : ℂ) : HasExpGrowthOnReals fun _ : sameValueAt g => z := exp_growth_of_bound (norm_nonneg z) le_rfl fun u => by simp
theorem dotProduct_right (w : sameValueAt g) : HasExpGrowthOnReals fun u => u ⬝ᵥ w := exp_growth_of_bound (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (norm_dotProduct_le2 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem exp_growth_exp_of_le_dot {f : sameValueAt g → ℂ} (w : sameValueAt g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : HasExpGrowthOnReals fun u => exp (f u) :=
  exp_growth_of_bound (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (norm_dotProduct_le2 w u)))
theorem add3 {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : HasExpGrowthOnReals (F + F') := by
  obtain ⟨C, c, h⟩ := exists_exp_growth_constant h
  obtain ⟨C', c', h'⟩ := exists_exp_growth_constant h'
  refine exp_growth_of_bound (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem exp_growth_mul {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : HasExpGrowthOnReals (F * F') := by
  obtain ⟨C, c, h⟩ := exists_exp_growth_constant h
  obtain ⟨C', c', h'⟩ := exists_exp_growth_constant h'
  refine exp_growth_of_bound (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem pow4 {F : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (k : ℕ) : HasExpGrowthOnReals fun u => F u ^ k := by
  induction k with
  | zero => simpa using exp_growth_const 1
  | succ k ih => simp only [pow_succ]; exact exp_growth_mul ih h

theorem summable_exp_gaussian_shifted {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_pi_prod_of_summable (fun _ => (Real.exp_pos _).le) (summable_exp_neg_abs2 one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def quadraticExponentFunctional (u : sameValueAt g) : Point3 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [sym_add, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [sym_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem apply2 (u : sameValueAt g) (v : Point3 g) : quadraticExponentFunctional u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem norm_quadratic_form_le (u : Fin g → ℝ) : ‖quadraticExponentFunctional (ofRealVec u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [apply2, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ ofRealVec u‖ * ‖u‖ := norm_dotProduct_le2 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (norm_sym_mulVec_le _ _).trans (by gcongr; exact norm_real_vector_cast_le u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev shiftedLattice (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem lattice_theta_sum_eq (F : sameValueAt g → ℂ) (v : Point3 g) : scaleChain Λ a b F v =
    ∑' n, F (ofRealVec (shiftedLattice Λ a n)) * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b) * exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = ofRealVec (shiftedLattice Λ a n) := by funext j; simp [ofRealVec, shiftedLattice]
  simp only [this, ex, apply2, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem twistedKillingForm {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) : ∃ r > 0, Summable fun n =>
    ‖F (ofRealVec (shiftedLattice Λ a n)) * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b)‖ * Real.exp ((quadraticExponentFunctional (ofRealVec (shiftedLattice Λ a n)) v).re + r * ‖quadraticExponentFunctional (ofRealVec (shiftedLattice Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := exists_pos_lower_bound_posDef hWitness.2
  obtain ⟨C, c, hF⟩ := exists_exp_growth_constant hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_exp_gaussian_shifted hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : shiftedLattice Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (ofRealVec u ⬝ᵥ ofRealVec b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (quadraticExponentFunctional (ofRealVec u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [apply2]; simp [dotProduct, mulVec]
  have hScaledNormLe : m / (2 * (g ^ 2 + 1)) * ‖quadraticExponentFunctional (ofRealVec u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_quadratic_form_le u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem summable_norm_shifted_theta {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) : Summable fun n =>
    ‖F (ofRealVec (shiftedLattice Λ a n)) * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b) * exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := twistedKillingForm a b hΛ hF hWitness
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem scaleChain_linear (h0 : ExpSeriesAnalyticity) : HeatEquationFunctional (scaleChain Λ a b) where
  add F F' h h' v hWitness := by
    simp only [lattice_theta_sum_eq, Pi.add_apply, add_mul]
    exact (summable_norm_shifted_theta a b hΛ h hWitness).of_norm.tsum_add (summable_norm_shifted_theta a b hΛ h' hWitness).of_norm
  smul z F v := by simp only [lattice_theta_sum_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  hAnalytic2 F h v hWitness := by
    obtain ⟨r, hr, s⟩ := twistedKillingForm a b hΛ h hWitness
    rw [funext (lattice_theta_sum_eq Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  fderivEq F h v hWitness Δ := by
    obtain ⟨r, hr, s⟩ := twistedKillingForm a b hΛ h hWitness
    rw [funext (lattice_theta_sum_eq Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, lattice_theta_sum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [apply2 _ Δ]; ring
  gen w k v hWitness x := by
    let c := fun n => (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ w) ^ k * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b) * exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ w)
    obtain ⟨k1_2, k2⟩ := h0 ℂ _ c ℓ x 1 one_pos ((summable_norm_shifted_theta a b hΛ (exp_growth_mul (exp_growth_mul (pow4 (dotProduct_right w) k) (exp_growth_exp_of_le_dot (x • w) fun _ => le_rfl))
      (exp_growth_exp_of_le_dot (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) hWitness).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => scaleChain Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [lattice_theta_sum_eq]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine k1_2.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [lattice_theta_sum_eq, deriv, ← (k2 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem linear_functional_const_mul {μ : (sameValueAt g → ℂ) → Point3 g → ℂ} (f : HeatEquationFunctional μ) (z : ℂ) : HeatEquationFunctional fun F v => z * μ F v where
  add F F' h h' v hWitness := by rw [f.add F F' h h' v hWitness, mul_add]
  smul y F v := by rw [f.smul]; ring
  hAnalytic2 F h v hWitness := analyticAt_const.fun_mul (f.hAnalytic2 F h v hWitness)
  fderivEq F h v hWitness Δ := by
    rw [fderiv_const_mul (f.hAnalytic2 F h v hWitness).differentiableAt, ContinuousLinearMap.smul_apply, f.fderivEq F h v hWitness, smul_eq_mul]; ring
  gen w k v hWitness x := (f.gen w k v hWitness x).const_mul z

theorem shifted_theta_sum_eq (M : ℕ) (c : LayeredIndex g M) (F : sameValueAt g → ℂ) (v : Point3 g) : InputCodeIndex M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * thetaTerm7 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [InputCodeIndex, scaleChain, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, thetaTerm7, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuous_coord_function (i j : Fin g) : Continuous fun v : Point3 g => coordFunction v i j := by
  simp only [coordFunction, sym, of_apply]; split_ifs <;> fun_prop
theorem coord_function_linear_combination (i j : Fin g) (a b : ℝ) (x y : Point3 g) : coordFunction (a • x + b • y) i j = a * coordFunction x i j + b * coordFunction y i j := by
  simp only [coordFunction, sym, of_apply]; split_ifs <;> simp
theorem dotProduct_im_sym_eq_sum (v : Point3 g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * coordFunction v i j := by
  simp only [dotProduct, mulVec, map_apply, coordFunction, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem exp_growth_properties_hold (h0 : ExpSeriesAnalyticity) : ThetaAnalyticFoundations := by
  intro g
  have n0 : (0 : ℝ) < levelBoundConstant g := by unfold levelBoundConstant; positivity
  refine ⟨exp_growth_const, fun w => ⟨dotProduct_right w, exp_growth_exp_of_le_dot w fun _ => le_rfl⟩, fun F F' h h' => ⟨add3 h h', exp_growth_mul h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => scaleChain_linear a b h h0, fun M c v => ⟨linear_functional_const_mul (scaleChain_linear _ _ one_pos h0) _, ?_, fun j => shifted_theta_sum_eq M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨sym_isSymm2 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((sym_isSymm2 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuous_coord_function (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, coordFunction u i i * m i ^ 2 < levelBoundConstant g * ∑ i, ∑ j, m i * m j * coordFunction u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← dotProduct_im_sym_eq_sum]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => levelBoundConstant g * coordFunction u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |coordFunction u i j|)
        (g := fun u => levelBoundConstant g * coordFunction u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : Point3 g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k k1_2 k2 hPowEq19
    refine ⟨k1_2, k2, fun m hm => ?_, hPowEq19⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← dotProduct_im_sym_eq_sum, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (coordFunction u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, hScaledXBound, hXCubicBound, hDeltaBound⟩ y ⟨hOneLeY, y2, hYCubeAux, hTripleLeQuadruple⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (hOneLeY i); rw [coord_function_linear_combination]; linarith
    · have := k (hScaledXBound i j) (y2 i j); rw [coord_function_linear_combination, coord_function_linear_combination]; linarith [t (coordFunction x i j) (coordFunction y i j)]
    · have := k (hXCubicBound m hm) (hYCubeAux m hm)
      simp only [dotProduct_im_sym_eq_sum, coord_function_linear_combination, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (hDeltaBound p) (hTripleLeQuadruple p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [shifted_theta_sum_eq, thetaConstantAtLevel, exceptionRateNNReal]
    refine tsum_congr fun n => ?_
    simp only [thetaTerm7, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end GrowthBounds.P.M
