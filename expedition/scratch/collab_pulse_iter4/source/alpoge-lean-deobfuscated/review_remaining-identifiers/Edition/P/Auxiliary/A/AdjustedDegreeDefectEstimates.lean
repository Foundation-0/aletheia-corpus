/- Reading edition
Proves integrability and basic properties of degree integrals of filtrations, additivity
and defect formulas for adjusted degrees, and a subadditivity bound for adjusted D on sums
of grid-bounded filtrations.
-/

module
public import P.Auxiliary.C.ConvolutionDefectGridSums
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.G.GaussianTailEntropyBounds
import P.Auxiliary.P.PrimeLogValuationSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem tsum_ite_neg_one_mul_eq_neg (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' pointPairs, (if pointPairs = ℓ then (-1 : ℝ) else 0) * X pointPairs = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem nonneg_radius (hy : GridBounded y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg ValuedLattice.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : ValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans A.mass
  rw [CompleteValuedLattice.val_bot, hm] at h
  exact one_ne_zero h

theorem integrable_deg_step (h : A.isFiniteBasic y) : Integrable fun a => d.deg (y.step a) :=
  Filtration2.integrable_step_of_finite_range h.1 (fun S => d.deg S) d.deg_bot d.deg_top
theorem D_nonneg (h : A.isFiniteBasic y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem D_zero : d.D 0 = 0 := by
  simp [D, Filtration2.zero_step, apply_ite d.deg, deg_top, deg_bot]
theorem D_boolIndicator {S : A.M.Sub Unit} : d.D (Filtration2.indicator2 S) = -d.deg S := by
  have : (fun a => d.deg ((Filtration2.indicator2 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [Filtration2.step_indicator, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, deg_top]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, deg_bot]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem D_modularAction (g : finiteRenamingGroup CoordSlot) (h : A.isFiniteBasic y) : d.D (A.toEquivariantModel.modularAction g y) = d.D y := by
  simp only [D, EquivariantModel.actOn_step, d.act g _ (h.2 _)]
theorem D_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).translate2 c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).translate2 c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, Filtration2.smul_step_of_ne_zero hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_dyadic_approx (h : A.isFiniteBasic y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.discretize δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := Filtration2.exists_shift_integral_le h.1 hδ (fun S => -d.deg S) (by simp [deg_bot]) (by simp [deg_top])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem D_truncate_le (h : A.isFiniteBasic y) (a : ℝ≥0) : d.D (y.truncate2 a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.integrable_deg_step h) (d.integrable_deg_step (h.truncate2 a)) fun b => ?_
  simp only [Filtration2.step_truncate]
  split_ifs <;> simp [deg_top, deg_bot, d.nonpos _ (h.2 b)]
theorem eventually_discretizationBound : ∀ᶠ C in atTop, d.DiscretizationBound C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gaussianFourthMoment) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toEquivariantModel.degree_norm_embed hx).2 ▸ normOf_nonneg _
  have hTruncatedStepCases : ∀ b, (((A.F x).discretize δ θ hδ).truncate2 a).step b = ⊤ ∨ (((A.F x).discretize δ θ hδ).truncate2 a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).discretize δ θ hδ).truncate2 a).step b = (A.F x).step b' := by
    intro b
    simp only [Filtration2.step_truncate, Filtration2.step_discretize]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.isFiniteBasic (((A.F x).discretize δ θ hδ).truncate2 a) := ⟨Filtration2.discretize_truncate_finite_range _ θ hδ a, fun b => by
    rcases hTruncatedStepCases b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [ArithmeticModel.generated_top, ArithmeticModel.generated_bot, ArithmeticModel.generated_of_mem ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).discretize δ θ hδ).truncate2 a) ≤
      ∫ b, (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.integrable_deg_step fin).neg ((integrable_inv_one_add_div_sq hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases hTruncatedStepCases b with e | e | ⟨b', hb, e⟩
    · rw [e, deg_top, neg_zero]
      exact hpos
    · rw [e, deg_bot, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toEquivariantModel.val_step_embed hx] at h1
      have h2 := binEntropy_gaussianTail_le_profile hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, integral_inv_one_add_div_sq hs] at hle
  rw [(A.toEquivariantModel.degree_norm_embed hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem box_estimate_of_components : ∀ᶠ C in atTop, d.BoxDefectLowerBound C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR compatibility_of_successive_data hFixedPair hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.integral_add_le_merge hδ hR compatibility_of_successive_data hFixedPair hy hz (fun S => d.deg S) d.deg_bot d.deg_top (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (log_prime_nonneg ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_left hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [boxDegreeDefect, D]
  linarith

include d in
theorem local_b_add_sub_defect_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).volume3 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.mapVector ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.integral_add_le_merge hδ (le_max_right R δ) compatibility_of_successive_data hFixedPair (hy.mono_radius (le_max_left R δ))
    (hz.mono_radius (le_max_left R δ)) (fun S => A.localHeight ℓ S n) (ArithmeticModel.localHeight_bot ℓ n) (ArithmeticModel.localHeight_top_of_volume_zero ℓ hn)
    (fun pointPairs => if pointPairs = ℓ then -1 else 0) (1 / Real.log 2) (fun pointPairs => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [tsum_ite_neg_one_mul_eq_neg, mul_zero, sub_zero] at key
    rw [ArithmeticModel.b_eq_integral_localHeight ℓ compatibility_of_successive_data.1 hn, ArithmeticModel.b_eq_integral_localHeight ℓ hFixedPair.1 hn,
      ArithmeticModel.b_eq_integral_localHeight ℓ (compatibility_of_successive_data.box hFixedPair).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log pointPairs := Real.log_le_log two_pos (by exact_mod_cast pointPairs.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [tsum_ite_neg_one_mul_eq_neg]
    linarith [ArithmeticModel.localHeight_sup_inf_lower ℓ d hS hS' n]
include d in
theorem reduce_dist_sq_and_inner_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (P : Nat.Primes) :
    dist (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) ^ 2 ≤ 8 * R * A.mapVector P y z ∧
      pairing2 (A.restrictValue P y) (A.restrictValue P z) ≤ pairing2 y z + 4 * R * A.mapVector P y z := by
  have hR := nonneg_radius hy
  have hl := mul_le_mul_of_nonneg_left (d.integral_abs_reduce_box_le hδ compatibility_of_successive_data hFixedPair hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := Filtration2.dist_sq_and_norm_sq_sub_le (ArithmeticModel.gridBounded_reduceFiltration P (GridBounded.box hδ hy hz)).bounded2
    (GridBounded.box hδ (ArithmeticModel.gridBounded_reduceFiltration P hy) (ArithmeticModel.gridBounded_reduceFiltration P hz)).bounded2
  have e1 := normOf_box_sq y z
  have e2 := normOf_box_sq (A.restrictValue P y) (A.restrictValue P z)
  rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at e2
  rw [ArithmeticModel.norm_reduce] at h2
  constructor <;> linarith

variable (ν : LocalPointData A) {S : A.M.Sub ι}
include d in
theorem localHeightDefect_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.Generated S) (n : A.X ℓ) :
    0 ≤ A.localHeightDefect ℓ t S n := by
  have hK : (A.pl ℓ).T.isIntegralSaturated (A.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥) := by
    rw [← ArithmeticModel.lift_kernel]
    exact (A.pure2 ℓ _).1
  have := (A.pl ℓ).T.heightAt_le_kernel_add (n := n.pt.1) t (A.pure2 ℓ S).1 hK (A.pure2 ℓ (ArithmeticModel.mapIntMatrix t S)).1
    (A.map_frobenius_lift2 ℓ t S) (ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable t S hS)) n.pt.2
  rw [← ArithmeticModel.lift_kernel] at this
  simp only [ArithmeticModel.localHeightDefect, ArithmeticModel.localHeight, ArithmeticModel.localDefect]
  linarith
theorem _root_.AuxiliaryTheory.ArithmeticModel.localHeightDefect_eq_zero_of_split [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.localHeightDefect ℓ t S n = 0 := by
  simp [ArithmeticModel.localHeightDefect, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ h, ArithmeticModel.kernel_eq_bot_of_left_inverse h, ArithmeticModel.localHeight_bot,
    ArithmeticModel.localHeight_map_of_left_inverse ℓ h]
theorem volume_eq_adjustedDegree_defects (t : Matrix κ ι ℤ) (hS : A.Generated S) :
    d.volume3 S t = d.adjustedDegree2 ν S - d.adjustedDegree2 ν (infKer t S) - d.adjustedDegree2 ν (ArithmeticModel.mapIntMatrix t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.localHeightDefect ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.localDefect ℓ.1 t S) := by
  have h2 := (ArithmeticModel.summable_log_mul_localDefect (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [volume3, adjustedDegree2, ArithmeticModel.tau2, ArithmeticModel.localHeightDefect, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem adjustedDegree_add_defects_le_volume (t : Matrix κ ι ℤ) (hS : A.Generated S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.adjustedDegree2 ν S - d.adjustedDegree2 ν (infKer t S) - d.adjustedDegree2 ν (ArithmeticModel.mapIntMatrix t S) + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ t S ≤
      d.volume3 S t := by
  have hsum := ArithmeticModel.summable_log_mul_localDefect (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (by rw [ArithmeticModel.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.localHeightDefect_nonneg ℓ t hS (ν.n ℓ)) (log_prime_nonneg ℓ)
  simp only [ArithmeticModel.localHeightDefect, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [adjustedDegree2, volume3, ArithmeticModel.tau2] at h1 ⊢
  linarith
theorem adjustedDegree_triv (S : A.M.Sub ι) : d.adjustedDegree2 (LocalPointData.triv A) S = d.deg S := by
  simp [adjustedDegree2, LocalPointData.triv]
theorem adjustedD_triv (y : A.M.F) : d.adjustedD (LocalPointData.triv A) y = d.D y := by
  simp [adjustedD, LocalPointData.triv]
theorem adjustedDegree_bot : d.adjustedDegree2 ν (⊥ : A.M.Sub ι) = 0 := by
  simp [adjustedDegree2, deg_bot, ArithmeticModel.localHeight_bot]
theorem adjustedDegree_top : d.adjustedDegree2 ν (⊤ : A.M.Sub ι) = 0 := by
  simp [adjustedDegree2, deg_top, ArithmeticModel.localHeight_top_of_volume_zero _ (ν.volume3 _)]
theorem volume_eq_add_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.Generated S) :
    d.volume3 S t = d.adjustedDegree2 ν S - d.adjustedDegree2 ν (ArithmeticModel.mapIntMatrix t S) := by
  simp [volume3, adjustedDegree2, ArithmeticModel.kernel_eq_bot_of_left_inverse h, deg_bot, ArithmeticModel.localHeight_map_of_left_inverse _ h, ArithmeticModel.tau2, ArithmeticModel.localDefect_eq_toReal,
    ArithmeticModel.extendedLocalDefect_of_left_inverse _ h]
theorem adjustedDegree_blockSum {S' : A.M.Sub κ} (hS : A.Generated S) (hS' : A.Generated S') :
    d.adjustedDegree2 ν (blockSum2 S S') = d.adjustedDegree2 ν S + d.adjustedDegree2 ν S' := by
  simp only [adjustedDegree2, d.blockSum S S' hS hS', ArithmeticModel.localHeight_directSum, mul_add, Finset.sum_add_distrib]
  ring
theorem adjustedDegree_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) :
    d.adjustedDegree2 ν (LocalModels.productSub U) = ∑ j, d.adjustedDegree2 ν (U j) := by
  simp only [adjustedDegree2, d.deg_sigmaTensor h, ArithmeticModel.localHeight_sigmaTensor, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem adjustedD_eq_neg_integral (h : A.isFiniteBasic y) : d.adjustedD ν y = -∫ a, d.adjustedDegree2 ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.localHeight ℓ (y.step a) (ν.n ℓ) :=
    Filtration2.integrable_step_of_finite_range h.1 (A.localHeight ℓ · (ν.n ℓ)) (ArithmeticModel.localHeight_bot ℓ _) (ArithmeticModel.localHeight_top_of_volume_zero ℓ (ν.volume3 ℓ))
  simp only [adjustedD, D, adjustedDegree2, ArithmeticModel.b_eq_integral_localHeight _ h.1 (ν.volume3 _)]
  rw [integral_add (d.integrable_deg_step h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem adjustedD_eq_neg_sum (h : A.isFiniteBasic y) {R : ℕ} (hy : LocalModels.IsIntegerStep y R) :
    d.adjustedD ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.adjustedDegree2 ν (y.step i) := by
  rw [d.adjustedD_eq_neg_integral ν h, (grid_bounded_one_iff_integer_step.2 hy).integral_eq_sum one_pos _ (d.adjustedDegree_bot ν) (d.adjustedDegree_top ν)
    (r := R) (by simp)]
  simp
theorem _root_.AuxiliaryTheory.ArithmeticModel.local_b_eq_sum_height (ℓ : Nat.Primes) {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).volume3 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.localHeight ℓ (y.step i) n := by
  have hm := grid_bounded_one_iff_integer_step.2 hy
  rw [ArithmeticModel.b_eq_integral_localHeight ℓ (hm.finite_range2 one_pos) hn,
    hm.integral_eq_sum one_pos (fun S => A.localHeight ℓ S n) (ArithmeticModel.localHeight_bot ℓ n) (ArithmeticModel.localHeight_top_of_volume_zero ℓ hn) (r := R) (by simp)]
  simp
theorem adjustedD_boxplus_le {C : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hR : δ ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z)
    (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    d.adjustedD ν (y ⊞₂ z) ≤ d.adjustedD ν y + d.adjustedD ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR compatibility_of_successive_data hFixedPair hy hz
  have hc := (d.summable_log_mul_map_vector hδ compatibility_of_successive_data hFixedPair hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (ArithmeticModel.map_vector_nonneg ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_b_add_sub_defect_le hδ compatibility_of_successive_data hFixedPair hy hz ℓ _ (ν.volume3 ℓ)) (log_prime_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [adjustedD, boxDegreeDefect] at hb ⊢
  linarith
theorem _root_.AuxiliaryTheory.ArithmeticModel.valuationPairing_eq_finite_sum {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.valuationPairingSum u y z = ∑ ℓ ∈ s, A.localValuationPairing ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [ArithmeticModel.localValuationPairing, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).center_properties z z).2.2.2.1, IndexSet.busemann_origin, mul_zero]
theorem _root_.AuxiliaryTheory.ArithmeticModel.abs_valuationPairing_le {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.valuationPairingSum u y z| ≤ Real.log |(u : ℝ)| * (norm2 z.center2 * norm2 y.center2) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasSum_log_mul_padicValInt u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.localValuationPairing ℓ u y z| ≤ f ℓ * (norm2 z.center2 * norm2 y.center2) := fun ℓ => by
    have hPadicValComparison := ((A.pl ℓ).center_properties z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).center_properties z z).2.2.2.1] at hPadicValComparison
    have hb := (A.pl ℓ).abs_busemann_le y ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [hPadicValComparison, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [ArithmeticModel.localValuationPairing, abs_mul, abs_of_nonneg (log_prime_nonneg ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_prime_nonneg ℓ)).trans_eq (by ring)
  rw [ArithmeticModel.valuationPairing_eq_finite_sum hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end DegreeTheory
end AuxiliaryTheory
