/- Reading edition
Constructs rational approximations to partition elements, sums, and averages, and controls
distance loss and generic fiber errors under reduction at most good primes.
-/

module
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
public import P.PrimeCoordinates.R.RationalFiltrationReductionEstimates
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeBoxLawApproximations
public import P.PrimeCoordinates.S.ScaleRegimeGaussianTruncation
public import P.PrimeCoordinates.R.RationalApproxUnderPrimeReduction

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ}
private theorem _root_.ArithmeticCore.Scales.eventually_invLambdaPow_bounds (k : ℝ) (c : ℕ)
    (hT : k ≤ ArithmeticCore.Scales.logT.T) :
    ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, 0 < s.invLambdaPow (c + 1) ∧ k * s.invLambdaPow (c + 1) ≤ s.invLambdaPow c ∧ s.invLambdaPow c ≤ 1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_lambda_power_absorption k 0 c hT,
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.invLambdaPow] using anti (Nat.zero_le c)⟩
private theorem _root_.ArithmeticCore.Scales.eventually_weighted_bound {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hBeLower2 : b + 2 * c + 1 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => s.lam ^ b * f p.1 ≤ s.invLambdaPow c ^ 2 := by
  filter_upwards [ArithmeticCore.Scales.eventually_J_pow_nine_le_primeCount h₀,
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (b + 2 * c) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s goodPrimeCount hc hb hIndexJ hl f h0 sum
  clear hBeLower2
  rw [one_mul] at hc hb
  have hJPos : 0 < s.J := by linarith
  have invLambdaPow : s.invLambdaPow c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (ForMostGoodPrimes.of_log_weighted_sum_bound f h0 (inv_pos.2 hJPos) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.invLambdaPow c * s.J⁻¹ * PrimeCoordinates.goodPrimeCount C₀ s.J := by rw [invLambdaPow]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.invLambdaPow c ^ 2 := by rw [invLambdaPow]; field
variable (hA : DegreeEstimates d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.ArithmeticCore.Scales.eventually_exists_rational_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 4 * c + 5 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → norm2 (A.F x) ^ 2 ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 →
    ∃ w, IsRat d w ((ArithmeticCore.Scales.tOfScale s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_dist_truncate_le_rate (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invLambdaPow_bounds 2 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_log 121 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (2 * C) 1 (ArithmeticCore.Scales.two_mul_le_T C) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hBeLower2
  have hn : norm2 (A.F x) ≤ (ArithmeticCore.Scales.tOfScale s) := (pow_le_pow_iff_left₀ (normOf_nonneg _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (ArithmeticCore.Scales.tOfScale s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hScaleBound : 10 * √(ArithmeticCore.Scales.tOfScale s) * norm2 (A.F x) ≤ a := by
    have root : 11 ≤ √(ArithmeticCore.Scales.tOfScale s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(ArithmeticCore.Scales.tOfScale s) * √(ArithmeticCore.Scales.tOfScale s) = (ArithmeticCore.Scales.tOfScale s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(ArithmeticCore.Scales.tOfScale s) * norm2 (A.F x) ≤ 10 * √(ArithmeticCore.Scales.tOfScale s) * (ArithmeticCore.Scales.tOfScale s) := by gcongr
      _ ≤ ((ArithmeticCore.Scales.tOfScale s) - 1) * (ArithmeticCore.Scales.tOfScale s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (gaussian_moments_of_adapted hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) hScaleBound
  obtain ⟨fin, height⟩ := hA.discretization x _ 0 δ₀ a hx
  have controlled_approx_of_same_point : dist (((A.F x).discretize _ 0 δ₀).truncate2 a) (A.F x) ≤ s.invLambdaPow c := by
    have hDistMulBound := (Filtration2.lipschitz_truncate a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := Filtration2.dist_discretize_le (θ := 0) δ₀ (A.F x)
    rw [mass_sub_eq_one A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at hDistMulBound
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate2 a) (A.F x) ((A.F x).truncate2 a)]
  obtain ⟨center2, mean⟩ := dist_center_le (mass_sub_eq_one A) (((A.F x).discretize _ 0 δ₀).truncate2 a) (A.toEquivariantModel.degree_norm_embed hx).1
  refine ⟨_, (IsRat.centerByFirstMoment hA fin (isBoundedBy_truncate a _)).mono (by linarith) (height.trans ?_), center2.trans controlled_approx_of_same_point⟩
  have := mul_le_mul_of_nonneg_left (show norm2 (A.F x) + s.invLambdaPow (c + 1) ≤ 2 * (ArithmeticCore.Scales.tOfScale s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.ArithmeticCore.Scales.exists_rat_approx_partitionElement (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 4 * c + 5 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {Γ : Type} (Z : SampleDomain → Γ), Loc Z → H Z ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 →
    ∃ w, IsRat d w ((ArithmeticCore.Scales.tOfScale s) ^ 2) (s.lam ^ C') ∧ dist w (partitionValue A.toEquivariantModel Z) ≤ s.invLambdaPow c) :=
  ⟨1, rfl, (ArithmeticCore.Scales.eventually_exists_rational_approx hA c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))).mono fun _ h _ _ hMem hH => h _ (partitionPath_isAdapted hMem) ((normFromZero_partitionElement_sq hMem).trans_le hH)⟩
theorem _root_.ArithmeticCore.Scales.exists_rat_approx_indexElement (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 4 * c + 5 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ I : Finset CoordSlot, H (restrictTo I) ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 →
    ∃ w, IsRat d w ((ArithmeticCore.Scales.tOfScale s) ^ 2) (s.lam ^ C') ∧ dist w (indexElement A.toEquivariantModel I) ≤ s.invLambdaPow c) :=
  ⟨1, rfl, (ArithmeticCore.Scales.eventually_exists_rational_approx hA c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))).mono fun _ h I hH => h _ (negStep_top_adapted I) ((indexElement_moments_and_norm_sq I).2.trans_le hH)⟩
include h₀
private theorem _root_.ArithmeticCore.Scales.eventually_reduce_box_close (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 3 * c + 4 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.invLambdaPow (c + 1) ∧ dist z' z ≤ 2 * s.invLambdaPow (c + 1) ∧ A.isFiniteBasic (y' ⊞₂ z') ∧
      IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * s.invLambdaPow (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      ForMostGoodPrimes (s.invLambdaPow (c + 1)) fun p : PrimeInDyadicInterval C₀ s.J =>
        dist (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') ≤ s.invLambdaPow (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') + s.invLambdaPow (c + 1) := by
  filter_upwards [ArithmeticCore.Scales.eventually_weighted_bound h₀ (c + 1) (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invLambdaPow_bounds 2 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda (8 * C) (ArithmeticCore.Scales.eight_mul_le_T C),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (3 * c + 2) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 3 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s primeDensityFilter ⟨δ₀, δ₁, δ₂⟩ hl hC hLamPowLeJ hIndexJ y z R R' B B' hy hz hR hR' hB hB'
  clear hBeLower2
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    exists_approximants_reduction_bounds (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have exponent_le_vanishing_bound : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.invLambdaPow (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.invLambdaPow, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hIndexJ.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (primeDensityFilter f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.invLambdaPow (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFiltration p.1 y') (y := A.reduceFiltration p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.ArithmeticCore.Scales.exists_rat_approx_add_reduction (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 3 * c + 4 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.invLambdaPow c ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z) ≤ s.invLambdaPow c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_reduce_box_close hA h₀ c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invLambdaPow_bounds 9 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hBeLower2
  obtain ⟨y', z', ny, nz, fin, range, height, primeDensityFilter⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have controlled_approx_of_same_point := dist_box_le_add_dist y' z' y z
  obtain ⟨center2, mean⟩ := dist_center_le (mass_sub_eq_one A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [Filtration2.firstMoment_box, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.centerByFirstMoment hA fin range).mono (by linarith) height, by linarith,
    primeDensityFilter.mono (by linarith) fun p hp => ?_⟩
  have shift := lipschitz_reduce p.1 (y' ⊞₂ z').centerByFirstMoment (y' ⊞₂ z')
  rw [Filtration2.centerByFirstMoment, Filtration2.dist_translate_self (mass_sub_eq_one A), abs_neg, ← Filtration2.centerByFirstMoment] at shift
  linarith [hp.1, lipschitz_reduce p.1 y' y, lipschitz_reduce p.1 z' z,
    dist_box_le_add_dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z),
    dist_triangle4 (A.reduceFiltration p.1 (y' ⊞₂ z').centerByFirstMoment) (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z')
      (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z)]
private theorem _root_.ArithmeticCore.Scales.exists_average_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 6 * c + 7 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (boxSum u N) ≤ N * s.invLambdaPow (2 * c + 1) ∧
      ForMostGoodPrimes (N * s.invLambdaPow (2 * c + 1)) fun p : PrimeInDyadicInterval C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) ≤ N * s.invLambdaPow (2 * c + 1)) := by
  obtain ⟨C', hScale40, box⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction hA h₀ (2 * c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    ArithmeticCore.Scales.eventually_le_lambda 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 3 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 C' (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s box hl hc hC hIndexJ u N R B hu hN hR hB
  clear hBeLower2 hScale40
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.zero_of_estimates hA, by simp [boxSum], .of_forall2 (by simp) fun p => ?_⟩
    simpa [boxSum] using normOf_eq_zero.1 ((reduce_firstMoment_and_norm (A := A) p.1 0).2.trans normOf_zero)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, controlled_approx_of_same_point, primeDensityFilter⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', hwPrimeSpec, hwPrimeApprox, hwPrimeBound⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [boxSum, Nat.cast_succ]
    refine ⟨w', hwPrimeSpec.mono (by linarith) (by linarith), ?_, (primeDensityFilter.conj2 hwPrimeBound).mono (by linarith) fun p hp => ?_⟩
    · have := dist_box_le_add_dist w (u N) (boxSum u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (boxSum u N ⊞₂ u N)]
    · have := dist_box_le_add_dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 (u N)) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) (A.reduceFiltration p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFiltration p.1 w') (A.reduceFiltration p.1 w ⊞₂ A.reduceFiltration p.1 (u N))
        (boxSum (fun i => A.reduceFiltration p.1 (u i)) N ⊞₂ A.reduceFiltration p.1 (u N))]
theorem _root_.ArithmeticCore.Scales.exists_rat_approx_boxAverage (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 6 * c + 7 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (boxAverage u N) ≤ s.invLambdaPow c ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => dist (A.reduceFiltration p.1 w) (boxAverage (fun i => A.reduceFiltration p.1 (u i)) N) ≤ s.invLambdaPow c) := by
  obtain ⟨C', hScale40, hCSpec⟩ := ArithmeticCore.Scales.exists_average_approx hA h₀ c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hCSpec,
    ArithmeticCore.Scales.eventually_lambda_power_absorption 1 c c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone] with s hCSpec small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hBeLower2 hScale40
  obtain ⟨w, rat, controlled_approx_of_same_point, primeDensityFilter⟩ := hCSpec u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.invLambdaPow (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.invLambdaPow c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (MetricCone.dist_smul_smul _ _ _).trans_le (mean _ controlled_approx_of_same_point), primeDensityFilter.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [ArithmeticModel.reduce_smul]
    exact (MetricCone.dist_smul_smul _ _ _).trans_le (mean _ hp)
theorem _root_.ArithmeticCore.Scales.dist_le_reduced_dist_mostPrimes (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 3 * c + 4 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => dist y z ≤ dist (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z) + s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_reduce_box_close hA h₀ c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invLambdaPow_bounds 9 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear hBeLower2
  obtain ⟨y', z', ny, nz, -, -, -, primeDensityFilter⟩ := pair y z R R B B hy hz hR hR hB hB
  refine primeDensityFilter.mono (by linarith) fun p hp => ?_
  linarith [hp.2, lipschitz_reduce p.1 y' y, lipschitz_reduce p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z)]
theorem _root_.ArithmeticCore.Scales.reduction_genericFiber_close (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 3 * c + 2 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k), (E.totalRadius : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.totalRadius) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => ∀ E' : LocalModels.Data2 (A.res p.1).M k, E.IsReduction p.1 E' →
      ∀ x : ℤ × ℤ, E'.IsAdapted (x.1, x.2) →
      dist (A.reduceFiltration p.1 (E.eval2 (intPairToRat x))) (E'.eval2 (x.1, x.2)) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_weighted_bound h₀ (c + 1) c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 4 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J C (3 * c) (ArithmeticCore.Scales.le_T C) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s primeDensityFilter hl hc hC hIndexJ ⟨_, _, pos, _⟩ k E hR hLogBound28 hD
  clear hBeLower2
  obtain ⟨reductionData, hReductionSpec, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have exponent_le_vanishing_bound : C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius) ≤ s.J ^ 4 :=
    calc C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius) ≤ C * E.totalRadius ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hIndexJ four_ne_zero)
  refine (primeDensityFilter reductionData hReductionSpec fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.totalRadius * (∑ v, d.D (E.z v) + C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius))
        ≤ 2 * E.totalRadius * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.totalRadius * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hIndexJ (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hReductionSpec _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end AuxiliaryTheory.PrimeCoordinates
