/- Reading edition
Derives an energy decrement estimate for sum-product states and bounds the original
state's label symmetry error in terms of the square root of the decrement.
-/

module
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.PrimeCoordinates.T.TowerLineEvaluationAndHeightTransfer
import P.PrimeCoordinates.F.FiniteAveragingAndPrimeFactorBound
import P.PrimeCoordinates.S.SubconeProjectionAndCenteringBounds
import P.PrimeCoordinates.F.ForwardStepGridAndOrbitEstimates
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleGridAndOrbitInterpolation
public import P.PrimeCoordinates.S.ScaleRegimeBoxLiftConditions
public import P.PrimeCoordinates.S.ScaleRegimeLineAndBoxInterpolation
public import P.PrimeCoordinates.E.EnergyDecrementAcrossPrimes

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone ForwardStep
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.dist_proj_le_of_lift (a c : ℕ) (ha : 1 ≤ a)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : a + 1 ≤ ArithmeticCore.Scales.logT.al) (hBeLower2 : c + 1 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ((ArithmeticCore.Scales.invLogPow s) a) (s.lam ^ c) → dist G (stabilizerProj B.Y G) ≤ 3 * (ArithmeticCore.Scales.invLogPow s) a := by
  filter_upwards [ArithmeticCore.Scales.dist_le_reduced_dist_mostPrimes hA h₀ 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_integerLift_sizeParams n (le_trans (by norm_num) h₀),
    ArithmeticCore.Scales.eventually_exists_prime_power_approx,
    ArithmeticCore.Scales.eventually_goodPrimeCount_pos h₀,
    ArithmeticCore.Scales.eventually_invLambda_le_invLogPow 1 a (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_le_log 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hd eventually_sizeParams_of_large_radius hat hP invLambdaPow invLogPow ht hl hIndexJ hJ₁ 𝒮 j hj B G hG
  clear hAlBound2 hBeLower2
  have size : s.baseSizeBound n C₀ ≤ s.budget n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have hUniformY : Uniform2 B.Y := (uniform_pair_iff.1 (B.uniform_coordinate_pair (s.two_le_budget ..) (s.two_le_budget ..))).2.1
  have hBound := eventually_sizeParams_of_large_radius _ B.Y size hUniformY
  refine dist_proj_le_of_stabilizer_bound B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.G_equivariant j hj.le).eqv) hBound.1 g
  rw [show rename2 g (lift2 B.Y) = lift2 (rename2 g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have hInvLogLe : (ArithmeticCore.Scales.invLogPow s) a ≤ 1 / 4 := (invLogPow.2.1 ha).trans (by rw [ArithmeticCore.Scales.invLogPow, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.conj2 hG.lift).conj2 read).exists_of_lt_one (by linarith) hP
  obtain ⟨E, hE⟩ := hat hBound p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).pushforward ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.ArithmeticCore.Scales.eventually_exists_good_injective_sample2
    [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (r : ℕ) (z : Fin (s.floorJPower C₀ + 1) → A.M.F)
    (err : PrimeInDyadicInterval C₀ s.J → (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    (∀ i, IsDiscreteBounded (z i) (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (castSuccIndex ℚ ∘ σ) ∧
      norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
        (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤ 1 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) ∧
        ∀ v, castSuccIndex (algClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [ArithmeticCore.Scales.eventually_orbit_interpolation_bounds h₀,
    ArithmeticCore.Scales.eventually_le_lambda 11 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_goodPrimeCount_pos h₀,
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_exceptionRateNNReal l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (castSuccIndex ℚ : Fin (s.floorJPower C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have hGridVariance : 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ≤ 5 * s.invLambdaPow 12 :=
    calc 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 = 5 * (s.exceptionRateNNReal 16 * (r * s.exceptionRateNNReal 16)) := by ring
      _ ≤ 5 * (s.exceptionRateNNReal 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.invLambdaPow 12 := by rw [coe_exceptionRateNNReal l₀.le, exceptionRate_add_mul_pow l₀ 12 4]
  have hMass := (expected_sample_defect_le A.mass pos (fiber_bound_of_injective inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans hGridVariance
  have low : ∀ σ, -s.lam ^ 8 ≤ norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
      (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) +
      chartDegreeWeight A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ := fun σ => by
    have : (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)).trans
        (mul_le_mul (((hz i).2.norm_le_of_boundedBy A.mass).1.trans hr) (((sample_filtration_bounded A.mass σ _).norm_le_of_boundedBy A.mass).1.trans hr)
          (normOf_nonneg _) (by positivity))
    linarith [sample_correction_nonneg A.mass (ν := castSuccIndex ℚ) (ϑ := s.exceptionRateNNReal 16) (z := z) σ,
      sq_nonneg (norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0))]
  have mean : ∀ p : PrimeInDyadicInterval C₀ s.J, (𝔼 σ, (err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ)) ≤ 6 * s.invLambdaPow 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hExpectLe : (𝔼 σ : Fin (2 * r) → Fin (s.floorJPower C₀ + 1), badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ) ≤ _ :=
      expected_badSampleIndicator_le (fiber_bound_cast_succ (K := algClosureZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.invLambdaPow 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.invLambdaPow 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.invLambdaPow; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans hGridVariance, hExpectLe.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := ForMostGoodPrimes.exists_good_parameter _ (fun σ p => err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (badSampleIndicator_nonneg σ))) hMass (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (ForMostGoodPrimes.of_forall2 le_rfl mean)
  have t₁ : s.invLambdaPow 12 * s.lam ^ 11 = s.invLambdaPow 1 := exceptionRate_add_mul_pow l₀ 1 11
  have t₂ : s.invLambdaPow 1 * s.lam = 1 := by rw [Sc.invLambdaPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.invLambdaPow 12 ≤ s.invLambdaPow 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.invLambdaPow 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.invLambdaPow 12 + (5 * s.invLambdaPow 12 + s.lam ^ 8) / s.lam ^ 11) / s.invLambdaPow 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.invLambdaPow 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : ForMostGoodPrimes (s.invLambdaPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) ∧
      ∀ v, castSuccIndex (algClosureZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [badSampleIndicator_nonneg (ν := castSuccIndex (algClosureZMod p.1)) σ], good_sample_of_indicator_lt_one (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.exists_of_lt_one (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [sample_correction_nonneg A.mass (ν := castSuccIndex ℚ) (ϑ := s.exceptionRateNNReal 16) (z := z) σ]
omit hA in
private theorem _root_.ArithmeticCore.Scales.eventually_shift_increment_dist_le2 (a' : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hAlBound2 : 2 * a' + 3 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ς D' → ArithmeticCore.Scales.SumProductState d 𝒮 B y R D ε →
    ArithmeticCore.Scales.GridApproximation d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → norm2 y ≤ 2 * (ArithmeticCore.Scales.tOfScale s) * s.lam → (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PrimeInDyadicInterval C₀ s.J → (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2) ∧ ForMostGoodPrimes (ε + ς + s.invLambdaPow 16) fun p =>
        IsBoundedBy (u p) (R + 2 * s.lam * (ArithmeticCore.Scales.tOfScale s)) ∧
        TowerApproxBounds (𝒮 p).T j (ε * s.lam + (ArithmeticCore.Scales.invLogPow s) a' * s.lam) (orbitExtension B.X (stabilizerProj B.X (u p))) ∧
        ∀ σ, Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) →
          dist (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).pushforward (u p)) ≤ √(err p σ) + (ε * s.lam + upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * ς + 3 * s.invLambdaPow 16) + 1 := by
  classical
  filter_upwards [ArithmeticCore.Scales.eventually_box_interpolation_bound n h₀ a' (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_log 3 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hAlBound2
  obtain ⟨hRed, card, good⟩ := (hy.shadow.conj2 hG.lift).conj2 hz.red
  have one : ∀ p : PrimeInDyadicInterval C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ hRed →
        IsBoundedBy u (R + 2 * s.lam * (ArithmeticCore.Scales.tOfScale s)) ∧ TowerApproxBounds (𝒮 p).T j (ε * s.lam + (ArithmeticCore.Scales.invLogPow s) a' * s.lam) (orbitExtension B.X (stabilizerProj B.X u)) ∧
        ∀ σ, Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) →
          dist (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).pushforward u) ≤ √(err σ) + (ε * s.lam + upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * ς + 3 * s.invLambdaPow 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ hRed
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, hShadowDist⟩, lift⟩, red⟩ := good p hp
    have size : norm2 (yo B.X) ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 * s.lam := by
      have h₁ := norm_le_norm_add_dist ((𝒮 p).pushforward (yo B.X)) (A.reduceFiltration p.1 y)
      rw [((𝒮 p).pushforward_firstMoment_and_norm _).2, (reduce_firstMoment_and_norm p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (ArithmeticCore.Scales.tOfScale s) + ε) * s.lam ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * ς + 3 * s.invLambdaPow 16) r (A.reduceFiltration p.1 z₀) sh range size hz.low hr
      ((reduce_range_and_grid p.1).2 hz.discreteBounded) fun E hE => by
        have box := dist_box_le_add_dist (A.reduceFiltration p.1 y) (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 G) ((𝒮 p).pushforward (yo B.X))
          (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • (𝒮 p).pushforward ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_smul] at box
        rw [(𝒮 p).pushforward_add, (𝒮 p).pushforward_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, hRed, card, e₂⟩
private theorem _root_.ArithmeticCore.Scales.eventually_norm_sq_decrease2 (a c : ℕ) (ha : 1 ≤ a)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : a + 1 ≤ ArithmeticCore.Scales.logT.al) (hBeLower2 : c + 1 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ((ArithmeticCore.Scales.invLogPow s) a) (s.lam ^ c) →
    ArithmeticCore.Scales.SumProductState d 𝒮 B y R D ε → ArithmeticCore.Scales.GridApproximation d C₀ s y G R D' r z₀ → norm2 y ≤ 2 * (ArithmeticCore.Scales.tOfScale s) * s.lam → norm2 u ≤ s.lam ^ 4 →
    u.firstMoment = z₀.firstMoment → pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 u (stabilizerProj B.Y G) → dist y' (stabilizerProj B.X u.centerByFirstMoment) ≤ s.invLambdaPow 16 →
    Ψ ≤ norm2 z₀ ^ 2 - norm2 u ^ 2 + 2 → norm2 y' ^ 2 ≤ norm2 y ^ 2 - Ψ + 40 * (ArithmeticCore.Scales.invLogPow s) a * s.lam ^ 2 := by
  filter_upwards [ArithmeticCore.Scales.dist_proj_le_of_lift (n := n) hA h₀ a c ha (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_log 3 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 140 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 10 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_one_le_invLogPow_mul_lambda a (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s offCoordinateLift_of_bounded_lifts ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos hProjectionDist hΨ
  clear hAlBound2 hBeLower2
  have l₀ : 0 < s.lam := by linarith
  have ϱ := ArithmeticCore.Scales.upperScaleNN_le_two_mul l₀.le (by linarith)
  have t₁ : s.invLambdaPow 1 * s.lam = 1 := by rw [Sc.invLambdaPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.invLambdaPow 2 * s.lam = s.invLambdaPow 1 := by simpa using exceptionRate_add_mul_pow l₀ 1 1
  have t₃ : s.invLambdaPow 3 * s.lam = s.invLambdaPow 2 := by simpa using exceptionRate_add_mul_pow l₀ 2 1
  have t₄ : s.invLambdaPow 16 ≤ s.invLambdaPow 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.invLambdaPow 16 * s.lam ^ 4 ≤ s.invLambdaPow 1 := (exceptionRate_add_mul_pow l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAnti := anti.2.2.1 16
  have hRateLeTenth : 10 * s.invLambdaPow 1 ≤ 1 := by nlinarith
  have hScaleComparison : 3 * s.invLambdaPow 16 ≤ s.invLambdaPow 2 := by nlinarith
  have hNormLe : norm2 G ≤ (ArithmeticCore.Scales.tOfScale s) + 1 := (hG.rat.range.norm_le_of_boundedBy A.mass).1
  have total : norm2 y + upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * norm2 G + 1 ≤ 7 * (ArithmeticCore.Scales.tOfScale s) * s.lam := by
    have := mul_le_mul ϱ hNormLe (normOf_nonneg G) (by positivity)
    nlinarith
  have hMean := norm_proj_sq_le B (s.two_le_budget ..) (s.two_le_budget ..) hy.rat.mean hG.rat.mean hy.hDistLeInvLamSq (offCoordinateLift_of_bounded_lifts 𝒮 j hj B G hG)
    hG.off (hz.dist_le.trans hScaleComparison) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.invLambdaPow 2 * (7 * (ArithmeticCore.Scales.tOfScale s) * s.lam) ≤ 1 :=
    calc 20 * s.invLambdaPow 2 * (7 * (ArithmeticCore.Scales.tOfScale s) * s.lam) = s.invLambdaPow 2 * s.lam * (140 * (ArithmeticCore.Scales.tOfScale s) ^ 1) := by ring
      _ ≤ s.invLambdaPow 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) ^ 2 * (3 * (ArithmeticCore.Scales.invLogPow s) a) ^ 2 ≤ 36 * (ArithmeticCore.Scales.invLogPow s) a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) ^ 2 * (9 * (ArithmeticCore.Scales.invLogPow s) a * (ArithmeticCore.Scales.invLogPow s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (ArithmeticCore.Scales.invLogPow s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (ArithmeticCore.Scales.invLogPow s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (ArithmeticCore.Scales.invLogPow s) a * s.lam ^ 2 := by nlinarith
  have close : norm2 y' ≤ norm2 (stabilizerProj B.X u) + 3 * s.invLambdaPow 16 := by
    have h₁ := (dist_stabilizerProj_le B.X u.centerByFirstMoment u).trans_eq (dist_centered_eq_abs_first_moment u)
    rw [mean] at h₁
    linarith [norm_le_norm_add_dist y' (stabilizerProj B.X u.centerByFirstMoment), norm_le_norm_add_dist (stabilizerProj B.X u.centerByFirstMoment) (stabilizerProj B.X u), hz.mean]
  have short : norm2 (stabilizerProj B.X u) ≤ s.lam ^ 4 := (norm_proj_le (stabilizer_fixed_closed_subcone B.X).1 (stabilizer_fixed_closed_subcone B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (normOf_nonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAnti.le
  have e₆ : s.invLambdaPow 16 * s.invLambdaPow 16 ≤ s.invLambdaPow 1 * s.invLambdaPow 1 :=
    mul_self_le_mul_self hAnti.le (anti.2.2.2 (by norm_num))
  have e₇ : s.invLambdaPow 1 * (10 * s.invLambdaPow 1) ≤ s.invLambdaPow 1 * 1 := by gcongr
  linarith
theorem _root_.ArithmeticCore.Scales.exists_energy_decrement (a' : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : 2 * a' + 3 ≤ ArithmeticCore.Scales.logT.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ ArithmeticCore.Scales.logT.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F) (R D ε : ℝ), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ((ArithmeticCore.Scales.invLogPow s) a) (s.lam ^ c) → ArithmeticCore.Scales.SumProductState d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → norm2 y ≤ 2 * (ArithmeticCore.Scales.tOfScale s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ ArithmeticCore.Scales.SumProductState d 𝒮 B y' (R + 4 * s.lam * (ArithmeticCore.Scales.tOfScale s)) (D + s.lam ^ C') (ε + (ArithmeticCore.Scales.invLogPow s) a') ∧
      norm2 y' ^ 2 ≤ norm2 y ^ 2 - Ψ + (ArithmeticCore.Scales.invLogPow s) a' * s.lam ^ 2 ∧ ArithmeticCore.Scales.HasLabelSymmetry B y G ((ArithmeticCore.Scales.invLogPow s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hBeLower2 => ?_⟩
  obtain ⟨C₁, hC1Pos, label⟩ := ArithmeticCore.Scales.exists_grid_approximation2 hA h₀ c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hC2Pos, proj⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) hA h₀ 16 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    ArithmeticCore.Scales.eventually_shift_increment_dist_le2 (d := d) (n := n) h₀ a' (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_exists_good_injective_sample2 (A := A) h₀,
    ArithmeticCore.Scales.orbit_interpolation_degree_reduction hA h₀,
    ArithmeticCore.Scales.eventually_norm_sq_decrease2 (n := n) hA h₀ (a' + 1) c (by omega) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_orbit_interpolation_bounds h₀,
    ArithmeticCore.Scales.eventually_le_log 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 4 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 10 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 3 (C₁ + 42) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_log_power_absorption 40 0 a' (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invLambda_le_invLogPow 4 (a' + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))]
    with s label proj exists_shadow_approx nodes hNodeBounds drop sizes ht hl hl' hIndexJ hJ' anti invLogPow one invLambdaPow
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear hAlBound2 hBeLower2 hC1Pos hC2Pos
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have hLamMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_exceptionRateNNReal l₀.le]; exact anti.2.2.1 16
  have hRateLeTenth : ∀ k, 1 ≤ k → s.invLambdaPow k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.invLambdaPow, pow_one, one_div]; gcongr)
  have hLamBound := hRateLeTenth 16 (by norm_num)
  have lt : 20 ≤ s.lam * (ArithmeticCore.Scales.tOfScale s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at invLogPow hl
  have hAntiStep := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.exceptionRateNNReal 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (ArithmeticCore.Scales.tOfScale s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, hLamMono (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := exists_shadow_approx 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (action_preserves_bounds_and_grid _).2 hz.discreteBounded) e₀ e₁
  have c₁ := hLamMono (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := hLamMono (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := hNodeBounds r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.discreteBounded hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := orbit_interpolation_estimate (W := A.toEquivariantModel) (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).firstMoment = z₀.firstMoment := first_moment_sample_of_step_val_eq A.mass pos inj z₀ hz.discreteBounded (fun i a => A.hActDim _ _ _) 0
  have small : |(ξ 0).firstMoment| ≤ 2 * s.invLambdaPow 16 := mean ▸ hz.mean
  have range : IsBoundedBy (ξ 0) (r * s.exceptionRateNNReal 16) := sample_filtration_bounded A.mass σ 0
  obtain ⟨y', rat, hProjectionDist, lift⟩ := proj 𝒮 B.X (ξ 0).centerByFirstMoment _ _ uo ⟨_, coord_dependsOn_singleton _ _⟩ (IsRat.centerByFirstMoment hA fin range)
    (by linarith [hLamMono (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.floorJPower C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (castSuccIndex ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, hLamMono (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), hLamMono (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CompleteCATZeroSpace.dist_proj_le ((stabilizer_fixed_closed_subcone B.X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.X).2) y' (fixed_proj B.X _)).trans
      (hProjectionDist.trans (anti.2.2.2 (by norm_num)))
  ·
    have hUniformX : Uniform2 B.X := (uniform_pair_iff.1 (B.uniform_coordinate_pair (s.two_le_budget ..) (s.two_le_budget ..))).1
    refine (((shadow.conj2 good).conj2 red).conj2 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (orbit_extension_eqv_and_base hUniformX (fixed_proj B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabilizerProj B.X).mono (by linarith)
    have d₁ := (lipschitz_reduce p.1 (ξ 0).centerByFirstMoment (ξ 0)).trans_eq (dist_centered_eq_abs_first_moment _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have hSqrtErrLe : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hMulLe := mul_le_mul_of_nonneg_right (ArithmeticCore.Scales.upperScaleNN_le_two_mul l₀.le (by linarith)) hAntiStep.le
    have hInvMul := mul_le_mul_of_nonneg_right invLogPow l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hRateLeTenth 21 (by norm_num)]
  ·
    have product : pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 (ξ 0) (stabilizerProj B.Y G) :=
      gram_le_sample_of_step_gram_eq A.mass pos inj z₀ _ hz.discreteBounded (fun i a => by
        rw [indicator_step_smul, ← inner_smul_smul2 (B.g (i + 1)) (Filtration2.indicator2 (z₀.step a)), fixed_proj B.Y G _ (B.rename_invariant _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.norm_le_of_boundedBy A.mass).1.trans hr') mean product
      hProjectionDist (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right invLogPow (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.conj2 red).conj2 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have hEightLe : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, hLamMono (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := prime_orbit_displacement_le p.1 hEightLe (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.reduceFiltration p.1 z₀)]
    linarith [hRateLeTenth 21 (by norm_num)]
end AuxiliaryTheory.PrimeCoordinates
