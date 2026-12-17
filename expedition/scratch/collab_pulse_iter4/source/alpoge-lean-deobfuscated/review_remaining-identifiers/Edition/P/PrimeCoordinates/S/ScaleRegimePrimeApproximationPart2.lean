/- Reading edition
Defines approximation over most primes in a scale regime and proves stability under
renaming, small input changes, radius reduction, and rational approximation of
projections.
-/

module
public import P.PrimeCoordinates.E.EntropyBoundsAndBoxCutApproximationPart2
import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling
import P.PrimeCoordinates.R.RationalLiftsForThreePointInterpolationPart2
import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
import P.Auxiliary.D.DimensionPreservingHomTransfer
import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleSubgroupProjectionApproximationPart2
public import P.PrimeCoordinates.S.ScaleIndexedCutApproximationPart2
public import P.PrimeCoordinates.G.GoodApproximationUnderPrimeFamiliesPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.ArithmeticCore.Scales.StructuralData (A : ArithmeticModel) (n C₀ : ℕ) (s : Sc) := ∀ p : PowerOfTwoConstraints C₀ s.J, ImportedHeightTransferSite (p := p.1) (A.res p.1) n s.lam (ArithmeticCore.Scales.etaOfScale s)
def _root_.ArithmeticCore.Scales.GoodApprox {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PowerOfTwoConstraints C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : SampleDomain → ℤ) : Prop :=
  ForMostGoodPrimes ς fun p => ∀ E, PrimePowerApproximation s E V → dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {lam η : ℝ} (S : ImportedHeightTransferSite target3 n lam η)
end Inc
namespace GoodApprox
variable {s : Sc} {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PowerOfTwoConstraints C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : SampleDomain → ℤ}
theorem _root_.ArithmeticCore.Scales.GoodApprox.mono (h : ArithmeticCore.Scales.GoodApprox 𝒮 ς e y x V) {largerSigma e' : ℝ} (hSigmaLe : ς ≤ largerSigma) (he : e ≤ e') : ArithmeticCore.Scales.GoodApprox 𝒮 largerSigma e' y x V :=
  ForMostGoodPrimes.mono h hSigmaLe fun _ H E hE => (H E hE).trans he
theorem _root_.ArithmeticCore.Scales.GoodApprox.g (h : ArithmeticCore.Scales.GoodApprox 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : RenamingGroup) :
    ArithmeticCore.Scales.GoodApprox 𝒮 ς e (g • y) x (rename2 g V) := ForMostGoodPrimes.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : SampleDomain → Γ), rename2 g⁻¹ (rename2 g Z) = Z ∧ rename2 g (rename2 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.rename2 (hV.rename2 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, ImportedHeightTransferSite.pushforward_group_smul, reduce_smul_action, _root_.dist_smul]
  exact H _ hat
end GoodApprox
private theorem _root_.ArithmeticCore.Scales.eventually_log_card_prime_pow_le (n C₀ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (n * (C₀ + 1)) 1 (ArithmeticCore.Scales.n_mul_succ_le_T n C₀) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hScaleCondition2 hl ⟨ht, _, hIndexJ⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (ArithmeticCore.Scales.constT s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left hScaleCondition2 (by positivity))
    _ = n * (C₀ + 1) * (ArithmeticCore.Scales.constT s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hIndexJ
set_option linter.unusedVariables false in
theorem _root_.ArithmeticCore.Scales.eventually_approx_of_small_change (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hBeLower2 : 4 * c + 5 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : SampleDomain → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → SizeParams s n C₀ V' →
    prob (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → ArithmeticCore.Scales.GoodApprox 𝒮 ς e y x V → ArithmeticCore.Scales.GoodApprox 𝒮 ς (e + s.invLambdaPow c) y x V' := by
  filter_upwards [ArithmeticCore.Scales.eventually_entropy_error_le (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_log_card_prime_pow_le n C₀,
    ArithmeticCore.Scales.eventually_le_J 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s conditionalEntropy_le_error_bound card hIndexJ hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx eventually_sizeParams_of_large_radius hVPrime2 h
  clear hBeLower2
  refine ForMostGoodPrimes.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, hBaseEvent, controlled_approx_of_same_point⟩ := eventually_sizeParams_of_large_radius.2 p
  have hInvJNonneg : 0 ≤ s.J⁻¹ := by positivity
  have hInvJLeQuarter : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : PrimePowerApproximation s E₀ V := by
    refine ⟨hBaseEvent, (TowerApproximation.event_measure_le_add_of_imp_or controlled_approx_of_same_point hVPrime2 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, project2, project2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 4)]
  have hMismatchLe : prob (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (TowerApproximation.event_measure_le_add_of_imp_or controlled_approx_of_same_point hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 4), mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 3),
        pow_nonneg hInvJNonneg 3]
  have cellsFromWires : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hInvJNonneg hInvJLeQuarter 3).trans (by norm_num)
  have le : ApproxLe 0 (x p) fun E => (1 : ℝ≥0) • partitionValue (𝒮 p).W E := by simpa only [one_smul] using app_le_app_iff.1 (hx p).2
  have move := dist_le_of_close_partitions (hx p).1 le hBaseEvent hE.1 hMismatchLe cellsFromWires
  have hSuccBound := (conditionalEntropy_le_error_bound _ _ (pow_nonneg hInvJNonneg 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [ImportedHeightTransferSite.dist_pushforward]
  refine move.trans (le_trans ?_ hSuccBound)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.eventually_approx_bounded_radius (c : ℕ)
    (hBeLower2 : 4 * c + 5 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : SampleDomain → ℤ),
    (∀ p E, Uniform2 E → HasGaussianMoments (x p E) ∧ norm2 (x p E) ≤ 1 ∧ (x p E).mean2 = 0) → SizeParams s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → ArithmeticCore.Scales.GoodApprox 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((ArithmeticCore.Scales.constT s) + 1) B ∧ ArithmeticCore.Scales.GoodApprox 𝒮 ς (e + s.invLambdaPow c) y' x V := by
  filter_upwards [ArithmeticCore.Scales.eventually_dist_truncate_le_rate (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_exists_prime_power_approx,
    ArithmeticCore.Scales.eventually_goodPrimeCount_pos h₀,
    ArithmeticCore.Scales.eventually_le_log 100 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_lambda_power_absorption 2 0 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s clip hat hn ht ⟨_, hTLeL, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx eventually_sizeParams_of_large_radius hSigmaLe he hy h
  clear hBeLower2
  set a := (ArithmeticCore.Scales.constT s).toNNReal
  have ha : (a : ℝ) = (ArithmeticCore.Scales.constT s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(ArithmeticCore.Scales.constT s) ≤ (ArithmeticCore.Scales.constT s) := by
    have : 10 ≤ √(ArithmeticCore.Scales.constT s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (ArithmeticCore.Scales.constT s) by linarith)]
  have controlled_approx_of_same_point : ∀ p E, Uniform2 E → dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E)) ≤ e →
      dist (A.restrictValue p.1 (y.truncate2 a)).center2 ((𝒮 p).shiftIncrement (x p E)) ≤ e + s.invLambdaPow (c + 1) ∧
        |(y.truncate2 a).mean2| ≤ e + s.invLambdaPow (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (hTLeL.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (Filtration2.lipschitz_truncate a).dist_le_mul (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E))
    rw [← ImportedHeightTransferSite.dist_pushforward, ImportedHeightTransferSite.pushforward_truncate, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← ArithmeticModel.reduce_truncate] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_truncation_le (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.restrictValue p.1 (y.truncate2 a))
      (((𝒮 p).pushforward_firstMoment_and_norm _).1.trans mean)
    rw [ArithmeticModel.degree_reduce] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := ForMostGoodPrimes.exists_of_lt_one h hSigmaLe hn
  obtain ⟨E, hE⟩ := hat eventually_sizeParams_of_large_radius p
  have mean := (controlled_approx_of_same_point p E hE.1 (hp E hE)).2
  have cellsFromWires : s.invLambdaPow (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.invLambdaPow, Sc.invLambdaPow, pow_zero] at small
    rw [Sc.invLambdaPow, Sc.invLambdaPow] at this
    rw [Sc.invLambdaPow]
    linarith
  refine ⟨_, (hy.truncate2 hA a).mono (by linarith) le_rfl, ForMostGoodPrimes.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.reduce_centered]
  exact (controlled_approx_of_same_point p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.ArithmeticCore.Scales.exists_rational_projection_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 30 * c + 49 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ) (v : A.M.F)
    (R B : ℝ) (localFamily : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabilizerProj Z v) ≤ s.invLambdaPow c ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj Z (localFamily p))) ≤ dist (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localFamily p)) + s.invLambdaPow c) := by
  obtain ⟨C', hScale40, hC'⟩ := ArithmeticCore.Scales.exists_rat_subgroupProj_approx hA h₀ (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    ArithmeticCore.Scales.eventually_lambda_power_absorption 3 0 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B localFamily hDataZ hWitness hR hB
  clear hBeLower2 hScale40
  rw [pow_zero, mul_one, add_zero] at small
  have hSuccPos := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.eventually_dist_stabilizerProj_le hDataZ v hSuccPos).and
    (eventually_all.2 fun p => Lift.eventually_dist_stabilizerProj_le hDataZ (localFamily p) hSuccPos)).exists
  have := Lift.finite_finiteStabilizer Z I
  obtain ⟨w, hw, controlled_approx_of_same_point, hMeanBound2⟩ := mean (Lift.finiteStabilizer Z I) v R B hWitness (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add controlled_approx_of_same_point hI).trans (by linarith)),
    hMeanBound2.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_subgroupProj_le (Lift.finiteStabilizer Z I) (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localFamily p))
  have h₃ := hIP p
  rw [← ImportedHeightTransferSite.dist_pushforward, ImportedHeightTransferSite.pushforward_fixed_point_proj] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.ArithmeticCore.Scales.wittAdditionPullback (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 30 * c + 79 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (v : A.M.F) (R B : ℝ) (localFamily : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      norm2 (fixedProj (localFamily p)) ≤ dist (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localFamily p)) + s.invLambdaPow c := by
  obtain ⟨C', hScale40, hC'⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) hA h₀ (c + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  filter_upwards [hC',
    ArithmeticCore.Scales.eventually_lambda_power_absorption 2 0 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B localFamily hWitness hR hB
  clear hBeLower2 hScale40
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, controlled_approx_of_same_point, hMeanBound2⟩ := proj 𝒮 (fun _ => ()) v R B localFamily ⟨∅, fun _ _ _ => rfl⟩ hWitness
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [stabilizer_proj_const, (fixed_polar_iff_fixed_proj_eq_zero v).1 (polar_of_firstMoment_eq_zero hWitness.mean)] at controlled_approx_of_same_point
  refine hMeanBound2.mono (anti c.le_succ) fun p h => ?_
  rw [stabilizer_proj_const] at h
  have := dist_triangle_left ((𝒮 p).shiftIncrement (fixedProj (localFamily p))) 0 (A.restrictValue p.1 w)
  rw [← norm2, ← norm2, ((𝒮 p).pushforward_firstMoment_and_norm _).2, (degree_reduce p.1 w).2, norm2.eq_1 w] at this
  linarith
theorem _root_.ArithmeticCore.Scales.exists_rational_box_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 36 * c + 183 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (localLift : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (ArithmeticCore.Scales.constT s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Invariant2 (pair2 B.X B.Y) (localLift p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (ArithmeticCore.Scales.constT s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabilizerProj B.X w) ≤ s.invLambdaPow c ∧
      norm2 w ≤ 3 * norm2 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
        let e := 3 * dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) + 20
        let u := cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B (localLift p)
        dist (B.g 6 • A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj B.pointAtSix u)) ≤ e ∧ norm2 (fixedProj u) ≤ e ∧ norm2 (fixedProj (stabilizerProj B.pointAtSix u)) ≤ e) := by
  obtain ⟨C₁, hScale40, pre⟩ := ArithmeticCore.Scales.exists_rat_indexed_cut_approx hA h₀ (c + 3) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hProjConst, proj⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) hA h₀ (c + 3) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    ArithmeticCore.Scales.wittAdditionPullback (n := n) hA h₀ (c + 3) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_goodPrime_ge_seven h₀,
    ArithmeticCore.Scales.eventually_le_lambda 18 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 3 m (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_lambda_power_absorption 5 0 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s pre proj wittAdditionPullback seven_le_p hl hTLeL ht hm hIndexJ small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D localLift hq hq' partitionEntropy hz hR hD fix
  clear hBeLower2 hScale40 hProjConst
  have h1 : 1 ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hInvLambdaPowLeOne : s.invLambdaPow (c + 3) ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le (c + 3))
  have hFiveInvLambdaPowLe : 5 * s.invLambdaPow (c + 3) ≤ s.invLambdaPow c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨hLamPowMono (by omega), hLamPowMono (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (ArithmeticCore.Scales.constT s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (ArithmeticCore.Scales.constT s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), hLamPowMono (show c + 1 ≤ c + 2 by omega), hLamPowMono (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left hTLeL (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.entropy_restriction_eq_log_sum B hq hq'] at partitionEntropy ⊢
  obtain ⟨v, hvFirst, hvSecond, hvThird⟩ := pre (fun i => B.g (sampleDegrees i) • z) R D B.I (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (hLamPowMono (by omega))) hD partitionEntropy (ArithmeticCore.Scales.upperLevel_le_two_mul (by linarith))
  obtain ⟨u, hFamilyBound, huProjection, huComparison⟩ := proj 𝒮 (restrictTo B.I) v _ _ (fun p => hDataZ p.1 (fun i => (sampleDegrees i : ℤ))
    (fun i => B.g (sampleDegrees i) • localLift p) 6 ⊞₂ upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam • indexElement (𝒮 p).W B.I) (coordinate_restriction_nondegenerate _).1 hvFirst (by linarith)
    (by linarith)
  have hLocAtSix : Loc B.pointAtSix := Loc.rename2 ⟨_, coord_dependsOn_singleton q B.firstIndex⟩ _
  obtain ⟨w, hwFirst, hwSecond, hwThird⟩ := proj 𝒮 B.pointAtSix u _ _ (fun p => cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B (localLift p)) hLocAtSix hFamilyBound
    (by linarith) (by linarith)
  have hCutU := wittAdditionPullback 𝒮 u _ _ (fun p => cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B (localLift p)) hFamilyBound (by linarith) (by linarith)
  have hCutW := wittAdditionPullback 𝒮 w _ _ (fun p => stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B (localLift p))) hwFirst (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (hwFirst.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hvThird.conj2 huComparison).conj2 hwThird).conj2 hCutU).conj2 hCutW).mono (by linarith) ?_⟩
  ·
    have cc := (stabilizer_fixed_closed_subcone (X := A.M.F) B.pointAtSix).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.pointAtSix).2
    rw [← _root_.dist_smul (B.g 6), smul_stabilizer_proj, smul_inv_smul]
    exact ((CompleteCATZeroSpace.dist_proj_le cc w (CompleteCATZeroSpace.proj_mem cc u)).trans hwSecond).trans (by linarith [pos (c + 3)])
  · have hNormSmulEq : ∀ (g : RenamingGroup) (y : A.M.F), norm2 (g • y) = norm2 y := fun g y => by
      rw [norm2, norm2, ← _root_.dist_smul g y, action_zero]
    have h₁ := Lift.norm_stabilizerProj_le B.pointAtSix u
    have h₂ := Lift.norm_stabilizerProj_le (restrictTo B.I) v
    simp only [hNormSmulEq, Fin.sum_univ_three] at hvSecond ⊢
    unfold norm2 at h₁ h₂ hvSecond ⊢
    linarith [dist_triangle w (stabilizerProj B.pointAtSix u) 0, dist_triangle u (stabilizerProj (restrictTo B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).shiftIncrement (B.g (sampleDegrees i) • localLift p)
    rw [← Lift.cutBoxAtSix_eq_stabilizerProj B hq hq' (seven_le_p p) _ (fix p), ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_indexElement,
      ImportedHeightTransferSite.pushforward_integer_family_operation _ (injective_cast_zero_two_three (seven_le_p p))] at h₂
    have hDistInvariant : ∀ g : RenamingGroup, dist (A.restrictValue p.1 (g • z)) ((𝒮 p).shiftIncrement (g • localLift p)) = dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) :=
      fun g => by rw [reduce_smul_action, ImportedHeightTransferSite.pushforward_group_smul, _root_.dist_smul]
    simp only [hDistInvariant, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [reduce_smul_action, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end AuxiliaryTheory.PrimeCoordinates
