/- Reading edition
Defines approximation across most primes and proves stability under renaming and rare
input changes, together with rational approximation and fixed projection estimates.
-/

import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.F.FiniteStabilizerProjectionLifts
import P.PrimeCoordinates.I.IndexedCutBoxLiftsAtSix
import P.PrimeCoordinates.I.IndependentShiftsAndUniformCouplings
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.F.FiltrationApproximationAndMerging
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.E.ExplicitSubgroupProjectionApproximation
import P.PrimeCoordinates.R.RestrictedThreePointApproximation
import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scale3.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.ArithmeticCore.Scale3.StructuralData (A : ArithmeticModel) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : PrimeInDyadicInterval C₀ s.J, TowerTransport (p := p.1) (A.res p.1) n s.lam (ArithmeticCore.Scale3.etaOfScale s)
def _root_.ArithmeticCore.Scale3.GoodApprox {s : Sc} (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : SampleDomain → ℤ) : Prop :=
  ForMostGoodPrimes ς fun p => ∀ E, PrimePowerApproximation s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E)) ≤ e
namespace GoodApprox
variable {s : Sc} {𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : SampleDomain → ℤ}
theorem _root_.ArithmeticCore.Scale3.GoodApprox.mono (h : ArithmeticCore.Scale3.GoodApprox 𝒮 ς e y x V) {largerSigma e' : ℝ}
    (hSigmaLe : ς ≤ largerSigma) (he : e ≤ e') : ArithmeticCore.Scale3.GoodApprox 𝒮 largerSigma e' y x V :=
  ForMostGoodPrimes.mono h hSigmaLe fun _ H E hE => (H E hE).trans he
theorem _root_.ArithmeticCore.Scale3.GoodApprox.g (h : ArithmeticCore.Scale3.GoodApprox 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p))
    (hV : Loc V) (g : RenamingGroup) :
    ArithmeticCore.Scale3.GoodApprox 𝒮 ς e (g • y) x (rename2 g V) := ForMostGoodPrimes.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : SampleDomain → Γ), rename2 g⁻¹ (rename2 g Z) = Z ∧ rename2 g (rename2 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω =>
        congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.rename2 (hV.rename2 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, TowerTransport.pushforward_group_smul, reduce_smul_action, _root_.dist_smul]
  exact H _ hat
end GoodApprox
private theorem _root_.ArithmeticCore.Scale3.eventually_log_card_prime_pow_le (n C₀ : ℕ)
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ p :
        PrimeInDyadicInterval C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [ArithmeticCore.Scale3.eventually_log_J_le,
    ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda (n * (C₀ + 1)) 1 (ArithmeticCore.Scale3.n_mul_succ_le_T n C₀)
        (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_scale_pos,
    ArithmeticCore.Scale3.eventually_le_J 2 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))] with s hEventually77 hl ⟨ht, _, hIndexJ⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (ArithmeticCore.Scale3.tOfScale s)) := by
        gcongr; exact this.trans (mul_le_mul_of_nonneg_left hEventually77 (by positivity))
    _ = n * (C₀ + 1) * (ArithmeticCore.Scale3.tOfScale s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hIndexJ
set_option linter.unusedVariables false in
theorem _root_.ArithmeticCore.Scale3.eventually_approx_of_small_change (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] (hBeLe2 : 4 * c + 5 ≤ ArithmeticCore.Scale3.logT.be) :
        ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : SampleDomain → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → HasUniformPrimePowerApproximations s n C₀ V' →
    prob (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → ArithmeticCore.Scale3.GoodApprox 𝒮 ς e y x V →
             ArithmeticCore.Scale3.GoodApprox 𝒮 ς (e + s.invLambdaPow c) y x V' := by
  filter_upwards [ArithmeticCore.Scale3.eventually_entropy_error_le (c + 1) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_log_card_prime_pow_le n C₀,
    ArithmeticCore.Scale3.eventually_le_J 4 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 4 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone]
    with s conditionalEntropy_le_error_bound card hIndexJ hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx eventually_sizeParams_of_large_radius hVPrime2 h
  clear hBeLe2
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
    · nlinarith [mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 4),
          mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 3),
        pow_nonneg hInvJNonneg 3]
  have cellsFromWires : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hInvJNonneg hInvJLeQuarter 3).trans (by norm_num)
  have le : ApproxLe 0 (x p) fun E => (1 : ℝ≥0) • partitionValue (𝒮 p).W E := by
    simpa only [one_smul] using app_le_app_iff.1 (hx p).2
  have move := dist_le_of_close_partitions (hx p).1 le hBaseEvent hE.1 hMismatchLe cellsFromWires
  have hSuccBound := (conditionalEntropy_le_error_bound _ _ (pow_nonneg hInvJNonneg 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [TowerTransport.dist_pushforward]
  refine move.trans (le_trans ?_ hSuccBound)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scale3.eventually_approx_bounded_radius (c : ℕ)
    (hBeLe2 : 4 * c + 5 ≤ ArithmeticCore.Scale3.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter,
        ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : SampleDomain → ℤ),
    (∀ p E, Uniform2 E → HasGaussianEvenMomentBounds (x p E) ∧ norm2 (x p E) ≤ 1 ∧ (x p E).firstMoment = 0) → HasUniformPrimePowerApproximations s n C₀ V → ς < 1 →
        e ≤ 1 / 2 →
    IsRat d y R B → ArithmeticCore.Scale3.GoodApprox 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((ArithmeticCore.Scale3.tOfScale s) + 1) B ∧ ArithmeticCore.Scale3.GoodApprox 𝒮 ς (e + s.invLambdaPow c) y' x V := by
  filter_upwards [ArithmeticCore.Scale3.eventually_dist_truncate_le_rate (c + 1) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_exists_prime_power_approx,
    ArithmeticCore.Scale3.eventually_goodPrimeCount_pos h₀,
    ArithmeticCore.Scale3.eventually_le_log 100 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_scale_pos,
    ArithmeticCore.Scale3.eventually_lambda_power_absorption 2 0 0 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone]
    with s clip hat hn ht ⟨_, hTLeL, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx eventually_sizeParams_of_large_radius hSigmaLe he hy h
  clear hBeLe2
  set a := (ArithmeticCore.Scale3.tOfScale s).toNNReal
  have ha : (a : ℝ) = (ArithmeticCore.Scale3.tOfScale s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(ArithmeticCore.Scale3.tOfScale s) ≤ (ArithmeticCore.Scale3.tOfScale s) := by
    have : 10 ≤ √(ArithmeticCore.Scale3.tOfScale s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (ArithmeticCore.Scale3.tOfScale s) by linarith)]
  have controlled_approx_of_same_point : ∀ p E, Uniform2 E → dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.truncate2 a)).centerByFirstMoment ((𝒮 p).pushforward (x p E)) ≤ e + s.invLambdaPow (c + 1) ∧
        |(y.truncate2 a).firstMoment| ≤ e + s.invLambdaPow (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le
        (hTLeL.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (Filtration2.lipschitz_truncate a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E))
    rw [← TowerTransport.dist_pushforward, TowerTransport.pushforward_truncate, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← ArithmeticModel.reduce_truncate] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_center_le (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFiltration p.1 (y.truncate2 a))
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
theorem _root_.ArithmeticCore.Scale3.exists_rational_projection_approx (c : ℕ)
    [ArithmeticCore.Scale3.Control (C : ℝ)] (hBeLe2 : 30 * c + 49 ≤ ArithmeticCore.Scale3.logT.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧
        (∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ)
            (v : A.M.F)
    (R B : ℝ) (localFamily : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabilizerProj Z v) ≤ s.invLambdaPow c ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward (stabilizerProj Z (localFamily p))) ≤
          dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p)) + s.invLambdaPow c) := by
  obtain ⟨C', hCPrimeSpec3, hC'⟩ := ArithmeticCore.Scale3.exists_rat_subgroupProj_approx hA h₀ (c + 1) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    ArithmeticCore.Scale3.eventually_lambda_power_absorption 3 0 c (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B localFamily hDataZ hWitness hR hB
  clear hBeLe2 hCPrimeSpec3
  rw [pow_zero, mul_one, add_zero] at small
  have hSuccPos := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.eventually_dist_stabilizerProj_le hDataZ v hSuccPos).and
    (eventually_all.2 fun p => Lift.eventually_dist_stabilizerProj_le hDataZ (localFamily p) hSuccPos)).exists
  have := Lift.finite_finiteStabilizer Z I
  obtain ⟨w, hw, controlled_approx_of_same_point, hMeanBound2⟩ := mean (Lift.finiteStabilizer Z I) v R B hWitness
      (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add controlled_approx_of_same_point hI).trans (by linarith)),
    hMeanBound2.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_subgroupProj_le (Lift.finiteStabilizer Z I) (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p))
  have h₃ := hIP p
  rw [← TowerTransport.dist_pushforward, TowerTransport.pushforward_fixed_point_proj] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.ArithmeticCore.Scale3.wittAdditionPullback (c : ℕ)
    [ArithmeticCore.Scale3.Control (C : ℝ)] (hBeLe2 : 30 * c + 79 ≤ ArithmeticCore.Scale3.logT.be) : ∀ᶠ s :
        Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (v : A.M.F) (R B : ℝ)
            (localFamily : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      norm2 (fixedProj (localFamily p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p)) + s.invLambdaPow c := by
  obtain ⟨C', hCPrimeSpec3, hC'⟩ := ArithmeticCore.Scale3.exists_rational_projection_approx (n := n) hA h₀ (c + 1)
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  filter_upwards [hC',
    ArithmeticCore.Scale3.eventually_lambda_power_absorption 2 0 c (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B localFamily hWitness hR hB
  clear hBeLe2 hCPrimeSpec3
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, controlled_approx_of_same_point, hMeanBound2⟩ := proj 𝒮 (fun _ => ()) v R B localFamily ⟨∅, fun _ _ _ => rfl⟩ hWitness
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [stabilizer_proj_const, (fixed_polar_iff_fixed_proj_eq_zero v).1 (polar_of_firstMoment_eq_zero hWitness.mean)] at controlled_approx_of_same_point
  refine hMeanBound2.mono (anti c.le_succ) fun p h => ?_
  rw [stabilizer_proj_const] at h
  have := dist_triangle_left ((𝒮 p).pushforward (fixedProj (localFamily p))) 0 (A.reduceFiltration p.1 w)
  rw [← norm2, ← norm2, ((𝒮 p).pushforward_firstMoment_and_norm _).2, (reduce_firstMoment_and_norm p.1 w).2, norm2.eq_1 w] at this
  linarith
end AuxiliaryTheory.PrimeCoordinates
