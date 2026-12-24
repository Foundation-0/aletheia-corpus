/- Reading edition
Combines monotonicity, box prime-shift estimates, and iteration of symmetric sum-product
states to derive the explicit ABC condition from bounded input lifts.
-/

module
public import P.PrimeCoordinates.I.InitialLiftsAndSumProductStatesPart2
public import P.PrimeCoordinates.A.AveragingAndProjectionDecrementPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleInitialSumProductStatePart2
public import P.PrimeCoordinates.S.ScaleRegimeSumProductEnergyDecrementPart2
public import P.PrimeCoordinates.S.SymmetricSumProductIterationPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
theorem _root_.ArithmeticCore.Scales.offCoordinateLift_mono_error {s : Sc} {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s} {j : ℕ} {B : BudgetBox s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ε D) (hε : ε ≤ ε') : ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem _root_.ArithmeticCore.Scales.sumProductState_mono {s : Sc} (hs : ArithmeticCore.Scales.ScaleBounds3 s) {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s} {j : ℕ} {B : BudgetBox s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : ArithmeticCore.Scales.SumProductState d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    ArithmeticCore.Scales.SumProductState d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.eventually_lam_pos.le
  ⟨h.rat.mono hR hD, h.hDistLeInvLamSq, h.shadow.mono hε fun _ ⟨yo, sh, range, controlled_approx_of_same_point⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, controlled_approx_of_same_point.trans hl⟩⟩
theorem _root_.ArithmeticCore.Scales.box_prime_shift_estimate {s : Sc} {p : Nat.Primes} (S : ImportedHeightTransferSite (p := p) (A.res p) n s.lam (ArithmeticCore.Scales.etaOfScale s)) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (SampleDomain → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (controlled_approx_of_same_point : dist y (S.shiftIncrement (yo B.X)) ≤ δ)
    (lift : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist G (S.shiftIncrement (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • G)) (y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • G) ≤ e) :
    ApproxPrimeShift S.T s j (e + 2 * δ + 2 * (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * ε)) q' yo := by
  set ϱ := upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam
  have hX := nondegenerate_coord2 hq B.firstIndex
  have hY := loc_integerLift (nondegenerate_coord2 hq' B.secondIndex).1
  have close : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist (y ⊞₂ ϱ • G) (S.shiftIncrement (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.pushforward_add, S.pushforward_smul]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add controlled_approx_of_same_point ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist (yo (rename2 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hRenamed : PrimePowerApproximation s (rename2 (B.g p)⁻¹ E) (lift2 B.Y) := by
      have := hE.rename2 hY (B.g p)⁻¹
      rwa [show rename2 (B.g p)⁻¹ (lift2 B.Y) = lift2 B.Y from
        congrArg lift2 ((congrArg (rename2 (B.g p)⁻¹) (B.rename_invariant p).symm).trans (rename_inv_rename _ _))] at this
    have hRenameSmulEq : yo (rename2 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (rename2 (B.g p)⁻¹ E)) := by
      rw [smul_box2, smul_comm, eqv _ _ hX, (S.T.up_symmetric j hj).eqv _ _ hRenamed.1, rename_rename_inv]
    have h₁ := close _ hRenamed
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [hRenameSmulEq, ← S.dist_pushforward, S.pushforward_group_smul]
    linarith [close E hE, dist_triangle4 (B.g p • S.shiftIncrement (yo B.X ⊞₂ ϱ • S.T.G j (rename2 (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.shiftIncrement (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.exists_uniform_multiplier_of_lifts hq hq').1 hXY.1 fun c => ((B.exists_uniform_multiplier_of_lifts hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = rename2 g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = rename2 g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hRenamed : PrimePowerApproximation s (rename2 g⁻¹ E) (lift2 B.Y) := rename_inv_rename g (lift2 B.Y) ▸ hE.rename2 (hY.rename2 g) g⁻¹
  have shift : (shift2 (rename2 g B.X) fun ω => (p : ℕ) * lift2 (rename2 g B.Y) ω) = rename2 g (rename2 (B.g p) B.X) := by
    rw [B.hRenameShift]
    rfl
  have := box _ hRenamed
  rwa [← dist_smul g, smul_box2, smul_box2, smul_comm, eqv _ _ hX, eqv _ _ (hX.rename2 _), (S.T.up_symmetric j hj).eqv _ _ hRenamed.1,
    rename_rename_inv, ← shift] at this
include h₀
theorem _root_.ArithmeticCore.Scales.remaining_condition
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ), j < n → ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ε' D' → ArithmeticCore.Scales.SumProductState d 𝒮 B y R D ε → ArithmeticCore.Scales.HasLabelSymmetry B y G ς e →
    ForMostGoodPrimes (ε + ε' + ς) fun p => ∃ yo, TaggedSlotIndex (𝒮 p).T j (ε * s.lam) yo ∧
      ApproxPrimeShift (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.budget n C₀ (ex n j)) yo ∧
      dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    ArithmeticCore.Scales.eventually_coord_primePowerApprox n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.conj2 hG.lift).conj2 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, controlled_approx_of_same_point⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.secondIndex (one_le_ex n j) p
  have weight := mul_le_mul_of_nonneg_right hs.upperScaleNN_le_two_mul (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (ArithmeticCore.Scales.box_prime_shift_estimate (𝒮 p) (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _) B hj.le sh.eqv controlled_approx_of_same_point lift move).mono
    (by linarith), controlled_approx_of_same_point⟩
include hA
theorem _root_.ArithmeticCore.Scales.iterate (b : ℕ) (hb : 0 < b)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : 9 * b + 18 ≤ ArithmeticCore.Scales.logT.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ ArithmeticCore.Scales.logT.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j : ℕ),
    j < n → ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), ArithmeticCore.Scales.OffCoordinateLift d 𝒮 B G ((ArithmeticCore.Scales.invLogPow s) a) (s.lam ^ c) →
    ∃ y, ArithmeticCore.Scales.SumProductState d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') ((ArithmeticCore.Scales.invLogPow s) b) ∧ ArithmeticCore.Scales.HasLabelSymmetry B y G ((ArithmeticCore.Scales.invLogPow s) b) (3 * ((ArithmeticCore.Scales.invLogPow s) b * s.lam) + 1))) := by
  obtain ⟨a₁, hScale40, hBase4⟩ := ArithmeticCore.Scales.one2 (n := n) hA h₀ (b + (2 * b + 3)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨a₂, hConst7, hStepDistLe⟩ := ArithmeticCore.Scales.exists_energy_decrement (n := n) hA h₀ (b + (2 * b + 3)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hBeLower2 => ?_⟩
  obtain ⟨C₁, hC1Spec, hBase4⟩ := hBase4 c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hC2Spec, hStepDistLe⟩ := hStepDistLe c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    hBase4,
    hStepDistLe,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 1 (2 * b + 3) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (C₁ + C₂ + 2) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))]
    with s hs hBase4 hStepDistLe hLamLowerBound hIndexJ 𝒮 j hj B G hG
  clear hAlBound2 hBeLower2 hScale40 hConst7 hC1Spec hC2Spec
  set ε := (ArithmeticCore.Scales.invLogPow s) (b + (2 * b + 3)) with hε
  have hl := hs.eventually_lam_pos
  have ht := hs.t
  have hε0 : 0 < ε := hs.errorBound_pos _
  set M := ⌊2 * (ArithmeticCore.Scales.constT s) ^ (2 * b + 2)⌋₊ + 1 with hM
  have hOneLePow : 1 ≤ (ArithmeticCore.Scales.constT s) ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hMLt : 2 * (ArithmeticCore.Scales.constT s) ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hMLe : (M : ℝ) ≤ (ArithmeticCore.Scales.constT s) ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * (ArithmeticCore.Scales.constT s) ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ (ArithmeticCore.Scales.constT s) (2 * b + 2)]
    push_cast
    nlinarith
  have hStep : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * (ArithmeticCore.Scales.constT s)) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ (ArithmeticCore.Scales.invLogPow s) b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ (ArithmeticCore.Scales.constT s) ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hMLe
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.t_pow_mul_errorBound_add _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * (ArithmeticCore.Scales.constT s)) ≤ s.lam * (4 * s.lam * (ArithmeticCore.Scales.constT s)) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * (ArithmeticCore.Scales.constT s)) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.hundred_mul_lam_pow_le_of_lt (show 2 < 3 by omega), hs.one_le_lam_pow 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.add_lam_pow_le_of_lt (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : (ArithmeticCore.Scales.invLogPow s) b ^ 2 = (ArithmeticCore.Scales.invLogPow s) (2 * b) := by rw [ArithmeticCore.Scales.invLogPow, ArithmeticCore.Scales.invLogPow, ← pow_mul, mul_comm]
  refine (exists_of_finite_descent (M := M) (N := fun y => norm2 y ^ 2) (N₀ := ((ArithmeticCore.Scales.constT s) * s.lam) ^ 2)
    (κ := (ArithmeticCore.Scales.invLogPow s) (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => ArithmeticCore.Scales.SumProductState d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * (ArithmeticCore.Scales.constT s))) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (Good := fun y => ArithmeticCore.Scales.HasLabelSymmetry B y G ((ArithmeticCore.Scales.invLogPow s) b) (3 * ((ArithmeticCore.Scales.invLogPow s) b * s.lam) + 1))
    (by have := hs.errorBound_pos (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ArithmeticCore.Scales.sumProductState_mono hs hy (hStep i hi).1 (hStep i hi).2.1 (hStep i hi).2.2, move⟩
  · have h₁ : (ArithmeticCore.Scales.constT s) ^ (2 * b + 2) * (ArithmeticCore.Scales.invLogPow s) (2 * b) = (ArithmeticCore.Scales.constT s) ^ 2 := by
      have := hs.t_pow_mul_errorBound_add (2 * b) 0
      rw [zero_add, ArithmeticCore.Scales.invLogPow, ArithmeticCore.Scales.invLogPow, pow_zero] at this
      rw [pow_add, mul_right_comm, ArithmeticCore.Scales.invLogPow, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hMLt (half_pos (mul_pos (hs.errorBound_pos (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, hGramBound6⟩ := hBase4 𝒮 j hj B G (ArithmeticCore.Scales.offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (normOf_nonneg _) hGramBound6 2⟩
  · intro i hi y hy hGramBound6
    obtain ⟨hR, hD, he⟩ := hStep i hi
    have hNormLe : norm2 y ≤ (ArithmeticCore.Scales.constT s) * s.lam := (abs_le_of_sq_le_sq' hGramBound6 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', hYSpec, move⟩ := hStepDistLe 𝒮 j hj B G y _ _ _ (ArithmeticCore.Scales.offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega))) hy hR
      (by linarith) (by linarith [hs.hundred_mul_errorBound_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ (((ArithmeticCore.Scales.invLogPow s) b * s.lam) ^ 2) with small | hLogLarge
    · have : √Ψ ≤ (ArithmeticCore.Scales.invLogPow s) b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.errorBound_pos b) hl).le, small⟩
      exact .inl (ForMostGoodPrimes.mono move (hs.errorBound_antitone (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ArithmeticCore.Scales.sumProductState_mono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at hLogLarge
      linarith [mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.ArithmeticCore.Scales.eq_zero_of_zsmul_eq_zero {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : 9 * a' + 27 ≤ ArithmeticCore.Scales.logT.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ ArithmeticCore.Scales.logT.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (ArithmeticCore.Scales.HasBoundedInputLifts d n C₀ j a c → ArithmeticCore.Scales.ExplicitAbc d n C₀ j a' C')) := by
  obtain ⟨a, hScale40, hLe10⟩ := ArithmeticCore.Scales.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hBeLower2 => ?_⟩
  obtain ⟨C', hConst7, hLe10⟩ := hLe10 c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    ArithmeticCore.Scales.offCoordinateLift_of_bounded_lifts (n := n) h₀ h,
    hLe10,
    ArithmeticCore.Scales.remaining_condition (d := d) (n := n) h₀,
    ArithmeticCore.Scales.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))]
    with s hs hcZero hLe10 hper one 𝒮
  clear hAlBound2 hBeLower2 hScale40 hConst7
  obtain ⟨B, G, hG⟩ := hcZero 𝒮
  obtain ⟨y, hy, move⟩ := hLe10 𝒮 j hj B G (ArithmeticCore.Scales.offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hs.eventually_lam_pos.le
  refine ⟨B.firstIndex, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (ArithmeticCore.Scales.offCoordinateLift_mono_error hG (hs.errorBound_antitone (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_pos (a' + 1)]) fun p ⟨yo, sh, hp, controlled_approx_of_same_point⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), controlled_approx_of_same_point.trans (by linarith)⟩⟩
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
