/- Reading edition
Combines bounded-degree line evaluations and shifted companion estimates to control the
distance between an interpolated generic fiber point and a transferred tower element.
-/

module
public import P.PrimeCoordinates.S.StrictMinimizerEvaluationSplittingPart3
import P.PrimeCoordinates.P.PrimePowerApproximationEventualPart2
import P.PrimeCoordinates.R.RoundedFiltrationInterpolationPart2
import P.PrimeCoordinates.E.EvaluationTransferFromApproximableFamilies
import P.PrimeCoordinates.E.EvaluationTransferFromApproximableFamilies
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleRegimeBoxLiftsAndTruncationPart2
public import P.PrimeCoordinates.T.TowerEvaluationAndBoxInterpolationPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone EventMeasure
private theorem fin_int_cast_injective_of_le_char (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.ArithmeticCore.Scales.eventually_exists_line_eval_approx (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)) (L : EvaluationTransfer W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    ∃ χ : Filtration2 L.S, IsBoundedBy χ (s.lam ^ 2) ∧ L.totalDegree2 χ ≠ ∞ ∧ (L.totalDegree2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalAt (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (linearCombo E₁ E₂ i) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [ArithmeticCore.Scales.eventually_constrained_trunc_error_le n C₀,
    ArithmeticCore.Scales.eventually_variance_and_scale_le,
    ArithmeticCore.Scales.eventually_exception_rate_bounds,
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 3 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hIndexJ⟩ hl₂ hThreeLeLam p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast hThreeLeLam.trans k₁
  have hCeilLamLeP : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (sq_le_good_prime h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (ArithmeticCore.Scales.constT s)⌉₊ : ℝ) ≤ 2 * (s.lam * (ArithmeticCore.Scales.constT s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (ArithmeticCore.Scales.constT s) by positivity), show 1 ≤ s.lam * (ArithmeticCore.Scales.constT s) by nlinarith]
  have R₃ : (⌈s.lam * (ArithmeticCore.Scales.constT s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(dyadicScale (ArithmeticCore.Scales.etaOfScale s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, controlled_approx_of_same_point⟩ := exists_bounded_integer_interpolant L p.1 (by omega) (fin_int_cast_injective_of_le_char _ p.1 hCeilLamLeP) (constrainedValue T j E₁ E₂) ⌈s.lam * (ArithmeticCore.Scales.constT s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.q_row_interpolation_dist_le j hj _ _ c E₁ E₂ k₃ (fin_int_cast_injective_of_le_char _ p.1 hCeilLamLeP) hE).trans <|
      calc 7 * s.lam * √(dyadicScale (ArithmeticCore.Scales.etaOfScale s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (controlled_approx_of_same_point i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (ArithmeticCore.Scales.constT s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (ArithmeticCore.Scales.constT s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.ArithmeticCore.Scales.eventually_of_approx_linear_shift2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hAlBound2 : 2 * a + 3 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1)
    [W.IsDense] (T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)) (L : EvaluationTransfer W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) (Y : SampleDomain → ZMod q') (E : SampleDomain → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : Filtration2 L.S), TaggedSlotIndex T j δ yo → Uniform2 X → Uniform2 E → Indep X (pair2 Y E) → Invariant2 E y →
    dist y (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E) ≤ s.invLambdaPow 17 →
    (∀ v ≤ s.floorJPower C₀ + 1, prob (fun ω => upper_companion p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      upper_companion p.1 n (shift2 X (fun ω => v * lift2 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.floorJPower C₀ + 1) => yo (shift2 X fun ω => ((i : ℕ) + 1 : ℕ) * lift2 Y ω) ⊞₂ y
    (∀ i, IsBoundedBy (z i) (s.lam ^ 5) ∧ norm2 (z i) ≤ 2 * (ArithmeticCore.Scales.constT s) ^ 2 * s.lam) → L.IsStrictMinimizer (castSuccIndex _) (s.invLambdaPow 16) z ξ →
    IsBoundedBy ξ (s.lam ^ 5) → TaggedSlotIndex T j (δ + (ArithmeticCore.Scales.invLogPow s) a * s.lam) (orbitExtension X (stabilizerProj X (L.evalAt 0 ξ))) := by
  filter_upwards [ArithmeticCore.Scales.eventually_minimizer_transfer,
    ArithmeticCore.Scales.eventually_cast_succ_frequency_bound h₀,
    ArithmeticCore.Scales.eventually_exists_line_eval_approx n h₀,
    ArithmeticCore.Scales.eventually_constrained_trunc_error_le n C₀,
    ArithmeticCore.Scales.eventually_tower_dist_le_one n C₀,
    ArithmeticCore.Scales.eventually_gaussian_trunc_error_le,
    ArithmeticCore.Scales.eventually_log_budget_le n h₀ (ex n 0 + 1) (by unfold ex; omega),
    ArithmeticCore.Scales.eventually_variance_and_scale_le,
    ArithmeticCore.Scales.eventually_exception_rate_bounds,
    ArithmeticCore.Scales.eventually_sqrt_error_le_scaled_bound a (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_exception_rate_dominates,
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))] with s splits patchState saturated_of_lift_base
    pair_step_bound mod le_of_step_bound log ⟨_, hi⟩ ⟨_, third_joint_of_generation_and_bounds, _, hτ, _⟩ intersectionValSum ⟨hTheta13, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX compatibility_of_successive_data hy wrap z hz hξ range
  clear hAlBound2
  let f : Fin (s.floorJPower C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have hYFixed : Invariant2 (pair2 Y E) y := compatibility_of_successive_data.mono snd_factors_through_pair
  have hZFixed : ∀ i, Invariant2 (pair2 X (pair2 Y E)) (z i) := fun i =>
    fixed_box ((h.eqv.perm_apply_eq_of_fixes_torsion (shift_nondegenerate_indep hX iX (f i)).1).mono (shift_determined_by_pair (f i))) (hYFixed.mono snd_factors_through_pair)
  have hs : IsSplitAlong L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (patchState p) (fun i => ⟨hZFixed i, hz i⟩) hξ range
  have hu := fixed_by_stabilizer_eval_minimizer L hTheta13.le hZFixed hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (ArithmeticCore.Scales.constT s) ≤ s.lam ^ 2 := by nlinarith
  have hCoeLamProduct : ((s.lam * (ArithmeticCore.Scales.constT s)).toNNReal : ℝ) = s.lam * (ArithmeticCore.Scales.constT s) := Real.coe_toNNReal _ (by nlinarith)
  have hCoeSquare : (((ArithmeticCore.Scales.constT s) ^ 2).toNNReal : ℝ) = (ArithmeticCore.Scales.constT s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(orbit_extension_eqv_and_base hX (fixed_proj X _)).1, fun X' hX' F hF hFAux => ?_, fun F F' hF => ?_⟩
  · refine (approx_shift_invariant_of_transfer (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.floorJPower C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (ArithmeticCore.Scales.constT s)).toNNReal)
      (hCoeLamProduct.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => pair_step_bound p W T j hj _ hCoeLamProduct.ge (hCoeLamProduct.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF hFAux).trans (by linarith)
    obtain ⟨χ, hChiSpec, fin, dg, controlled_approx_of_same_point⟩ := saturated_of_lift_base p W T L j hj E₁ E₂ hE
    exact ⟨χ, hChiSpec.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hTheta13.le).trans third_joint_of_generation_and_bounds, controlled_approx_of_same_point⟩
  · refine (approx_le_partition_of_transfer h hX iX f hYFixed hu hs (a := ((ArithmeticCore.Scales.constT s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hCoeSquare]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (ArithmeticCore.Scales.constT s)), pow (show 2 ≤ 5 by norm_num)]
    · refine le_of_step_bound _ _ (gaussian_moments_partitionElement hX'.1) (by rw [hCoeSquare]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [normFromZero_partitionElement_sq hX'.1, hX'.H, ZMod.card, hCoeSquare]
      nlinarith
theorem _root_.ArithmeticCore.Scales.eventually_box_interpolation_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hAlBound2 : 2 * a + 3 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (target3 : ResidueClosureModel p.1)
    (S : ImportedHeightTransferSite target3 n s.lam (ArithmeticCore.Scales.etaOfScale s)) (j : ℕ), j < n → ∀ (B : Box (s.budget n C₀ (ex n j + 1)) (s.budget n C₀ (ex n j)))
    (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (anchor : target3.M.F),
    TaggedSlotIndex S.T j δ yo → IsBoundedBy (yo B.X) R → norm2 (yo B.X) ≤ (ArithmeticCore.Scales.constT s) ^ 2 * s.lam → R + 3 * s.lam * (ArithmeticCore.Scales.constT s) ≤ r * s.exceptionRateNNReal 16 →
    (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 → IsDiscreteBounded anchor (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16) →
    (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist anchor (S.shiftIncrement (yo B.X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ∧ IsBoundedBy u (R + 2 * s.lam * (ArithmeticCore.Scales.constT s)) ∧
      TaggedSlotIndex S.T j (δ + (ArithmeticCore.Scales.invLogPow s) a * s.lam) (orbitExtension B.X (stabilizerProj B.X u)) ∧
      ∀ σ, Function.Injective (castSuccIndex (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (genericFiberPoint target3.mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • anchor) σ 0) (S.shiftIncrement u) ≤ √(err σ) + e + 1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_of_approx_linear_shift2 n h₀ a (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_exists_approx_linear_shift n h₀,
    ArithmeticCore.Scales.eventually_cast_succ_frequency_bound h₀,
    ArithmeticCore.Scales.eventually_gaussian_trunc_error_le,
    ArithmeticCore.Scales.eventually_variance_and_scale_le,
    ArithmeticCore.Scales.eventually_exception_rate_bounds,
    ArithmeticCore.Scales.eventually_exception_rate_dominates,
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_log n (ArithmeticCore.Scales.le_T (n : ℝ))]
    with s shadow hat patchState clip ⟨hw, hi⟩ ⟨exceptionRateNNReal, _, hThetaLower, hτ, clippedFloor⟩ ⟨hTheta13, _, hπ⟩ ⟨ht, hl, hIndexJ⟩ hn p target3 S j hj B yo δ R e r
    anchor h hR hm hr hr' hz he
  clear hAlBound2
  obtain ⟨E, hE, hEAux, hEBound, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_evaluationTransfer S.W.M S.W.mass
  have hX := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))).1
  have hR₀ : 0 ≤ R := (normOf_nonneg _).trans (hR.norm_le_of_boundedBy S.W.mass).1
  have lt : 1 ≤ s.lam * (ArithmeticCore.Scales.constT s) := by nlinarith
  rw [exceptionRateNNReal] at hr hr'
  have coe : ((ArithmeticCore.Scales.constT s).toNNReal : ℝ) = (ArithmeticCore.Scales.constT s) := Real.coe_toNNReal _ (by linarith)
  set y := upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • (S.T.G j E).truncate2 (ArithmeticCore.Scales.constT s).toNNReal
  have compatibility_of_successive_data : Invariant2 E y := fixed_smul (fun g hg => by rw [smul_truncate, (S.T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hE.1 g hg]) _
  have ry : IsBoundedBy y (2 * s.lam * (ArithmeticCore.Scales.constT s)) := ((isBoundedBy_truncate _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • S.T.G j E) ≤ s.invLambdaPow 17 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    refine clip _ _ (S.T.G_norm_sq_and_gaussian_moments j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.G_norm_sq_and_gaussian_moments j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have hBoxBound : IsBoundedBy (yo B.X ⊞₂ y) (R + 2 * s.lam * (ArithmeticCore.Scales.constT s)) := hR.box ry
  have small : R + 2 * s.lam * (ArithmeticCore.Scales.constT s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have hMovedBoxBound : ∀ i : Fin (s.floorJPower C₀ + 1), IsBoundedBy (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (ArithmeticCore.Scales.constT s)) := fun i =>
    (action_preserves_bounds_and_grid (δ := 0) _).1 hBoxBound
  have hSmulBoxEq : (fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.floorJPower C₀ + 1) => yo (shift2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lift2 B.Y ω) ⊞₂ y :=
    funext fun i => by rw [smul_box2, h.eqv _ _ hX, B.hRenameShift, compatibility_of_successive_data _ (hEBound _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exists_strict_minimizer (patchState p) hTheta13 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ hMovedBoxBound
  obtain ⟨err, e₀, e₁, e₂⟩ := chain_of_normal S L (ϑ := s.exceptionRateNNReal 16) (r := r) (by rw [← NNReal.coe_pos, exceptionRateNNReal]; exact hTheta13) (patchState p) hJ₀
    (clippedFloor r hr').1 (by positivity) (by rw [exceptionRateNNReal]; linarith) (fun i => B.g (i + 1)) hBoxBound hz (exceptionRateNNReal ▸ hξ)
  refine ⟨L.evalAt 0 ξ, err, e₀, e₁, (L.evalAt_bounded_iff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hEAux compatibility_of_successive_data hy wrap (fun i => ?_) (hSmulBoxEq ▸ hξ)
      (range.mono small)
    rw [← hSmulBoxEq]
    refine ⟨(hMovedBoxBound i).mono small, ?_⟩
    rw [norm2, ← action_zero (B.g (i + 1)), _root_.dist_smul, ← norm2]
    nlinarith [norm_box_le_add (yo B.X) y, (ry.norm_le_of_boundedBy S.W.mass).1]
  · have hBoxComparison := dist_box_eq_of_compatible (yo B.X) (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_pushforward] at hBoxComparison
    rw [exceptionRateNNReal]
    linarith [dist_triangle anchor (S.shiftIncrement (yo B.X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • S.T.G j E)) (S.shiftIncrement (yo B.X ⊞₂ y)), he E hE,
      (clippedFloor r hr').2]
end AuxiliaryTheory.PrimeCoordinates
