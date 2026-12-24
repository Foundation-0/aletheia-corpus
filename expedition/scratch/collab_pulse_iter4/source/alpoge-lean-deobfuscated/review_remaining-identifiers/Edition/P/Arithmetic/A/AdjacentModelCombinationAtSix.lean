/- Reading edition
Proves the three-point cut estimate by approximating fixed box points, checking that
disagreement probabilities are renaming invariant, and combining adjacent level models
into an energy approximation within twelve times the error.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationInvariants

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions

namespace threePointCutEstimate

section Word
variable [ArithmeticCore.Scale3.logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem generated_app (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) [ArithmeticCore.Scale3.Control (C : ℝ)]
    (hBeLe2 : 36 * c + 183 ≤ ArithmeticCore.Scale3.logT.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧
        (∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter,
    ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ)
        (localLift : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (ArithmeticCore.Scale3.tOfScale s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Invariant2 (pair2 B.X B.Y) (localLift p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (ArithmeticCore.Scale3.tOfScale s) ^ 2) (3 * D + s.lam ^ C') ∧
        ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).pushforward (stabilizerProj B.pointAtSix (cutBoxAtSix θ B (localLift p)))) ≤
          3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (localLift p)) + 20 ∧
        norm2 (fixedProj (cutBoxAtSix θ B (localLift p))) ≤ 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (localLift p)) + 20) := by
  obtain ⟨C₁, hPreConstant, pre⟩ := ArithmeticCore.Scale3.exists_rat_indexed_cut_approx hA h₀ (c + 3)
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hProjConstant, proj⟩ := ArithmeticCore.Scale3.exists_rational_projection_approx (n := n) hA h₀ (c + 3)
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    ArithmeticCore.Scale3.wittAdditionPullback (n := n) hA h₀ (c + 3) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_goodPrime_ge_seven h₀,
    ArithmeticCore.Scale3.eventually_le_lambda 18 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_le_log 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_mul_lambda_pow_le_J 3 m (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_le_J 2 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_lambda_power_absorption 5 0 c (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone]
    with s pre proj wittAdditionPullback seven_le_p hl hTLeL ht hm hIndexJ small
        ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D localLift θ hq hq' partitionEntropy hz hR hD fix hθ
  clear hBeLe2 hPreConstant hProjConstant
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
  have low : 18 ≤ s.lam * (ArithmeticCore.Scale3.tOfScale s) ^ 2 :=
      hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (ArithmeticCore.Scale3.tOfScale s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), hLamPowMono (show c + 1 ≤ c + 2 by omega), hLamPowMono (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left hTLeL (show 0 ≤ s.lam by linarith),
          pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.entropy_restriction_eq_log_sum B hq hq'] at partitionEntropy
  obtain ⟨v, hPreBound, -, hPreEstimate⟩ := pre (fun i => B.g (sampleDegrees i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (hLamPowMono (by omega))) hD partitionEntropy hθ
  obtain ⟨u, hFamilyBound, -, hProjEstimate⟩ := proj 𝒮 (restrictTo B.I) v _ _ (fun p => fiberInterpInt p.1 (fun i => (sampleDegrees i : ℤ))
    (fun i => B.g (sampleDegrees i) • localLift p) 6 ⊞₂ θ • indexElement (𝒮 p).W B.I) (coordinate_restriction_uniform _).1 hPreBound (by linarith)
        (by linarith)
  have hLoc4 : Loc B.pointAtSix := Loc.rename2 ⟨_, coord_dependsOn_singleton q B.firstIndex⟩ _
  obtain ⟨w, hwMem26, -, hWApprox⟩ := proj 𝒮 B.pointAtSix u _ _ (fun p => cutBoxAtSix θ B (localLift p)) hLoc4 hFamilyBound (by linarith)
      (by linarith)
  have hCutBoxEstimate := wittAdditionPullback 𝒮 u _ _ (fun p => cutBoxAtSix θ B (localLift p)) hFamilyBound (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (hwMem26.g hA _).mono (by linarith) (by linarith [step m]),
    (((hPreEstimate.conj2 hProjEstimate).conj2 hWApprox).conj2 hCutBoxEstimate).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).pushforward (B.g (sampleDegrees i) • localLift p)
  rw [← Lift.cutBoxAtSix_eq_stabilizerProj B hq hq' (seven_le_p p) _ (fix p), TowerTransport.pushforward_add, TowerTransport.pushforward_smul, TowerTransport.pushforward_indexElement,
    TowerTransport.pushforward_integer_family_operation _ (injective_cast_zero_two_three (seven_le_p p))] at h₂
  have hDistSmulEq : ∀ g : RenamingGroup, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).pushforward (g • localLift p)) =
      dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (localLift p)) :=
    fun g => by rw [reduce_smul_action, TowerTransport.pushforward_group_smul, _root_.dist_smul]
  simp only [hDistSmulEq, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [reduce_smul_action, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem reduce_linePoint {m : ℕ} (h : m ≤ n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (c : ℤ) :
    reduce2 p m ∘ linearCombo E₁ E₂ c = linearCombo (reduce2 p m ∘ E₁) (reduce2 p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), reduce2 p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x :=
      fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, reduce2]
  funext ω
  simp only [Function.comp, linearCombo, hr, map_add, map_mul, map_intCast]

theorem disagreement_rename_reduceInteger {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (hE : Loc E) (hV : Loc V)
    (g : RenamingGroup) :
    prob (fun ω => rename2 g E ω ≠ project2 m (rename2 g V) ω) = prob (fun ω => E ω ≠ project2 m V ω) :=
  prob_rename g (FiniteProbability.loc_comp_binary hE hV fun e v => e ≠ (v : ZMod m))

theorem exists_fixed_box_approximation (hStabBound : StabilizerProjectionBound) {target3 : ResidueClosureModel p} {lam η : ℝ}
    (S : TowerTransport target3 n lam η) {m : ℕ}
    [NeZero m] {X : SampleDomain → ZMod m} (hX : Uniform2 X) {i : ℕ} (hi : i ≤ n) {x : LevelFunction S.W i} (hx : Eqv x)
    {E₀ : SampleDomain → ZMod (p ^ n)} (h₀ : PrimePowerApproximation s E₀ (lift2 X)) (r : target3.M.F) (e : ℝ) : ∃ a : S.W.M.F, Invariant2 X a ∧
      ((∀ E, PrimePowerApproximation s E (lift2 X) → dist r (S.pushforward (x.up n E)) ≤ e) → dist r (S.pushforward a) ≤ e) := by
  have ex : Eqv fun F : SampleDomain → ZMod (p ^ n) => x (reduce2 p i ∘ F) := hx.comp (balanced_reduce hi)
  refine ⟨stabilizerProj X (x.up n E₀), fixed_proj _ _, fun H => hStabBound S hX.1 h₀.1.1 (ex.invariant_of_uniform h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (approx_rename_of_fixed h₀ hX.1 (integerLift_determined X) hg)

variable {W : ResidueClosureModel p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem sample_box_fixedByStabilizer {j : ℕ} {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (v : Fin 3) :
    Invariant2 (pair2 E E₂) (y (linearCombo E E₂ ((sampleDegrees v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  fixed_box ((hy.invariant_of_uniform (nondegenerate_line_point_pair hE _).uniform_fst).mono fun ω ω' h => by
      simp only [linearCombo, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (balanced_reduce (Nat.le_succ j))).invariant_of_uniform hE.snd).mono (TowerApproximation.snd_factors_through_pair _ _))

theorem smul_threePointCut (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (g : RenamingGroup) :
    g • shiftedThreePointCut θ y y' E E₂ = shiftedThreePointCut θ y y' (rename2 g E) (rename2 g E₂) := by
  rw [shiftedThreePointCut, shiftedThreePointCut, smul_cut_three_point hp hE.1 (sample_box_fixedByStabilizer hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box2, hy g _ (nondegenerate_line_point_pair hE _).uniform_fst, (hy'.comp (balanced_reduce (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem exists_approx_energy (hExtension36 : IndependentExtension) (B : Box q q') (hs : ModularShiftParams s (p ^ n) q q')
    (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y) (hy' : Eqv y')
    {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, PrimePowerApproximation s E (lift2 B.X) → dist a (y.up n E) ≤ 2 * e)
    (ha' : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (hFixed31 : Invariant2 B.X a) (hfa' : Invariant2 B.Y a') {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
    (hProb4 : prob (fun ω => E ω ≠ project2 _ (lift2 B.pointAtSix) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : RenamingGroup) (E₂ : SampleDomain → ZMod (p ^ n)), rename2 g B.pointAtSix = B.pointAtSix ∧ Uniform2 (pair2 (rename2 g E) E₂) ∧
      Indep B.Y (pair2 (rename2 g E) B.pointAtSix) ∧ Indep E₂ (pair2 (rename2 g E) B.pointAtSix) ∧
      dist (cutBoxAtSix θ B (a ⊞₂ a')) (shiftedThreePointCut θ y y' (reduce2 p (j + 1) ∘ rename2 g E) (reduce2 p (j + 1) ∘ E₂)) ≤
          12 * e := by
  have hShiftSpec := hs.nondegenerate_shifted_pair B 6
  obtain ⟨g, hg, hi₁⟩ := hExtension36 (T := shiftedX B 6) (Z := B.Y) (E := E) hShiftSpec.indep_of_uniform_pair hE.1
  obtain ⟨H, hH, hApproxEstimate⟩ := hs.approximate_Y B.Y hShiftSpec.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := hExtension36 (T := B.Y) (Z := pair2 (rename2 g E) (shiftedX B 6)) (E := H) hi₁.symm hH.1
  set E₁ := rename2 g E
  set E₂ := rename2 g₂ H
  have hIndep35 : Indep E₂ (pair2 E₁ (shiftedX B 6)) := TowerApproximation.indep_of_determined_left hi₂ (TowerApproximation.fst_factors_through_pair _ _)
  have hRenamedPair : Uniform2 (pair2 E₁ E₂) :=
    uniform_pair_iff.2 ⟨hE.rename2 g, hH.rename2 g₂,
        (TowerApproximation.indep_of_determined_right hIndep35 (TowerApproximation.fst_factors_through_pair _ _)).symm⟩
  have hBoxSpec := hs.loc_integerLift_Y B
  have hLoc4 : Loc (lift2 (shiftedX B 6)) := hShiftSpec.uniform_fst.1.of_determined (integerLift_determined _)
  have h₁ : prob (fun ω => E₁ ω ≠ project2 _ (lift2 (shiftedX B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := disagreement_rename_reduceInteger hE.1 hLoc4 g
    rw [show rename2 g (lift2 (shiftedX B 6)) = lift2 (rename2 g (shiftedX B 6)) from rfl, show rename2 g (shiftedX B 6) =
        shiftedX B 6 from hg] at this
    exact this.trans_le hProb4
  have h₂ : prob (fun ω => E₂ ω ≠ project2 _ (lift2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := disagreement_rename_reduceInteger hH.1 hBoxSpec g₂
    rw [show rename2 g₂ (lift2 B.Y) = lift2 (rename2 g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le hApproxEstimate
  have share := hs.share
  have hInvJPowNonneg : 0 ≤ s.J⁻¹ ^ 5 := hs.error_nonneg
  have hApproxY : PrimePowerApproximation s E₂ (lift2 B.Y) := ⟨hH.rename2 g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have hDecompEqv : Eqv fun F : SampleDomain → ZMod (p ^ n) => y (reduce2 p (j + 1) ∘ F) := hy.comp (balanced_reduce hjn)
  have label : ∀ v : Fin 3, dist (B.g (sampleDegrees v) • (a ⊞₂ a'))
      (y (linearCombo (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) ((sampleDegrees v : ℤ) - 6)) ⊞₂ y'.up (j + 1)
          (reduce2 p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := linearCombo E₁ E₂ ((sampleDegrees v : ℤ) - 6)
    have hF : PrimePowerApproximation s F (lift2 (shiftedX B (sampleDegrees v))) := by
      refine ⟨(nondegenerate_line_point_pair hRenamedPair _).uniform_fst, ?_⟩
      refine (TowerApproximation.event_measure_le_add_of_imp_or (TowerApproximation.prob_or_le_add (TowerApproximation.prob_or_le_add h₁ h₂)
          (hs.shift_wraparound_prob_le B le_rfl))
        (hs.shift_wraparound_prob_le B (sampleDegrees_le_six v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, project2] at e₁ e₂ ⊢
      simp only [F, linearCombo, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.approx_shiftedX_rename_inv B hF)
    have hu : Uniform2 (rename2 (B.g (sampleDegrees v))⁻¹ F) := hF.1.rename2 _
    rw [← _root_.dist_smul (B.g (sampleDegrees v)), hDecompEqv _ _ hu, rename_inv_cancel] at back
    rw [smul_box2, hfa' _ (B.rename_invariant _), ← reduce_linePoint hjn]
    have up' : y'.up (j + 1) (reduce2 p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [LevelFunction.up]
      congr 1
      funext ω
      exact reduce_reduce (Nat.le_succ j) hjn _
    rw [up']
    exact (dist_box_le_add_dist _ _ _ _).trans (by linarith [ha' E₂ hApproxY])
  have hNondegPair17 : Uniform2 (pair2 (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂)) :=
      RowInterpolation.nondegenerate_pair_reduce hjn hjn hRenamedPair
  have hShiftedPairFixed : ∀ v : Fin 3, Invariant2 (pair2 B.X B.Y) (B.g (sampleDegrees v) • (a ⊞₂ a')) := fun v =>
    fixedByStabilizer_shift_action B (fixed_box (hFixed31.mono (TowerApproximation.fst_factors_through_pair _ _))
        (hfa'.mono (TowerApproximation.snd_factors_through_pair _ _))) _
  refine ⟨g, E₂, hg, hRenamedPair, hi₁.symm, hIndep35, ?_⟩
  have hTransformedEstimate := dist_cut_three_point_le_sum hp (B.uniform_coordinate_pair hs.two hs.two_le_qPrime).1 hNondegPair17.1 hShiftedPairFixed (sample_box_fixedByStabilizer hy hy' hNondegPair17) θ
  simp only [Fin.sum_univ_three] at hTransformedEstimate
  exact hTransformedEstimate.trans (by linarith [label 0, label 1, label 2])

end Prime
end threePointCutEstimate
open threePointCutEstimate

theorem combine_adjacent_models (hPrimeParams2 : PrimeParameterBounds) (hScaleBounds : ScaleBounds)
    (hIndependent : IndependentExtension)
    (hCutInput3 : StabilizerProjectionBound) : threePointCutEstimate := by
  intro K A d C n acc s hn hAcc hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ hv2 hv' hR hD he
      heqv hCut3
    hX hY
  obtain ⟨C₁, rfl, box⟩ := ArithmeticCore.Scale3.exists_rat_approx_add_reduction (C₀ := 10) hA le_rfl 2
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, rfl, hBoxSpec2⟩ := generated_app (n := n) (C₀ := 10) hA le_rfl 2
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  obtain ⟨box, hBoxSpec2, sizes, seven_le_p, hl, ht, hIndexJ, small, -, -, pos, anti⟩ :=
      ArithmeticCore.Scale3.eventually_scale_iff.1
    (box.and <| hBoxSpec2.and <| (ArithmeticCore.Scale3.eventually_forward_bounds_of_linear n le_rfl).and <|
        (ArithmeticCore.Scale3.eventually_goodPrime_ge_seven le_rfl).and <|
      (ArithmeticCore.Scale3.eventually_le_lambda 3 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))).and <|
      (ArithmeticCore.Scale3.eventually_le_log 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))).and <|
      (ArithmeticCore.Scale3.eventually_mul_lambda_pow_le_J 3 8 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))
          (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))).and <|
      (ArithmeticCore.Scale3.eventually_lambda_power_absorption 2 0 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))).and ArithmeticCore.Scale3.eventually_invPowers_pos_antitone)
          s adm.ok
  obtain ⟨-, -, -, -, -, -, hScaleBound, hLogLt⟩ := hScaleBounds adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : PrimeInDyadicInterval 10 s.J, ModularShiftParams s (((p.1 : ℕ)) ^ n) (s.budget n 10 k) (s.budget n 10 1) :=
      fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.two_le_budget s n 10 k
  have two_le_qPrime := Sc.two_le_budget s n 10 1
  have uXY := B.uniform_coordinate_pair two two_le_qPrime
  have hat : ∀ p : PrimeInDyadicInterval 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).error_nonneg]
  have mono : Monotone fun i => (s.budget n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := hScaleBound i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.budget n 10 i).cast_nonneg (α := ℝ)]
  have hLogSizeNonneg : 0 ≤ Real.log (size n s 0) :=
      Real.log_nonneg (by exact_mod_cast (Sc.two_le_budget s n 10 _).trans' one_le_two)
  have partitionEntropy : Real.log (s.budget n 10 k) + Real.log (s.budget n 10 1) ≤ ArithmeticCore.Scale3.tOfScale s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.budget n 10 k; exact_mod_cast (show 0 < s.budget n 10
                                     k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.budget n 10 1; exact_mod_cast (show 0 < s.budget n 10
                                     1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have hExistsFixedX : ∀ p : PrimeInDyadicInterval 10 s.J, ∃ a : (𝒮 p).W.M.F, Invariant2 B.X a ∧ ((∀ E, PrimePowerApproximation s E (lift2 B.X) →
      dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward ((y p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward a) ≤
          e) := fun p => by
    obtain ⟨E₀, hApproximation7, hpr⟩ := (sz p).approximate_X B.X uXY.uniform_fst
    exact exists_fixed_box_approximation hCutInput3 (𝒮 p) uXY.uniform_fst hjn (heqv p).1
        ⟨hApproximation7, hpr.trans (by linarith [(sz p).share, (sz p).error_nonneg])⟩ _ e
  have hExistsFixedY : ∀ p : PrimeInDyadicInterval 10 s.J, ∃ a : (𝒮 p).W.M.F, Invariant2 B.Y a ∧ ((∀ E, PrimePowerApproximation s E (lift2 B.Y) →
      dist (A.reduceFiltration p.1 v') ((𝒮 p).pushforward ((y' p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v') ((𝒮 p).pushforward a) ≤
          e) := fun p => by
    obtain ⟨E₀, hApproximation7, hpr⟩ := (sz p).approximate_Y B.Y uXY.snd
    exact exists_fixed_box_approximation hCutInput3 (𝒮 p) uXY.snd hj.le (heqv p).2
        ⟨hApproximation7, hpr.trans (by linarith [(sz p).share, (sz p).error_nonneg])⟩ _ e
  choose a fa hInPolar using hExistsFixedX
  choose a' fa' na' using hExistsFixedY
  have hPairFixed : ∀ p, Invariant2 (pair2 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    fixed_box ((fa p).mono (TowerApproximation.fst_factors_through_pair _ _)) ((fa' p).mono (TowerApproximation.snd_factors_through_pair _ _))
  have hNineLeLambdaSq : 9 ≤ s.lam ^ 2 := by nlinarith
  have hJLeCube : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, hZBox, -, hZApprox⟩ := box v v' R R D D hv2 hv' (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨w, hwMem26, hLiftEstimate⟩ := hBoxSpec2 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two two_le_qPrime partitionEntropy hZBox (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) hPairFixed hθ
  have lt := one_le_pow₀ (n := 2) ht
  have hLambdaPowLe : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => stabilizerProj B.pointAtSix (cutBoxAtSix θ B (a p ⊞₂ a' p)),
      (hwMem26.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith
          [pow_succ s.lam 8,
              mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]),
                  fun p => fixed_proj _ _, (((hZApprox.conj2 hLiftEstimate).conj2 hX).conj2 hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have hInvLambdaSqLeOne : s.invLambdaPow 2 ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le 2)
  have hShiftDistLe : dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [TowerTransport.pushforward_add]
    linarith [dist_triangle (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 v ⊞₂ A.reduceFiltration p.1 v')
        ((𝒮 p).pushforward (a p) ⊞₂ (𝒮 p).pushforward (a' p)),
      dist_box_le_add_dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 v') ((𝒮 p).pushforward (a p)) ((𝒮 p).pushforward (a' p)), hInPolar p hx,
          na' p hy]
  have hEstimateAtP := (hCut3 p)
  have hApproxDistX : ∀ E, PrimePowerApproximation s E (lift2 B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← TowerTransport.dist_pushforward (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).pushforward (a p)) ((𝒮 p).pushforward ((y p).up n E)) (A.reduceFiltration p.1 v),
        hx E hE, hInPolar p hx,
      dist_comm (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (a p))]
  have hApproxDistY : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← TowerTransport.dist_pushforward (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).pushforward (a' p)) ((𝒮 p).pushforward ((y' p).up n E)) (A.reduceFiltration p.1 v'),
        hy E hE, na' p hy,
      dist_comm (A.reduceFiltration p.1 v') ((𝒮 p).pushforward (a' p))]
  have hForAssignment := fun E : SampleDomain → ZMod ((p.1 : ℕ) ^ n) => exists_approx_energy (E := E) hIndependent B (sz p)
      (seven_le_p p) hj (θ := θ) (heqv p).1 (heqv p).2 hApproxDistX hApproxDistY (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' hPairSpec => ?_, fun E hE hpr => ?_⟩
  · rw [reduce_smul_action]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, hApproximation7, hpr⟩ := (sz p).approximate_X (shiftedX B 6) ((sz p).nondegenerate_shifted_pair B 6).uniform_fst
    obtain ⟨g, E₂, -, hNondegPair17, -, -, hn⟩ := hForAssignment E₀ hApproximation7 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := Uniform2.conj_pair (RowInterpolation.nondegenerate_pair_reduce hjn hjn hNondegPair17) hPairSpec
    rw [← smul_threePointCut (seven_le_p p) θ (heqv p).1 (heqv p).2 (RowInterpolation.nondegenerate_pair_reduce hjn hjn hNondegPair17),
        (fixed_proj_invariant_and_fixed _ _).1]
    linarith [norm_global_proj_le_add_dist (shiftedThreePointCut θ (y p) (y' p) (reduce2 (p.1 : ℕ) (j + 1) ∘ rename2 g E₀)
        (reduce2 (p.1 : ℕ) (j + 1) ∘ E₂))
      (cutBoxAtSix θ B (a p ⊞₂ a' p)), dist_comm (shiftedThreePointCut θ (y p) (y' p) (reduce2 (p.1 : ℕ) (j + 1) ∘ rename2 g E₀)
               (reduce2 (p.1 : ℕ) (j + 1) ∘ E₂))
      (cutBoxAtSix θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, hNondegPair17, iY, hIndep35, hn⟩ := hForAssignment E hE hpr
    have hReducedNondeg := RowInterpolation.nondegenerate_pair_reduce hjn hjn hNondegPair17
    have hu : Invariant2 (pair2 B.Y (shiftedX B 6)) (cutBoxAtSix θ B (a p ⊞₂ a' p)) := by
      have : Invariant2 (restrictTo B.I) (cutBoxAtSix θ B (a p ⊞₂ a' p)) := by
        rw [Lift.cutBoxAtSix_eq_stabilizerProj B two two_le_qPrime (seven_le_p p) θ (hPairFixed p)]
        exact fixed_proj _ _
      exact this.mono (TowerApproximation.determined_by_trans (B.pair_index_mutual_dependence two two_le_qPrime).2 (pair_determined_by_shifted_pair B 6))
    have hc := (fixed_cut_three_point (seven_le_p p) hReducedNondeg.1 (sample_box_fixedByStabilizer (heqv p).1 (heqv p).2 hReducedNondeg) θ).mono
      (TowerApproximation.pair_determinedBy (TowerApproximation.snd_factors_through_pair _ _) (TowerApproximation.fst_factors_through_pair _ _))
    have hSndProjEq := proj_eq_of_indep_factor iY (TowerApproximation.snd_factors_through_pair _ _) hu
    have hRenamedProjEq := proj_eq_of_indep_factor (E := reduce2 (p.1 : ℕ) (j + 1) ∘ rename2 g E) (V := reduce2 (p.1 : ℕ) (j + 1) ∘ E₂)
        (TowerApproximation.indep_of_determined_left hIndep35 fun ω ω' h => congrArg (reduce2 (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (reduce2 (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have hEvenOddEqv : Eqv fun F : SampleDomain → ZMod ((p.1 : ℕ) ^ n) => y₄ p (reduce2 (p.1 : ℕ) (j + 1) ∘ F) :=
        (hCut3 p).1.comp (balanced_reduce hjn)
    have key : dist (stabilizerProj B.pointAtSix (cutBoxAtSix θ B (a p ⊞₂ a' p))) (y₄ p (reduce2 (p.1 : ℕ) (j + 1) ∘ rename2 g E)) ≤
        12 * e := by
      rw [(hCut3 p).2 _ _ hReducedNondeg, ← hSndProjEq, shiftedThreePointCut, ← hRenamedProjEq]
      exact (dist_proj_le2 _ _ _).trans hn
    rw [← _root_.dist_smul g, fixed_proj _ _ g hg]
    exact (hEvenOddEqv g E hE).symm ▸ key
end ArithmeticCore.E.Admissible9
