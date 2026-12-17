/- Reading edition
Combines filtration step estimates, lattice distance inequalities and local
representations of sheared rows to control reductions of renamed weighted filtrations.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.A.ArithmeticLatticeEstimateAssemblyPart2
import P.Arithmetic.C.CoordinateDepthBelowGlobalBound

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem kappa_div_four_le_weighted_sum {n : ℕ} {dep : ι → ℕ} (hCoordinateDependence : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : SignedDigitExpansion dep → ℝ≥0) (β : SignedDigitExpansion dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ blockMinGram (IsPlaneNorm dep) n κ x y := by
      unfold blockMinGram
      split_ifs <;> positivity
    positivity
  have hj : G.SignedDigitExpansion.depth3 β < n := G.level_lt_of_pos hCoordinateDependence β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
    intro b u hu hUAux
    set x₀ : IsPlaneNorm dep × Fin n := ((β, b), ⟨G.SignedDigitExpansion.depth3 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hUAux]
    have hg : blockMinGram (IsPlaneNorm dep) n κ x₀ x₀ = ((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ := by
      simp [blockMinGram, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.SignedDigitExpansion.depth3 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.SignedDigitExpansion.depth3 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem step_dist_le_abs_val_sub {L : Type*} [CompleteValuedLattice L] (w : Filtration2 L) (x x' : ℝ) :
    ValuedLattice.dist2 (w.step x) (w.step x') ≤ |ValuedLattice.val (w.step x) - ValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValuedLattice.valDist_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem step_reduction_of_filtration_bounds : ScaledStepEstimateReduction := by
  intro hBase _ _ hStepInput A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hLatticeBound, hLatticeRank, hLatticeDet, -⟩ := ArithmeticCore.E.Preliminaries.arithmetic_lattice_estimates
  obtain ⟨hyStep, hyRest⟩ := hy
  obtain ⟨hDense, hIndexWeightEq⟩ := (hStepInput K hK).step c y l hyStep
  have hKGrowth := hK.eventually_lam_pos
  refine ⟨hDense, ?_, ?_⟩
  · have hHundredLeDZero : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_mul_pow_le_pow (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powerBound3.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (hBase K.S).mono hyRest (by push_cast; nlinarith [hK.mu_nonneg]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hECast : ModApprox ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hECast
  have hU : Uniform2 (fun ω α => E α ω) := hE.1
  have hIndexJ := (K.S.cont P hP).spanningFamily
  set w := K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E with hwDef
  have hScaleSmul : K.S.point2 (shearedCoordinateRows K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hIndexJ.smul E _ _ _ hU hF
  have hNPos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hDecomp4
  have hd : dist (A.reduceFiltration P y') w ≤ K.invLogPow 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNPos.ne' w).symm
    rw [hDecomp4, LocalExpansionData.reduce_smul, hw', ← hScaleSmul, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.reduceFiltration P y) (K.S.point2 (shearedCoordinateRows K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.invLogPow 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.invLogPow 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.marginalMeasure = ProbabilityTheory.gaussianReal 0 (norm2 w ^ 2).toNNReal :=
    hIndexJ.normal E _ _ hU hF
  set v : ℝ≥0 := (norm2 w ^ 2).toNNReal with hvDef
  have hLamLe : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have hNormSq : norm2 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← MetricCone.inner_self]
      exact hIndexJ.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := kappa_div_four_le_weighted_sum (fun l => (hS.dep_bounds2 l).2) K.S.κ K.S.kappa_nonneg3 s t β hβ
    rw [hvDef, Real.coe_toNNReal _ (sq_nonneg _), hNormSq]
    obtain ⟨hQLow, -⟩ := hK.ackermannBound2
    linarith
  have hVRealPos : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hLamLe
  have hVPos : 0 < v := by exact_mod_cast hVRealPos
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hVRealPos.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hHalfLamLeSqrt : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hVRealPos.le]
    exact hsq
  have hScaledStep : y'.step ((l : ℝ) / N) = y.step l := by
    rw [hDecomp4, Filtration2.smul_step_of_ne_zero (inv_ne_zero hNPos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.errorBound_pos 35
  have hR := hLatticeDet _ (A.reduceFiltration P y') w v (K.invLogPow 52) (K.invLogPow 35) ((l : ℝ) / N) hVPos hr hnorm hd
  rw [LocalExpansionData.step_reduce, hScaledStep] at hR
  have hshift : ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_dist_le_abs_val_sub w _ _).trans ?_
    rw [hLatticeRank _ w v hVPos hnorm, hLatticeRank _ w v hVPos hnorm]
    refine (hLatticeBound _ _ _ (Real.sqrt_pos.2 hVRealPos)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hKGrowth]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hKGrowth.le]
  have hInvLogRatio : K.invLogPow 52 / K.invLogPow 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.prime_pow_real_pos 17).ne',
      ← hK.Q_pow_mul_invLogPow (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hSqRatio : 2 * (K.invLogPow 52 / K.invLogPow 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [hInvLogRatio, div_pow, one_pow, ← pow_mul]
    ring
  have hInvLogDivSqrtLe : 2 * K.invLogPow 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hHalfLamLeSqrt) (hK.prime_pow_real_pos 35)]
    have h1 := hK.Q_pow_mul_invLogPow (a := 35) (i := 0) (j := 35) rfl
    rw [ValueContext.Admissible6.invLogPow_zero] at h1
    linarith
  have hSumLe : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.prime_pow_real_pos 32
    have hQPowSplitSq : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hQPowSplitCube : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQSqLower : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.hundred_le_Q hK.hundred_le_Q (by norm_num) hK.qpow_pos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hQCubeLower : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQSqLower hK.hundred_le_Q (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hQPowSplitSq, hQPowSplitCube, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQSqLower
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQCubeLower
    linarith
  change ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step b)
      ≤ ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step ((l : ℝ) / N)) +
          ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) :=
        ValuedLattice.valDist_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

private theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ a') (b ⊔ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), ValuedLattice.valDist_sup_le a b a']

private theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ a') (b ⊓ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), ValuedLattice.valDist_inf_le a b a']

private theorem two_mul_div_le_mu {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hSumLeQPow : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D_pos2
  have hq := hK.prime_pow_real_pos 60
  have hPowLe := hK.hundred_mul_pow_le_pow (i := 9) (j := 20) (by norm_num)
  have hNineLe := (hK.prime_pow_real_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.Q_pow_mul_D_le_eta_mul_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.mu_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have hTwoXLe : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have hTwoMulLe : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right hTwoXLe hq.le).trans e2

theorem reduction_lattice_laws_of_slope : approximationLatticeLawsReduction := by
  intro hFamily A n ι _ _ K dep τ a hK _ T T' U U' ϱ hRho c c' hT
  have hS2 := hFamily K.S
  obtain ⟨wLift, hTAux, hMeas⟩ := hT
  have hD := hK.D_pos2
  have hμ := hK.mu_nonneg
  refine ⟨fun hT2 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨wLift, hTAux.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      hS2.mono hMeas (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hT2⟩
  obtain ⟨hSub, hSup, hBoxLe⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hInfBound⟩ := K.S.additionLawsExistIff.box.sup T T' wLift hSub
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.prime_pow_real_pos 60
    positivity
  have hX : 4 - A.indexWeight T - A.indexWeight T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hCount := two_mul_div_le_mu hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.indexWeight T - A.indexWeight T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hEventuallySup := hS2.and (hS2.and hMeas hBoxLe) (hS2.bound_of_rel bsup hsum hε)
  have hEventuallyInf := hS2.and (hS2.and hMeas hBoxLe) (hS2.bound_of_rel hInfBound hsum hε)
  refine ⟨⟨LocalExpansionData.generated_sup wLift hSub, ?_, hS2.mono hEventuallySup count fun P _ hP E hE => ?_⟩,
    ⟨LocalExpansionData.generated_inf wLift hSub, ?_, hS2.mono hEventuallyInf count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [dist_sup_le_add (A.reduce2 P T) (A.reduce2 P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.reduce2 P (T ⊔ T')) (A.reduce2 P T ⊔ A.reduce2 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [dist_inf_le_add (A.reduce2 P T) (A.reduce2 P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.reduce2 P (T ⊓ T')) (A.reduce2 P T ⊓ A.reduce2 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem local_network_of_adapted_renaming (hR : ValueRepresentation) (hF : ShearFrameLaws) {a : LocalGeodesicModel K dep τ} (hK : K.Admissible6)
    (V : a.WeightedFiltrationData) {g : finiteRenamingGroup} {z : ι → K.C → ℤ} {s t : SignedDigitExpansion dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : IsAdapted (renameFamily2 g a.F) (map_mem2 (pairedCoordinateShear K dep z) a.F) K.π) :
    K.WittRepresentable a.F (shearedCoordinateRows K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.invLogPow 52)
      90 1 := by
  obtain ⟨h₀, -, -, hAtZero, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hAtZero
  have hPiBound : IsAdapted (renameFamily2 g a.F) (map_mem2 (pairedCoordinateShear K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.indexedBlockRow (IsPlaneNorm dep))).carry a.F (pairedCoordinateShear K dep z) (shearedCoordinateRows K dep z) g
    (G.wt dep s t) (V.x s t) (K.invLogPow 60) 99 1 1 a.hCoordFamily.1 hPiBound hAtZero (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (shearedCoordinateRows K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.errorBound_antitone (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem step_reduction_of_local_network (hS : scaledStepReductionEstimate) {a : LocalGeodesicModel K dep τ} (hK : K.Admissible6)
    (hDep5 : RectangleRepresentation K dep τ) (V : a.WeightedFiltrationData) {g : finiteRenamingGroup} {z : ι → K.C → ℤ} {s t : SignedDigitExpansion dep → ℝ≥0} (l : ℤ)
    (hw : hasNormalizedWeights s t)
    (h : K.WittRepresentable a.F (shearedCoordinateRows K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.invLogPow 52) 90 1) :
    a.HasLocalSubmoduleApproximation (A.actOnSub g ((V.x s t).step l)) (exponent_arith_bound K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK hDep5 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem renamed_filtration_reduction : frameEvaluationEstimatesReduction := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK hDep5 V
  have hIntegerEstimate : ∀ (g : finiteRenamingGroup) z s t (l : ℤ), hasNormalizedWeights s t →
      IsAdapted (renameFamily2 g a.F) (map_mem2 (pairedCoordinateShear K dep z) a.F) K.π →
      a.HasLocalSubmoduleApproximation (A.actOnSub g ((V.x s t).step l)) (exponent_arith_bound K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.HasLocalSubmoduleApproximation (A.actOnSub g ((V.x s t).step l)) (exponent_arith_bound K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := local_network_of_adapted_renaming hR hF hK V hw.1 hoff
    refine ⟨step_reduction_of_local_network hS hK hDep5 V l hw hrp, fun hle => step_reduction_of_local_network hS hK hDep5 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.withinBounds x → HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨hIntegerEstimate, fun x hx => ⟨(hIntegerEstimate (a.mv x.y) x.y x.s x.t _ hx.2 (a.hAdapted9 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := local_network_of_adapted_renaming hR hF hK V hx.2.1 (a.hAdapted9 x.y (hadm x hx))
  have hBetaApprox := V.joinShiftedUnit x.s x.t x.β
  have hb : |((V.level2 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.invLogPow 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hBetaApprox.1, hBetaApprox.2]
  have h₁ := hS a hK hDep5 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.invLogPow 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    field_simp [hK.eventually_lam_pos.ne', (hK.prime_pow_real_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_real_pos 4) (hK.pow_mono2 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.invLogPow 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK hDep5 _ (V.val x) _ (V.agreeOn x) _ _ _ _ h₁).1 hle le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace BoundedExpressionReduction

theorem norm_centered_bool_indicator_le_one2 (A : LocalExpansionData) (T : A.M.Sub Unit) : norm2 (Filtration2.indicator2 T).centerByFirstMoment ≤ 1 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have h₁ := Filtration2.norm_centerByFirstMoment_le hm (Filtration2.indicator2 T)
  have h₂ : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 := (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 h₂)

theorem coordinate_bound_two_of_admissible {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) {z : ι → K.C → ℤ} (hz : a.IsAdmissibleExtension z) :
    HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end BoundedExpressionReduction

open BoundedExpressionReduction

theorem bounded_expression_reduction : uniformityInputReduction := by
  intro hBaseTransfer hFiltrationLaws hStageInput hJointConclusion A n ι _ _ K dep τ a hK hS V z x hz hx hAtomCount
  have additionLawsExistIff := hFiltrationLaws K hK
  have hBase2 := hBaseTransfer K.S a.F
  obtain ⟨hGenerated, hIndexWeightEq, hRep⟩ := hJointConclusion a hK hS V x hx hAtomCount
  have hIndicatorCondition : K.TowerSandwichBounds (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) :=
    (additionLawsExistIff.ind 1 _ 0 hGenerated hIndexWeightEq hK.rho_one_le_and_coe (additionLawsExistIff.mono 0 1 0 additionLawsExistIff.zero zero_le_one)).1
  have hMoved := additionLawsExistIff.mv (a.mv z)⁻¹ _ hIndicatorCondition.1
  have hmid := hMoved.2.2.2.2 hIndicatorCondition
  have hinv := ((hStageInput K).2 dep z 0).2.2.1
  have hNegStage := ((hStageInput K).2 dep (-z) 0).2.2.2.1.1
  have hIndicatorFiltration : K.S.HasModApproxInvariantApprox a.F (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    hBase2.mono _ _ _ _ _ _ _ (hRep 1) le_rfl (by linarith [hK.piBound2.1])
      (mul_le_mul_of_nonneg_right (hK.pow_mono2 (by norm_num)) hK.mu_nonneg)
  have hMoveTransfer := hBase2.move (pairedCoordinateShear K dep z) (pairedCoordinateShear K dep (-z)) (a.mv z) _ _ _ _ _ a.hCoordFamily.1
    (a.hAdapted9 z (coordinate_bound_two_of_admissible a hz)) hNegStage hinv hIndicatorFiltration
  have htop := a.top _ _ hmid (by positivity) hMoveTransfer
  have hvol : (A.bracket2 a.q).relativeVolume (a.mv z • a.Λ) = 0 := (A.height_smul_origin_fixed a.q (a.mv z) a.Λ).1.trans a.volume3
  have h₃ := K.S.additionLawsExistIff.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.additionLawsExistIff.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.latticeValue z (x.eval V.val) =
      -A.localFiltrationValue a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) := by
    rw [← h₁]
    simp [LocalGeodesicModel.latticeValue]
  have hn : norm2 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)).centerByFirstMoment ≤ 1 := by
    rw [hMoved.2.1, Filtration2.centerByFirstMoment_smul, normOf_smul]
    simpa using norm_centered_bool_indicator_le_one2 A (x.eval V.val)
  have hIndexJ := hK.j_pos
  have e₁ : K.invLogPow 10 * K.J * norm2 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)).centerByFirstMoment ≤
      K.invLogPow 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.errorBound_pos 10).le hIndexJ.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.invLogPow 4 * K.J := by
    have := hK.prime_pow_real_pos 15
    have := hK.prime_pow_real_pos 4
    simp only [ValueContext.invLogPow, ValueContext.lam, Nat.cast_one]
    field_simp
  have e₃ : K.invLogPow 10 + K.invLogPow 4 + K.invLogPow 40 ≤ K.invLogPow 2 := by
    linarith [hK.errorBound_antitone (i := 3) (j := 10) (by norm_num), hK.errorBound_antitone (i := 3) (j := 4) (by norm_num),
      hK.errorBound_antitone (i := 3) (j := 40) (by norm_num), hK.hundred_mul_invLogPow_le (i := 2) (j := 3) (by norm_num),
      hK.errorBound_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hIndexJ.le
  rw [hΨ]
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
