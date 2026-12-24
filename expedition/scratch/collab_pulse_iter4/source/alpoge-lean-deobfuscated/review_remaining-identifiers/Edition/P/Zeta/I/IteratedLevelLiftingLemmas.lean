/- Reading edition
Proves identities for partition elements, orthogonality under scaling, capacity
monotonicity and projection distance and Gram bounds, then assembles the iterated lifting
theorem.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.F.FilterAuxiliaryScaleExistence
public import P.Zeta.D.DyadicModulusLifting
public import P.Zeta.F.FilterPowerOfTwoModuliTransfer
public import P.Zeta.S.SignedExpansionProjection
public import P.Zeta.I.InjectivityModuloPowersOfTwo
public import P.Zeta.E.EntropyBoundForEncodings
public import P.Zeta.L.LowDigitAbsorption
public import P.ZeroEstimates.S.ScaleNonnegativityAndAdmissibleMono
public import P.Zeta.F.FilterEntropyToFamilyEstimate
public import P.Zeta.F.FilterParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ZetaTheory.Filter.Approximation12

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ]

theorem partitionElement_eq_top {X : SampleDomain → Γ} {B : SignedDigitExpansion} (hB : B.Is X) : partitionValue W X = B.top W := by
  unfold partitionValue SignedDigitExpansion.top
  rw [show Setoid.ker X = B.coord3 from hB]

theorem smul_top_add_neg_eq_zero (B : SignedDigitExpansion) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.neg2 W = 0 := by
  rw [← smul_box, box_comm, DigitPartitions.neg_box_top2, MetricCone.smul_zero2]

theorem orthogonal_smul_left {n n' z : W.M.F} (h : MetricCone.Orthogonal2 n n' z) (θ : ℝ≥0) : MetricCone.Orthogonal2 (θ • n) (θ • n') z := by
  unfold MetricCone.Orthogonal2 at *
  rw [inner_smul_right2, inner_smul_right2, ← mul_add, h, mul_zero]

theorem orthogonal_smul_right {n n' z : W.M.F} (h : MetricCone.Orthogonal2 n n' z) (a : ℝ≥0) : Orthogonal2 n n' (a • z) := by
  unfold MetricCone.Orthogonal2 at *
  rw [inner_smul_left2, inner_smul_left2, ← mul_add, h, mul_zero]

theorem tagCapacity_mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : isModuliDominated K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem shift_neg_add_partition_eq {X : SampleDomain → Γ} {B : SignedDigitExpansion} (hB : B.Is X) {y : W.M.F} (hy : Invariant2 X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.neg2 W) ⊞₂ θ • partitionValue W X = y := by
  have hYOnB : B.On2 y := Invariant2.on hy (show B.coord3 ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.coord3 from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.neg2 W = 0 := smul_top_add_neg_eq_zero B θ
  have hy' : MetricCone.Orthogonal2 (θ • B.top W) (θ • B.neg2 W) y := orthogonal_smul_left (DigitPartitions.orthogonal_top_neg hYOnB) θ
  have hn : MetricCone.Orthogonal2 (θ • B.top W) (θ • B.neg2 W) (θ • B.neg2 W) :=
    orthogonal_smul_right (orthogonal_smul_left (DigitPartitions.orthogonal_top_neg (SignedDigitExpansion.on_top (W := W) B).2) θ) θ
  rw [partitionElement_eq_top hB, MetricCone.Orthogonal2.box_assoc2 h0 hy' hn, ← smul_box, DigitPartitions.neg_box_top2, MetricCone.smul_zero2, MetricCone.box_zero]

theorem dist_proj_shift_le {X : SampleDomain → Γ} {B : SignedDigitExpansion} (hB : B.Is X) {y : W.M.F} (hy : Invariant2 X y) (θ : ℝ≥0) :
    dist y (stabilizerProj X (y ⊞₂ θ • B.neg2 W) ⊞₂ θ • partitionValue W X) ≤
      dist (y ⊞₂ θ • B.neg2 W) (stabilizerProj X (y ⊞₂ θ • B.neg2 W)) := by
  calc dist y (stabilizerProj X (y ⊞₂ θ • B.neg2 W) ⊞₂ θ • partitionValue W X)
      = dist ((y ⊞₂ θ • B.neg2 W) ⊞₂ θ • partitionValue W X) (stabilizerProj X (y ⊞₂ θ • B.neg2 W) ⊞₂ θ • partitionValue W X) := by
        rw [shift_neg_add_partition_eq hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.neg2 W) (stabilizerProj X (y ⊞₂ θ • B.neg2 W)) + dist (θ • partitionValue W X) (θ • partitionValue W X) :=
        dist_box_eq_of_compatible _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem gram_proj_le {X : SampleDomain → Γ} (hX : Uniform2 X) {B : SignedDigitExpansion} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    pairing2 (stabilizerProj X (y ⊞₂ θ • B.neg2 W)) (partitionValue W X) ≤
      -pairing2 y (B.neg2 W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.neg2 W) (stabilizerProj X (y ⊞₂ θ • B.neg2 W)) := by
  set u := y ⊞₂ θ • B.neg2 W with hu
  have hF : partitionValue W X = B.top W := partitionElement_eq_top hB
  have hPartitionNormEqSqrt : norm2 (partitionValue W X) = Real.sqrt (H X) := by
    rw [← normFromZero_partitionElement_sq (W := W) hX.1, Real.sqrt_sq (normOf_nonneg _)]
  have e0 : B.top W ⊞₂ B.neg2 W = 0 := by rw [box_comm]; exact DigitPartitions.neg_box_top2 B
  have h1 : pairing2 u (partitionValue W X) + pairing2 u (B.neg2 W) ≤ 0 := by
    have := inner_box_left_of_compatible u (B.top W) (B.neg2 W)
    rw [e0, inner_zero_right2, ← hF] at this
    exact this
  have p1 := DigitPartitions.orthogonal_top_neg (SignedDigitExpansion.on_top (W := W) B).2
  have p2 := DigitPartitions.orthogonal_top_neg (SignedDigitExpansion.on_top (W := W) B).1
  unfold MetricCone.Orthogonal2 at p1 p2
  have d : pairing2 (B.top W) (B.top W) = H X := by rw [inner_self, ← hF, normFromZero_partitionElement_sq hX.1]
  have c : pairing2 (B.neg2 W) (B.top W) = pairing2 (B.top W) (B.neg2 W) := inner_comm _ _
  have hnn : pairing2 (B.neg2 W) (B.neg2 W) = H X := by linarith
  have h2 : pairing2 (B.neg2 W) y + θ * H X ≤ pairing2 (B.neg2 W) u := by
    have := inner_box_left_of_compatible (B.neg2 W) y (θ • B.neg2 W)
    rw [inner_smul_right2, hnn] at this
    exact this
  have h3 : pairing2 (partitionValue W X) (stabilizerProj X u) - pairing2 (partitionValue W X) u ≤ norm2 (partitionValue W X) * dist (stabilizerProj X u) u := inner_sub_le_norm_mul_dist _ _ _
  rw [inner_comm (partitionValue W X) (stabilizerProj X u), inner_comm (partitionValue W X) u, hPartitionNormEqSqrt, dist_comm] at h3
  rw [inner_comm (B.neg2 W) y, inner_comm (B.neg2 W) u] at h2
  linarith

end ZetaTheory.Filter.Approximation12

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem iterated_level_lift (hH : BandApproximantExists) (hR : PerturbationDistanceBound) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, complementWeight v * ∑ i : Fin m,
          AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (tetrahedralNumber m : ℝ) * indicatorWeight + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (gridLiftInt (uncurryFinset E) N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt (uncurryFinset E) N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      TransferCertificate.ControlledApprox (simplexFamily (w := w) (uncurryFinset E) N ϖ R)
          (TransferCertificate.reweight ((5 * m : ℕ) : ℝ≥0) id (truncatedSimplexFamily (uncurryFinset E) N ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) ∧
        ∀ X : SampleDomain → weightedSimplex (uncurryFinset E) N, Uniform2 X →
          pairing2 ((truncatedSimplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X) (partitionValue w.A.toEquivariantModel X) ≤
            5 * κ * (tetrahedralNumber m : ℝ) * indicatorWeight + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              PrimePowerApproximation.lowDigitSum sc 6 := by
  obtain ⟨boxExponent, relationDegreeBound, hB⟩ := dyadic_cone_lift_le hH
  obtain ⟨CP, cP, hP⟩ := transfer_from_pow_two_moduli hH hR
  obtain ⟨exponentI, cI, hI⟩ := exists_aux_pow_two_scale hH (relationDegreeBound + cP)
  obtain ⟨massExponent, massConstant, hM⟩ := mass_le_one
  obtain ⟨c₀, hc₀⟩ := DigitAbsorption.lowDigitSum_six_absorbs CP
  refine ⟨boxExponent + CP + exponentI + massExponent, relationDegreeBound + cP + cI + massConstant + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl logTwoSteps hS E hreg hEstimateAux hinj radius9 hAbsBound hLogBound2 R hR1 hSqBound
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hVarpiThetaPowLeR : ∀ C' : ℕ, C' ≤ boxExponent + CP + exponentI + massExponent → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (nnreal_mul_pow_mono ϖ hOneLeTheta h) hR1
  set maxBound : ℝ := max radius9 1 with hMaxBoundDef
  have hMaxBound3 : ∀ x α, |(gridLiftInt (uncurryFinset E) N x α : ℝ)| ≤ maxBound := fun x α => le_trans (hAbsBound x α) (le_max_left _ _)
  have hLogMaxBoundLeThetaSq : Real.log maxBound ≤ Θ ^ 2 := by
    rcases le_total radius9 1 with h | h
    · rw [hMaxBoundDef, max_eq_right h, Real.log_one]; positivity
    · rw [hMaxBoundDef, max_eq_left h]; exact hLogBound2
  have hOneLeMaxBound : 1 ≤ maxBound := le_max_right _ _
  obtain ⟨sc', g', k, hEPrime, hω, hT, hG, -, -, hn', hβ', hOneLeExp, hExpAux, hUpper, hQBound, hCast, hSmoothAt, hQAux, htRange, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) maxBound hOneLeMaxBound hLogMaxBoundLeThetaSq
  have hOneLeT : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_T]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBetaPrime : 1 ≤ g'.β := le_trans (one_le_pow₀ hOneLeT) hEPrime.width_params_exist.2.2.2.1
  have hOneLeBetaMulT : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le hOneLeBetaPrime hOneLeT
  have hBetaTPowMono : ∀ a : ℕ, a ≤ relationDegreeBound + cP → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (relationDegreeBound + cP) :=
    fun a h => pow_le_pow_right₀ hOneLeBetaMulT h
  have hPowScaleSpec : ∀ a : ℕ, a ≤ relationDegreeBound + cP → isModuliDominated ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => Approximation12.tagCapacity_mono hQBound (by positivity) (hBetaTPowMono a h)
  have hMaxMulPowLeTwoPow : ∀ a : ℕ, a ≤ relationDegreeBound + cP → ∀ i, maxBound * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (hBetaTPowMono a h) (by positivity)) (hCast i)
  have hYPowMulPowLeTwoPow : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (cP * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.hYNonneg3 _)) (hSmoothAt i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega))
    (uncurryFinset E) hinj maxBound hMaxBound3 hLogMaxBoundLeThetaSq R (hVarpiThetaPowLeR boxExponent (by omega)) hSqBound sc' g' (hEPrime.mono (by omega)) hω hT hG hβ'
    hOneLeExp hExpAux k (hPowScaleSpec relationDegreeBound (by omega)) hQAux (hMaxMulPowLeTwoPow relationDegreeBound (by omega)) hUpper J
  have hPResult := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega))
    (uncurryFinset E) hinj maxBound hMaxBound3 hLogMaxBoundLeThetaSq R (hVarpiThetaPowLeR CP (by omega)) hSqBound sc' g' hn' (hEPrime.mono (by omega)) hω hT hG hβ'
    hOneLeExp hExpAux k (hPowScaleSpec cP (by omega)) hQAux (hMaxMulPowLeTwoPow cP (by omega)) hUpper hYPowMulPowLeTwoPow htRange J _ hbelow
  have hTwiceMaxLtTwoPow : 2 * maxBound < (2 : ℝ) ^ sc'.n := by
    have hOneLeTPowTwenty : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * maxBound < 4 * maxBound * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := TwoPowReduction.encode_mod_two_pow_injective (n := sc'.n) hinj hMaxBound3 hTwiceMaxLtTwoPow
  have hLowDigitSumEq : PrimePowerApproximation.lowDigitSum sc' 5 = PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; rw [hT]
  obtain ⟨hScaleEstimate, hSizeEstimate⟩ := hc₀ _ (by omega) sc Θ hS.theta_ge_hundred hS.baseLe2
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : SampleDomain → weightedSimplex (uncurryFinset E) N, Uniform2 X → ∃ B : SignedDigitExpansion, B.Is X ∧
      (truncatedSimplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X =
        stabilizerProj X ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.neg2 w.A.toEquivariantModel) ∧
      dist ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.neg2 w.A.toEquivariantModel)
        (stabilizerProj X ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.neg2 w.A.toEquivariantModel)) ≤
        4 * (20 * PrimePowerApproximation.lowDigitSum sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := ExpansionProjection.exists_expansion_dist_proj_le (w := w) hι hPResult X hX
    rw [hLowDigitSumEq] at hd
    exact ⟨B, hBX, signedStep_eq hBX ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, hCut3, hd⟩ := key X hX
    show dist ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X)
      ((truncatedSimplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel X) ≤ PrimePowerApproximation.lowDigitSum sc 6
    rw [hθ, hCut3]
    exact le_trans (Approximation12.dist_proj_shift_le hBX ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).fix X hX) _)
      (hd.trans hScaleEstimate)
  · obtain ⟨B, hBX, hCut3, hd⟩ := key X hX
    rw [hCut3]
    have h1 := Approximation12.gram_proj_le hX hBX ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) E hreg hEstimateAux
      R (hVarpiThetaPowLeR massExponent (by omega)) hSqBound X hX B hBX
    have hHXNonneg : 0 ≤ H X := entropy_nonneg X
    have hHXLogBound : H X ≤ κ * (m + 1) * Real.log (3 * maxBound) := EntropyEstimate.entropy_le_log_three_bound hinj hOneLeMaxBound hMaxBound3 X hX
    have hLogBound : Real.log (3 * maxBound) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
    have hLogNonneg : 0 ≤ Real.log (3 * maxBound) := Real.log_nonneg (by linarith)
    have hHXThetaBound : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxBound) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 hLogBound hLogNonneg (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hHXThetaBound
    have h3 := hSizeEstimate (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end ZetaTheory.Filter
