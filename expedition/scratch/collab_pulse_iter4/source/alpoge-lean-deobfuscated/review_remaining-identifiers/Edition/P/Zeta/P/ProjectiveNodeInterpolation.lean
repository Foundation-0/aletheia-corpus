/- Reading edition
Defines reduction of coprime integer pairs to the projective line and node-indexed frame
values, then combines pushed family estimates to bound the fibre interpolation at an
admissible point.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.S.SaturatedLiftPrimeReduction
public import P.Zeta.S.SaturatedLiftTransferCertificate
public import P.Zeta.S.ScaledStackTransferCertificate
public import P.Zeta.F.FullRegimeScaledStack
public import P.Zeta.C.ControlledApproxFromPrimewiseCloseness
public import P.Zeta.E.ErrorLevelArithmetic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate Classical

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def projectivePoint2 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def nodeInterpValues {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → IntegralProjectivePoint) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • nodeFrameSum P n (weightedRowProfile (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem interpolated_family_full {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (hKLe13 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hCoordBounds3 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (hTLeG2 : (t : ℝ) ≤ sc.G) (R : ℕ) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → IntegralProjectivePoint)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, IsDecreasingProfile sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (hLogBound28 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.VanishingWeights sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, HasUniformBoundedApproximation (StructuralData.smul (c i) (pushNodeFamily Q' (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i)))) (R / t) o) :
    Full2.HasPrimewiseApproximation sc (sc.τ / sc.T)
      (averagedStructuralData hν pt t R fun i => StructuralData.smul (c i) (pushNodeFamily Q' (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν i))) (nodeInterpValues P sc.n ν nd t c ρ₀ g E)
          (projectivePoint2 (P : ℕ) pt))
      (PrimePowerApproximation.lowDigitSum sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨hScaleBound, hScaleAux, -, -, -, -⟩ := Approximation15.error_level_chain_bounds hScaled8
  have hTPos4 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hCardNe2 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hONonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have h6 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos4.le _
  have hCert2 : ∀ i, TransferCertificate.HasUniformPathApproximation (StructuralData.smul (c i) (pushNodeFamily Q' (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    Approximation15.scaled_stack_transfer_cert hScaled8 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (hLogBound28 i) hnm
  have hXEstimate := Approximation15.saturated_lift_prime_dist_le hScaled8 hν hk hKLe13 hCoeffBound15 hCoordBounds3 t htT hTLeG2 R hRLe11 hΛ _ ho hCert2 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have hIndexEstimate := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    pushed_family_full_valuation hScaled8 (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (hLogBound28 i) hnm X hX
  have hLowDigitSumEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => PrimePowerApproximation.lowDigitSum sc 5) _ hIndexEstimate
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hLowDigitSumEstimate hXEstimate) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 :=
      mul_le_mul_of_nonneg_right hKLe13 (Real.rpow_nonneg hTPos4.le _)
    linarith
  · rintro P - ⟨h4, hinj, hDistEstimate⟩ E hE hESpec
    have hReductionDistBound : ∀ i, dist (w.A.restrictValue P ((pushNodeFamily Q' (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i))).Y X))
        ((w.core P).shiftIncrement (nodeFrameSum P sc.n (weightedRowProfile (ρ₀ i) (g i)) E (nd i))) ≤ PrimePowerApproximation.lowDigitSum sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE hESpec
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • nodeFrameSum P sc.n (weightedRowProfile (ρ₀ i) (g i)) E (nd i) with hy
    have hEvalEqSmulY : ∀ v, nodeInterpValues P sc.n ν nd t c ρ₀ g E (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν i)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [nodeInterpValues, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.restrictValue P ((StructuralData.smul (c v) (pushNodeFamily Q' (nd v) (ρ₀ v) (weightedStackFamily (ρ₀ v) (J v)))).Y X))
        ((w.core P).shiftIncrement (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 := by
      intro v
      have hCLeTPow : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.restrictValue P (c v • (pushNodeFamily Q' (nd v) (ρ₀ v) (weightedStackFamily (ρ₀ v) (J v))).Y X))
        ((w.core P).shiftIncrement (c v • nodeFrameSum P sc.n (weightedRowProfile (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [AuxiliaryTheory.ArithmeticModel.reduce_smul, (w.core P).pushforward_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul hCLeTPow (hReductionDistBound v) dist_nonneg (Real.rpow_nonneg hTPos4.le _)
    have hsum : ∑ v, dist (w.A.restrictValue P ((StructuralData.smul (c v) (pushNodeFamily Q' (nd v) (ρ₀ v) (weightedStackFamily (ρ₀ v) (J v)))).Y X))
        ((w.core P).shiftIncrement (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTwiceSumDistBound : 2 * (∑ v, dist (w.A.restrictValue P ((StructuralData.smul (c v) (pushNodeFamily Q' (nd v) (ρ₀ v) (weightedStackFamily (ρ₀ v) (J v)))).Y X))
        ((w.core P).shiftIncrement (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5) := by
      rw [div_le_iff₀ hCardNe2]
      linarith
    have hTwentyDivTLe : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) hTPos4 htT
    have hDivRewrite : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have hTenDivTEq : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (hDistEstimate y _ hEvalEqSmulY) ?_
    beta_reduce
    linarith

theorem interpolated_family_combined {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (hKLe13 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hCoordBounds3 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (hTLeG2 : (t : ℝ) ≤ sc.G) (R : ℕ) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → IntegralProjectivePoint)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, IsDecreasingProfile sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (hLogBound28 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.VanishingWeights sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (hOBound4 : o ≤ 1 / 100) (ho : ∀ i, HasUniformBoundedApproximation (StructuralData.smul (c i) (pushNodeFamily (fun _ => q₀) (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, IsDecreasingProfile sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.VanishingWeights sc q₀ (a' α)) (δ₀ : ℝ)
    (hNormConst3 : sc.ω.ForMostGoodPrimes (1 / 8) fun P => ∀ E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν i))) (nodeInterpValues P sc.n ν nd t c ρ₀ g E)
          (projectivePoint2 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • nodeFrameSum P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    ControlledApprox (averagedStructuralData hν pt t R fun i => StructuralData.smul (c i) (pushNodeFamily (fun _ => q₀) (nd i) (ρ₀ i) (weightedStackFamily (ρ₀ i) (J i))))
      (StructuralData.smul c' (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)) (δ₀ + PrimePowerApproximation.lowDigitSum sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, hConstPowLe, hNumericalBound, hTPowSevenBound, hDigitMono⟩ := Approximation15.error_level_chain_bounds hScaled8
  have hTPos4 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hCardNe2 : 0 < k := by omega
  have hONonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, hCardNe2⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_nonneg hTPos4.le _
  have h6 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos4.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have hOneLeQZero : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.hundred_le_T])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, hCardNe2⟩ α := by
      have h1 := hQ ⟨0, hCardNe2⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (hLogBound28 ⟨0, hCardNe2⟩ α)
  have hS := interpolated_family_full (Q' := fun _ => q₀) hScaled8 hν hk hKLe13 hCoeffBound15 hCoordBounds3 t htT hTLeG2 R hRLe11 hΛ nd hnd c ρ₀ hc hst hg
    hnm hLogBound28 J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := Approximation15.scaled_stack_full_regime_cert hScaled8 q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have hCert2 := fun i => Approximation15.scaled_stack_transfer_cert (Q' := fun _ => q₀) hScaled8 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (hLogBound28 i) hnm
  have hScaleEstimate := Approximation15.saturated_lift_transfer_cert hScaled8 hν hk hKLe13 hCoeffBound15 hCoordBounds3 t htT hTLeG2 R hRLe11 _ ho hCert2
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tauPos hTPos4
  have hTauDivTLeTau : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tauPos.le (by linarith [sc.hundred_le_T])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos4]
    linarith
  have hε : PrimePowerApproximation.lowDigitSum sc 6 + 10 * o + PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 / 2 := by linarith
  have hN := Approximation15.controlled_approx_of_primewise_close hScaled8 hΛ hτ hTauDivTLeTau hnm hq hlq hScaleEstimate hTR hε hS hTS hNormConst3
  refine (hN X hX).trans ?_
  have hDivRewrite : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end ZetaTheory.GradedFlag
