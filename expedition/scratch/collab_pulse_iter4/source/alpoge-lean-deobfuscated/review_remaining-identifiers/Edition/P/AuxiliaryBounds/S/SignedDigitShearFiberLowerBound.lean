/- Reading edition
Constructs integral lifts of shear matrices, bounds their reduction height budget, and
derives a lower bound for the squared norm of a generic support fiber.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
import P.AuxiliaryBounds.R.RationalReductionNormSandwich
import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.SignedDigitPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

private theorem intMatrixCast_apply2 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    intMatrixCast K t i l = (t i l : K) := by
  simp [intMatrixCast]

private def integerShear2 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def shearIntegralSupport (w : Setup2) {k : ℕ} (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)
    (hg : ∀ v, D.g v = shear6 (c v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) : ArithmeticModel.IntegralSupportData w.A k where
  toData2 := D
  mappedLift v := integerShear2 (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [intMatrixCast_apply2]
    fin_cases i <;> fin_cases l <;> simp [integerShear2, shear6]
  one v := by simp [integerShear2, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [integerShear2]

private theorem shear_height_budget_le_quarter (w : Setup2) {ω : PrimeWeights2} {k : ℕ} (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)
    (hg : ∀ v, D.g v = shear6 (c v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * reductionHeightBudget w.d (shearIntegralSupport w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hCardNe2 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXGeFiveHundred : 500 ≤ X := by rw [hX]; nlinarith only [hCardNe2, hS]
  have hKMulLeX : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have hTLeX : T ≤ X := by
    have := hKMulLeX T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hCardNe2, hT]
  have hKLeX : (k : ℝ) ≤ X := by
    have := hKMulLeX 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have hRadNonneg : (0 : ℝ) ≤ (D.degree2 : ℝ) := Nat.cast_nonneg _
  have hRadLeX : (D.degree2 : ℝ) ≤ X := by
    have h1 : (D.degree2 : ℝ) ≤ k * R := by
      unfold LocalModels.Data2.degree2
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (hKMulLeX R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have hSumNonneg : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.D_nonneg (hfin v)
  have hSumLeX : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (hKMulLeX B hB0 (by linarith only [hR1, hT]))
  have hOneLeH : (1 : ℝ) ≤ ((shearIntegralSupport w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (shearIntegralSupport w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have hHLe : ((shearIntegralSupport w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hLogBound28 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hLogHLe : Real.log ((shearIntegralSupport w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hOneLeH]) hHLe
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    linarith only [h1, h2, h3, hKLeX]
  have hLogProdLe : Real.log (2 * ((shearIntegralSupport w c D hg hfin).H : ℝ) * (D.degree2 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hRadNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hOneLeH])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHLe, hRadLeX, hXGeFiveHundred]
  have hE : reductionHeightBudget w.d (shearIntegralSupport w c D hg hfin) = 2 * (D.degree2 : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.degree2 : ℝ) ^ 2 * Real.log (2 * ((shearIntegralSupport w c D hg hfin).H : ℝ) * (D.degree2 : ℝ))) := rfl
  have hXNonneg : 0 ≤ X := by linarith only [hXGeFiveHundred]
  have hA : (D.degree2 : ℝ) ^ 2 * Real.log (2 * ((shearIntegralSupport w c D hg hfin).H : ℝ) * (D.degree2 : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hLogProdLe (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRadNonneg hRadLeX 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.degree2 : ℝ) ^ 2 *
      Real.log (2 * ((shearIntegralSupport w c D hg hfin).H : ℝ) * (D.degree2 : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, hSumLeX]
  have hB1 : reductionHeightBudget w.d (shearIntegralSupport w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.degree2 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.degree2 : ℝ) ≤ 2 * X by linarith only [hRadLeX])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have hPolyLe : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [hXGeFiveHundred]
    have hX2LeX5 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [hXGeFiveHundred]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, hX2LeX5, h5]
  have hX7LeX80 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [hXGeFiveHundred]) (by norm_num)
  rw [div_le_iff₀ ω.lambda_pos2]
  linarith only [hB1, hPolyLe, hX7LeX80, hΛ]

theorem genericFiber_norm_sq_lower_bound (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    (k : ℝ) ^ 2 * selfPairingSum n b - 2 * k * positiveProfileGap n (b none) (b (some (.inr j))) -
        (shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * scale12 * T + 10 * scale12 ^ 2 * T + 1) ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  classical
  have hCardNe2 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hOmegaProp := ω.lambda_pos2
  have hB0 : 0 ≤ B := le_trans (w.d.D_nonneg (hfin ⟨0, by omega⟩)) (hD _)
  set E := shearIntegralSupport w c D hg hfin with hEDef11
  have hRatioLe : 2 * reductionHeightBudget w.d E / ω.Λ ≤ 1 / 4 :=
    shear_height_budget_le_quarter w c D hg hfin hT hk (by nlinarith only [hScaledSqLeR]) hB0 hR hD hLogBound28 hΛ
  have hEvents : ω.ForMostGoodPrimes (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
        dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.forMostGoodPrimes_finset_conj _ _ _ fun v _ => hCover18 v
  have hSumLtOne : ε + ∑ _v : Fin k, ε + 2 * reductionHeightBudget w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, hRatioLe, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hRatioLe, h0]
  obtain ⟨P, hPIn, ⟨hinj, hPProp⟩, hPrimeSpec⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hMostPrimes3 hEvents)
      (reduction_norm_sandwich w.additionLawsExistIff ω E).2) hSumLtOne
  have hPGeSeven : 7 ≤ (P : ℕ) := ω.primeGe P hPIn
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hSmulMem, hPSpec⟩ := hExistsApproximation P hPIn
  have hFirstErrorNonneg : 0 ≤ e₁ :=
    le_trans dist_nonneg (hPProp ⟨0, by omega⟩ (Finset.mem_univ _) hSmulMem hPSpec)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hImageEq18
  have hCInj : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hCardNPrime : N'.card = k := by
    rw [hImageEq18, Finset.card_image_of_injective _ hCInj]
    simp
  have hStep := shear_estimate_of_windowed_gap (w.sys P hPGeSeven) j b N' w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hn P hPIn) hcard hb hLowerBound17
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (hPrimeCondition3 P hPIn)⟩) hint
    (by simp [hImageEq18]) (by rw [hCardNPrime]; exact hk) (by rw [hCardNPrime]; exact hEval13) hlo hlh hhi hSmulMem hPSpec.1
  obtain ⟨hcong, hnorm, hVanishAux, -⟩ := hStep
  set x := shearedFieldElement (w.sys P hPGeSeven) n b hSmulMem none (some (.inr j)) with hxDef
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algClosureZMod P) := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)
  let nd : Fin k → OnePoint (algClosureZMod P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp hCInj
  have hVanish : ∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, AuxiliaryTheory.PrimeCoordinates.embed2, evalFirstRow, LocalModels.point2, hEDef11, shearIntegralSupport, integerShear2]
  let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.restrictValue P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.restrictValue P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [hImageEq18, Finset.map_eq_image, Finset.image_image]
    rfl
  have hRhoInfty := hPrimeSpec nd hnd hVanish z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at hRhoInfty
  let zc : OnePoint (algClosureZMod P) → (w.core P).W'.M.F := fun t => extendByZeroAtInfinity2 x (Function.invFun ρ t)
  let z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).shiftIncrement (zc t)
  have hZEq : ∀ v, z' (nd v) = (w.core P).shiftIncrement (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).shiftIncrement (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hZEqCore : ∀ v, z' (nd v) =
      w.coneSum2 P n b (rowShear2 hSmulMem none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [hZEq, Setup2.conePoint_eq_core_shift w P hPGeSeven]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have hNonnegAux : 0 ≤ scale12 := by linarith only [hScaleLarge]
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  have hx0 : norm2 (x 0) ≤ scale12 * T := by
    have hF : (fun o α => rowShear2 hSmulMem none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => hSmulMem α o := by
      funext o α
      simp [rowShear2]
    have h1 := Cone.norm_cone_sum_le (w.sys P hPGeSeven) hb (ϱ := scale12.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hNonnegAux).2 (hLowerBound17 α 0 μ)) hPSpec.1
    have hXZeroEq : x 0 = Cone.coneSum2 (w.sys P hPGeSeven) n b fun o α => hSmulMem α o := by
      rw [hxDef, shearedFieldElement, hF]
    rw [hXZeroEq]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hNonnegAux]
    refine mul_le_mul_of_nonneg_left ?_ hNonnegAux
    have hNMulLogPNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P hPIn) hNMulLogPNonneg hTNonneg
      _ = T := Real.sqrt_mul_self hTNonneg
  have hxs : ∀ s, norm2 (x s) ≤ scale12 * T := by
    intro s
    have e : norm2 (x s) = norm2 (x 0) :=
      (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have hLimitNormLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * (scale12 * T) := by
    have h1 := dist_supportFiberLimit_le (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [supportFiberLimit_zero] at h1
    calc norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, scale12 * T := Finset.sum_le_sum fun v _ => by
          rw [hZEq]
          show norm2 _ ≤ _
          rw [((w.core P).pushforward_gram_and_norm_from_zero (x (c v)) 0).2]
          exact hxs _
      _ = k * (scale12 * T) := by simp
  have hdist : dist (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := dist_supportFiberLimit_le _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, hZEqCore v]
          exact hPProp v (Finset.mem_univ _) hSmulMem hPSpec
      _ = k * e₁ := by simp
  have hNormEq : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) = norm2 (AuxiliaryTheory.PrimeCoordinates.fibreInterp (P : ℕ) N' (extendByZeroAtInfinity2 x) OnePoint.infty) := by
    have hhom : supportFiberLimit (P : ℕ) (N'.map ρ) z' s0 = (w.core P).shiftIncrement (supportFiberLimit (P : ℕ) (N'.map ρ) zc s0) :=
      supportFiberLimit_map (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).size2 Unit)
    rw [hhom, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
    rfl
  have hSupportBounds : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (hPrimeCondition3 P hPIn)⟩
  have hLift := (placeSums_eq_of_support (p := (P : ℕ)) w.uniform_zilber_pink_of_reduction b hb hSupportBounds).1
  have hPairLemma := pairSum_eq_of_support (p := (P : ℕ)) w.uniform_zilber_pink_of_reduction (b none) (b (some (.inr j))) (hb _) (hb _)
    (hSupportBounds none) (hSupportBounds _)
  have hTermNonneg : 0 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold shearErrorBound entropyScale
    positivity
  have hL : (k : ℝ) ^ 2 * selfPairingSum n b - 2 * k * positiveProfileGap n (b none) (b (some (.inr j))) ≤
      norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := hVanishAux OnePoint.infty
    rw [hCardNPrime, hLift, hPairLemma, ← hNormEq] at h
    exact h
  have hLimitNormSqLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 + 1 := hRhoInfty
  have hNormNonneg : 0 ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) := normOf_nonneg _
  have ha0 : 0 ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) := normOf_nonneg _
  have hLimitNormApprox : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have hKMulErrorNonneg : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) hFirstErrorNonneg
  have hsq : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [hLimitNormApprox]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0))]
  have hLimitNormMulErrorLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (scale12 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right hLimitNormLe hKMulErrorNonneg
  have hpos : 0 ≤ (k : ℝ) ^ 2 * scale12 * T * (98 * e₁ + 300) := by positivity
  have hSqNonneg : 0 ≤ scale12 ^ 2 * T := by positivity
  linarith only [hL, hsq, hLimitNormMulErrorLe, hLimitNormSqLe, hTermNonneg, hpos, hSqNonneg]

end ZeroEstimates.SignedDigitPairing
