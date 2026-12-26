/- Reading edition
Constructs finite approximating points with controlled height, norm, and reductions.
Bounds a height ratio by one quarter, then combines these to obtain a lower bound on a
squared-norm energy increment.
-/

module

public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.AuxiliaryBounds.R.RationalReductionNormSandwich
public import P.AuxiliaryBounds.M.MaskedTransferEstimate
public import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
public import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
public import P.AuxiliaryBounds.R.RationalNearPartitions
public import P.AuxiliaryBounds.I.IntegerPointNearPartition
public import P.AuxiliaryBounds.S.ShiftedEntropyAndExtensionEnergyGap

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels
variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

private theorem exists_finite_approx_point {T scale12 lo : ℝ} (hT : 100 ≤ T) (hScaleLarge : 100 ≤ scale12) (hlo : 1 ≤ lo)
    (hLoLe9 : lo ≤ scale12) {Γ : Type} {Y : SampleDomain → Γ} (hY : Loc Y) (hH : AuxiliaryTheory.PrimeCoordinates.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.isFiniteBasic x' ∧ IsIntegerStep x' (shearGridSize scale12 T) ∧
      dist x' (lo.toNNReal • partitionValue w.A.toEquivariantModel Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * scale12 * (2 * T + 1) ∧
      norm2 x' ≤ scale12 * √(2 * T) + 3 ∧ ∀ P, dist (w.A.restrictValue P x') (lo.toNNReal • partitionValue (w.A.res P) Y) ≤ 3 := by
  have hTPos : (0 : ℝ) < T := by linarith
  have hSqrtTwoTSq : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have hHeightLe39 : AuxiliaryTheory.PrimeCoordinates.H Y ≤ √(2 * T) ^ 2 := by rw [hSqrtTwoTSq]; exact hH
  have hSqrtTwoTMulLoPos : 0 < √(2 * T) * lo := by positivity
  have hLogBound28 : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos hSqrtTwoTMulLoPos
  have hceil : scale12 ^ 2 * T ^ 2 ≤ (shearGridSize scale12 T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (shearGridSize scale12 T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ scale12 ^ 2 := by nlinarith
    have h4 : 40 * scale12 ^ 2 * T + 3 ≤ scale12 ^ 2 * T ^ 2 := by
      have hLinearLeTSq : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have hThreeLeScaleSq : 3 ≤ scale12 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hLinearLeTSq (sq_nonneg scale12)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, hYAux, hYBound, hYEstimate⟩ :=
    exists_integer_point_near_scaled_partition (A := w.A) (d := w.d) w.additionLawsExistIff hY hσ hHeightLe39 hlo hR₀
  have hLoToNNReal : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, hYBound, ?_, ?_, hYEstimate⟩
  · have hSqrtBound : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ scale12 * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : norm2 (lo.toNNReal • partitionValue w.A.toEquivariantModel Y) ≤ scale12 * √(2 * T) := by
      rw [MetricCone.normOf_smul, hLoToNNReal]
      have hF : norm2 (partitionValue w.A.toEquivariantModel Y) ^ 2 = AuxiliaryTheory.PrimeCoordinates.H Y := normFromZero_partitionElement_sq hY
      have hF0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel Y) := MetricCone.normOf_nonneg _
      have hFs : norm2 (partitionValue w.A.toEquivariantModel Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul hLoLe9 hFs hF0 (by linarith)
    have hYDistTriangle := dist_triangle y (lo.toNNReal • partitionValue w.A.toEquivariantModel Y) 0
    simp only [norm2] at hYDistTriangle hn ⊢
    linarith

private theorem exists_integral_support_of_shears {m : ℕ} (pointFamily : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, pointFamily.g v = shear6 (cs v))
    (hfin : ∀ v, w.A.isFiniteBasic (pointFamily.z v)) {T : ℝ} (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticModel.IntegralSupportData w.A m, E.toData2 = pointFamily ∧ (∀ v, E.mappedLift v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let mappedLift : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let coeffBound : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨ArithmeticModel.IntegralSupportData.mk pointFamily mappedLift ?_ ?_ hfin coeffBound ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [mappedLift, shear6, intMatrixCast]
  · intro v
    simp [mappedLift, Matrix.det_fin_two]
  · intro v
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have hWitness : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [mappedLift] <;> omega
  · simp [coeffBound]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | hNonzero
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup _ hNonzero (fun v => (cs v).natAbs)
      rw [hWitness]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact hLogBound28 v

private theorem height_ratio_le_quarter {m k : ℕ} (E : ArithmeticModel.IntegralSupportData w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : PrimeWeights2}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (hRLe22 : ∀ v, (E.R v : ℝ) ≤ R) (hDStandard : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (hLogHLe : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * reductionHeightBudget w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have hKRealNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hHundredLeY : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hHundredLeX : 100 ≤ X := by linarith
  have hXPos : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have hKAddOneLeX : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hTotalRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hTotalRadiusCastEq : (E.degree2 : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [LocalModels.Data2.degree2]
  have hTotalRadiusLeX : (E.degree2 : ℝ) ≤ X := by
    calc (E.degree2 : ℝ) = ∑ v, (E.R v : ℝ) := hTotalRadiusCastEq
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => hRLe22 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have hBAddTermLeYFourth : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) hHundredLeY 2
    have hYLeSq : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have hSumDLeXFifth : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => hDStandard v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans hKAddOneLeX) hBAddTermLeYFourth hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have hHundredXLeXSq : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right hHundredLeX hXPos.le
  have hRadiusLogTermLe : 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ 2000 * (E.degree2 : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.degree2 with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hpos
      have hHeightLe39 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have hLogTwoLeOne := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.degree2 by linarith)
      have hTSqLe6 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ X ^ 6 := by
    have hRadiusSqLeXSq : (E.degree2 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hTotalRadiusNonneg hTotalRadiusLeX 2
    have h4 : 2000 * (E.degree2 : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.degree2 : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.degree2 : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have h6 : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have hAuxBound23 : reductionHeightBudget w.d E ≤ 2 * X ^ 7 := by
    unfold reductionHeightBudget
    calc 2 * (E.degree2 : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2))
        ≤ 2 * (E.degree2 : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have hXPowEightyPos : 0 < X ^ 80 := by positivity
  have hLambdaPos : 0 < ω.Λ := lt_of_lt_of_le hXPowEightyPos hΛ
  rw [div_le_iff₀ hLambdaPos]
  have hSixteenLeXPowSeventyThree : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hXSeventhNonneg : 0 ≤ X ^ 7 := by positivity
  have hXSeventhMulLeEighty : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left hSixteenLeXPowSeventyThree hXSeventhNonneg
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] AuxiliaryTheory.GrowthScaleModels.instFactPrimeValNat_p AuxiliaryTheory.GrowthScaleModels.instNeZeroNatHPowValPrime_p

theorem energy_increment_ge (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (hVNoneEq : V none = lift2 X)
    (hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', determinedBy (V (some (.inr b'))) T₁) (v' : ℤ) (hLogVLe : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.ForMostGoodPrimes ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (hNonzero25 : prob (fun ω => lift2 (shift2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lift2 X ω + v' * V (some (.inr j)) ω) ≤ gatherBound) :
    ∃ x' : w.A.M.F, w.A.isFiniteBasic x' ∧ IsIntegerStep x' (shearGridSize scale12 T) ∧
      dist x' (lo.toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      norm2 x' ^ 2 ≤ shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ frame6 : LocalModels.Data2 w.A.M (k + 1), (∀ v : Fin k, frame6.g v.castSucc = D.g v) →
        (∀ v : Fin k, frame6.z v.castSucc = D.z v) → (∀ v : Fin k, frame6.R v.castSucc = D.R v) →
        frame6.g (Fin.last k) = shear6 v' → frame6.z (Fin.last k) = x' → frame6.R (Fin.last k) = shearGridSize scale12 T →
        2 * k * lo * (totalWeight5 n (b none) + profileMassSum n (fun a : σ₀ => b (some (.inl a)))) -
            shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          norm2 (frame6.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  classical
  generalize hScaleDef6 : ((k : ℝ) + 2) * (R + B + T + 100) = pairMap2 at hΛ
  set Y : SampleDomain → ZMod N × Nodes := fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with hYDef
  obtain ⟨hXAux, hTPairAux⟩ := ExtensionStepEnergy.shift_loc_and_entropy_le (by linarith only [hT]) X T₀ T₁ hNondegData
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN hCardLe35
  obtain ⟨x', hXPrimeProp, hXPrimeData, hXPrimeAux, hXPrimeBound, hXPrimeEstimate, hXPrimeConclusion⟩ :=
    exists_finite_approx_point w hT hScaleLarge hlo (hlh.trans hhi) hXAux hTPairAux
  have hFiveLeKAddTwo : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have hEpsLtOne : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul hFiveLeKAddTwo h (by norm_num) (by linarith only [hFiveLeKAddTwo])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (hCover18 ⟨0, by omega⟩) hEpsLtOne
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  have hXPrimeNormSqLe : norm2 x' ^ 2 ≤ shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have hSqrtBound : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
    have h1 : norm2 x' ≤ scale12 * T + 3 := by
      have := mul_le_mul_of_nonneg_left hSqrtBound (by linarith only [hScaleLarge] : (0 : ℝ) ≤ scale12)
      linarith only [hXPrimeEstimate, this]
    have h2 : norm2 x' ^ 2 ≤ (scale12 * T + 3) ^ 2 := pow_le_pow_left₀ (normOf_nonneg x') h1 2
    have hf : 0 ≤ entropyScale (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * gatherBound) (3 * T ^ 2) := Real.sqrt_nonneg _
    have hNineLeKSq : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (scale12 * T) ^ 2 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold shearErrorBound
      have hTSqLe6 : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * entropyScale (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * gatherBound) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le hTSqLe6 hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ scale12 ^ 2 * T ^ 2)
      have e : (scale12 * T) ^ 2 = scale12 ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (scale12 * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * scale12 * T := by
      have h5 := mul_le_mul hNineLeKSq (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ scale12 * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scale12 * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (scale12 * T)) := by ring
      rw [e]
      linarith only [h6, hA1]
    have h7 : 0 ≤ 10 * scale12 ^ 2 * T := by positivity
    have hScaleTAddThreeSq : (scale12 * T + 3) ^ 2 = (scale12 * T) ^ 2 + 6 * (scale12 * T) + 9 := by ring
    unfold shearErrorBudget
    linarith only [h2, e1, e2, hScaleTAddThreeSq, h7]
  refine ⟨x', hXPrimeProp, hXPrimeData, hXPrimeAux, hXPrimeNormSqLe, ?_⟩
  intro frame6 hGEq hValNe hRLe22 hgl hZ hRadius3
  set extendedCoeffs : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have hGExtendedEq : ∀ v, frame6.g v = shear6 (extendedCoeffs v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', hGEq, hg]) v
  have hZFinite : ∀ v, w.A.isFiniteBasic (frame6.z v) := fun v =>
    Fin.lastCases (by simpa [hZ] using hXPrimeProp) (fun v => by simpa [hValNe] using hfin v) v
  have hLogCoeffLeTSq : ∀ v, Real.log (1 + |(extendedCoeffs v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using hLogVLe) (fun v => by simpa [hcs'] using hLogBound28 v) v
  have hB0 : 0 ≤ B := (DegreeTheory.D_nonneg w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have hScaleSqLeScaledTSq : scale12 ^ 2 ≤ scale12 ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hScaleLeR : scale12 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ scale12 ^ 2 * T ^ 2 := by positivity
                         linarith
  have hRadiusLeR : ∀ v, (frame6.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [hRadius3]
      have := Nat.ceil_lt_add_one (show 0 ≤ scale12 ^ 2 * T ^ 2 by positivity)
      unfold shearGridSize; linarith
    | cast v => rw [hRLe22]; exact hR v
  have hDZBound : ∀ v, w.d.D (frame6.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [hZ]
      have : 2000 * scale12 * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [hValNe]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨integralData2, hEAux, hIntegralAux2, hIntegralBound, hIntegralEstimate⟩ := exists_integral_support_of_shears w frame6 extendedCoeffs hGExtendedEq hZFinite hLogCoeffLeTSq
  obtain ⟨integralData, hEAux2, hIntegralAux, -, -⟩ := exists_integral_support_of_shears w D c hg hfin hLogBound28
  have hAuxBound23 := height_ratio_le_quarter w integralData2 le_rfl hT hR1 (fun v => by rw [← hEAux] at hRadiusLeR; exact hRadiusLeR v)
    (fun v => by rw [← hEAux] at hDZBound; exact hDZBound v) hB0 hIntegralBound hIntegralEstimate (hScaleDef6 ▸ hΛ)
  have hct := reduction_norm_sandwich w.additionLawsExistIff ω integralData2
  have hMostGoodIntegral := (reduction_norm_sandwich w.additionLawsExistIff ω integralData).1
  have M2 := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => hCover18 v)
  have hMostGood := PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hMostPrimes3 M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, hPrimeFamily⟩, hPrimeV⟩, hPrimeCt⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω hMostGood (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [hAuxBound23, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hIntCastOnePoint : ∀ u : ℤ, ((u : algClosureZMod P) : OnePoint (algClosureZMod P)) = AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (FibreInterpolation.embedding_intCast P u).symm
  have hCoeffMapInjective : Function.Injective (FibreInterpolation.intLiftPoints P c) := fun a a' h => by
    simp only [FibreInterpolation.intLiftPoints, hIntCastOnePoint] at h
    exact hPc (OnePoint.coe_injective ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h))
  have hCoeffMapNeVPrime : ∀ u, FibreInterpolation.intLiftPoints P c u ≠ ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) := fun u h => by
    simp only [FibreInterpolation.intLiftPoints, hIntCastOnePoint] at h
    exact hPrimeV u (OnePoint.coe_injective ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h))
  have hExtendedMapInjective : Function.Injective (ExtensionStepEnergy.liftPointsWithLast P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [ExtensionStepEnergy.liftPointsWithLast, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hCoeffMapNeVPrime u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [ExtensionStepEnergy.liftPointsWithLast, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hCoeffMapNeVPrime u)
      | cast u' => simp only [ExtensionStepEnergy.liftPointsWithLast, Fin.lastCases_castSucc] at h; rw [hCoeffMapInjective h]
  have hExtendedMapEqCast : ∀ v, ExtensionStepEnergy.liftPointsWithLast P c v' v = ((extendedCoeffs v : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [ExtensionStepEnergy.liftPointsWithLast, hcs']
    | cast u => simp [ExtensionStepEnergy.liftPointsWithLast, hcs', FibreInterpolation.intLiftPoints]
  have hLiftVanishExtended : ∀ v, evalFirstRow (integralData2.mappedLift v) (LocalModels.point2 (ExtensionStepEnergy.liftPointsWithLast P c v' v)) = 0 := by
    intro v
    rw [hExtendedMapEqCast, hIntegralAux2]
    simp [evalFirstRow, LocalModels.point2]
  have hLiftVanishCoeff : ∀ v, evalFirstRow (integralData.mappedLift v) (LocalModels.point2 (FibreInterpolation.intLiftPoints P c v)) = 0 := by
    intro v
    rw [hIntegralAux]
    simp [evalFirstRow, LocalModels.point2, FibreInterpolation.intLiftPoints]
  obtain ⟨E, hE⟩ := hExistsApproximation P hP
  refine ExtensionStepEnergy.normSq_gap_lower_bound w j b V c D P hP v' hT (hn P hP) hcard hb hScaleLarge hLowerBound17 he₁ hsupp hPrimeCondition3 hint hk
    hEval13 hlo hlh hhi hV ⟨E, hE⟩ hτ hTauLeErr hCardErrLeHalf he₀ hPc hPrimeV (fun v => hPrimeFamily v (Finset.mem_univ v)) X T₀ T₁ hNondegData hN
    hCardLe35 hCardSecondLe hVNoneEq hVLeft hV₁ hNonzero25 x' (hXPrimeConclusion P) frame6 hValNe hZ ?_ ?_
  · intro z hz
    have h := hPrimeCt (ExtensionStepEnergy.liftPointsWithLast P c v') hExtendedMapInjective hLiftVanishExtended z (fun v => by rw [hz v, ← hEAux]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [LocalModels.Data2.h, hEAux] using h
  · intro z hz
    have h := hMostGoodIntegral P (FibreInterpolation.intLiftPoints P c) hCoeffMapInjective hLiftVanishCoeff z (fun v => by rw [hz v, ← hEAux2]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [LocalModels.Data2.h, hEAux2] using h

end ZeroEstimates
