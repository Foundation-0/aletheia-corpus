/- Reading edition
Defines dependencies among slope estimates and proves logarithmic house and norm
inequalities, global height transfer, block Gram distance bounds, and a cone metric
estimate.
-/

import P.NumberFields.I.IntervalModelsOverFrobeniusData
import P.NumberFields.A.AdmissibleRescalingClass
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

namespace ArithmeticCore.NumberFields.SlopeEstimates

def ModelBoundsFromWittCounts : Prop := WittHomCountBounds → ForMostGoodPrimesLawsHold
def LogHouseAndNormEstimates : Prop := LogNormAndHouseBounds
def SlopeEstimateImplication : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2
def BlockGramDistanceBounds : Prop := WeightedBoundEstimates
def ModelPointGeometryReduction : Prop := ModelPointGeometry
def RepresentationTransportReduction : Prop := FrameApproximationLawsHold
def CoordinateShiftProfileReduction : Prop := CoordinateShiftProfileEstimates
def ScaledSumProfileReduction : Prop := ScaledSumProfileEstimates
def CommonPrimeTransferReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → WeightedPairingAndNormEstimates
def RepresentationDistanceReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → FrameApproximationLawsHold → RepresentationDistanceTransfer
def BoundedIntegerReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → GenericFiberReductionEstimate
def RowShearReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → GenericFiberReductionEstimate → RowShearEstimates
def ModularInputReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → NearFixedApproxLawsHold
def EquivariantRenamingReduction : Prop := EquivariantRenamingTransfer
def LevelStepLiftingReduction2 : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → EquivariantRenamingTransfer → LevelStepLifting2
def IteratedLevelLiftingReduction : Prop := HeightTransfer2 → LevelStepLifting2 → IteratedLevelLifting
def CenteredDistanceComparisonReduction : Prop := BusemannDistance
def DirectSumRepresentationReduction : Prop := ModelPointGeometry → FrameApproximationLawsHold → localApproxSumStatement
def ConeHalvingDistanceBound : Prop := midpointContractionStatement
def RecursiveScaleBounds : Prop := preliminaryHeightsStatement
def ModelExistenceFromWittCounts : Prop := WittHomCountBounds → IntervalModelExistenceOverFrobenius

end ArithmeticCore.NumberFields.SlopeEstimates

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open scoped NumberField BigOperators
open NumberField ArithmeticCore.HeightElimination

namespace LogNormAndHouseBounds

variable {F : Type} [Field F] [NumberField F]

theorem log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem max_one_pos2 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_max_one_le_iff (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (max_one_pos2 t)

theorem max_one_mul_le_mul_max_one {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (max_one_pos2 a).le)

theorem log_house_mul_le14 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  unfold logHouse
  rw [← Real.log_mul (max_one_pos2 _).ne' (max_one_pos2 _).ne']
  refine Real.log_le_log (max_one_pos2 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (max_one_mul_le_mul_max_one (house_nonneg _))

theorem log_house_add_le4 (x y : 𝓞 F) : logHouse (x + y) ≤ logHouse x + logHouse y + 1 := by
  unfold logHouse
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (max_one_pos2 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (max_one_pos2 _) (max_one_pos2 _)).ne',
          Real.log_mul (max_one_pos2 _).ne' (max_one_pos2 _).ne']
    _ ≤ _ := by linarith

theorem log_house_neg5 (x : 𝓞 F) : logHouse (-x) = logHouse x := by
  unfold logHouse
  push_cast
  simp only [house, map_neg, norm_neg]

theorem abs_norm_le_house_pow_finrank (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem log_norm_nonneg (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (log_max_one_nonneg _) (Nat.cast_nonneg _)

theorem log_norm_le_log_house (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold logNorm2 ArithmeticCore.integerLogHeight logHouse
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (max_one_pos2 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (abs_norm_le_house_pow_finrank (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem logNorm_le_of_dvd {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : logNorm2 x ≤ logNorm2 y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold logNorm2 ArithmeticCore.integerLogHeight
  refine div_le_div_of_nonneg_right (Real.log_le_log (max_one_pos2 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem log_house_int_cast_le_of_abs_le_exp (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    logHouse (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold logHouse
  rw [log_max_one_le_iff, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem degreeErrorConstant_nonneg : 0 ≤ degreeErrorConstant F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold degreeErrorConstant logRootDiscriminant
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem log_house_sum_le2 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, logHouse (f i) ≤ X) : logHouse (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_max_one_le_iff _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold logHouse
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (max_one_pos2 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem log_house_prod_le_card_mul {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, logHouse (f i) ≤ X) : logHouse (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, logHouse (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := log_house_int_cast_le_of_abs_le_exp (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [log_house_mul_le14 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end LogNormAndHouseBounds

open LogNormAndHouseBounds in
theorem log_house_laws_hold : LogHouseAndNormEstimates := by
  intro F _ _ x y
  exact ⟨log_norm_nonneg x, log_norm_le_log_house x, log_house_mul_le14 x y, log_house_add_le4 x y, log_house_neg5 x,
    fun hy hxy => logNorm_le_of_dvd hy hxy, fun N X hX hN => log_house_int_cast_le_of_abs_le_exp N hX hN,
    degreeErrorConstant_nonneg, fun f X hX hf => ⟨log_house_sum_le2 f hX hf, log_house_prod_le_card_mul f hf⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates

end

section

open scoped NNReal BigOperators
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem prime_log_sum_bound_smul {g : Nat.Primes → ℝ} {X : ℝ} (h : logWeightedSumBound g X) {k : ℝ}
    (hk : 0 ≤ k) : logWeightedSumBound (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_log_sum_bound_mono {g : Nat.Primes → ℝ} {X X' : ℝ} (h : logWeightedSumBound g X) (hX : X ≤ X') :
    logWeightedSumBound g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem global_height_reduction : SlopeEstimateImplication := by
  intro mk A n S y y' hy hy'
  obtain ⟨hYAdmissible, ly, hYBound⟩ := hy
  obtain ⟨hOtherYAdmissible, hOtherYStep, hOtherYBound⟩ := hy'
  have hc := S.additionLawsExistIff.nonneg
  have hR : (1 : ℝ) ≤ S.depth5 := by exact_mod_cast S.one_le
  have hη := S.inv_sq_pos
  obtain ⟨hcol, hdist, hip⟩ := S.additionLawsExistIff.box.box y y' S.depth5 S.one_le hYAdmissible hOtherYAdmissible ly hOtherYStep
  have hDYNonneg := A.D_nonneg hYAdmissible
  have hDOtherYNonneg := A.D_nonneg hOtherYAdmissible
  have hDBoxNonneg := A.D_nonneg (hYAdmissible.box hOtherYAdmissible)
  have hLogDoubleWidthLe : Real.log (2 * S.depth5) ≤ 2 * S.depth5 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hWidthLogBound : S.c₀ * S.depth5 * Real.log (2 * S.depth5) ≤ S.sizeLogCost := by
    calc S.c₀ * S.depth5 * Real.log (2 * S.depth5) ≤ S.c₀ * S.depth5 * (2 * S.depth5) := by gcongr
      _ = S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost]; ring
  have hErrorNonneg : 0 ≤ S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost]; positivity
  have hX : logWeightedSumBound (fun ℓ => A.B.mapVector ℓ y y') (2 * S.Db + S.sizeLogCost) := prime_log_sum_bound_mono hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have hRadicandPos : 0 < 8 * (S.depth5 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.depth5 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).bound_of_rel hdist (prime_log_sum_bound_smul hX (k := 8 * S.depth5) (by positivity)) hRadicandPos
  have m₃ := (mk S).bound_of_rel hip (prime_log_sum_bound_smul hX (k := 4 * S.depth5) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.depth5 * (2 * S.Db + S.sizeLogCost)) / (8 * S.depth5 * S.η) =
        2 * (2 * S.Db + S.sizeLogCost) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.depth5 * (2 * S.Db + S.sizeLogCost)) / (4 * S.depth5 * S.η) =
        2 * (2 * S.Db + S.sizeLogCost) / S.η := by
      field_simp
    rw [e₈, e₄, IntervalDimensionModel.levelBounds3, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have hSqrtTermSq : S.translateWitt ^ 2 = 8 * (S.depth5 : ℝ) * S.η := Real.sq_sqrt hRadicandPos.le
    have hSqrtTermNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.reduceFiltration P y) (y := A.reduceFiltration P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [MetricCone.pairing2, LocalExpansionData.norm_reduce] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') ^ 2 + S.translateWitt ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hSqrtTermNonneg]

end ArithmeticCore.NumberFields.SlopeEstimates

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

variable {A : LocalExpansionData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_same_block_abs_mul (S : IntervalDimensionModel A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma gram_self_le_sum_sq_sum_abs (S : IntervalDimensionModel A n) (c : σ × Fin n → ℝ) :
    blockMinGramForm S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.kappa_nonneg3
  have step : blockMinGramForm S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold blockMinGramForm
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold blockMinGram
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hMinLe : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hMinLe ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hMinLe hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_same_block_abs_mul S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma block_distance_sq_le (S : IntervalDimensionModel A n) (a b : σ × Fin n → ℝ≥0) :
    weightDist S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := gram_self_le_sum_sq_sum_abs S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.kappa_nonneg3; positivity
  unfold weightDist
  by_cases h0 : 0 ≤ blockMinGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma block_distance_zero_le (S : IntervalDimensionModel A n) (a : σ × Fin n → ℝ≥0) :
    weightDist S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.kappa_nonneg3
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : weightDist S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (block_distance_sq_le S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma block_distance_self (S : IntervalDimensionModel A n) (a : σ × Fin n → ℝ≥0) : weightDist S a a = 0 := by
  simp [weightDist, blockMinGramForm]

theorem block_gram_distance_bounds : BlockGramDistanceBounds := fun S _ _ _ a b =>
  ⟨block_distance_sq_le S a b, block_distance_zero_le S a, block_distance_self S a⟩

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory MetricCone

theorem common_prime_transfer : CommonPrimeTransferReduction := by
  intro hLink hMetric hPAux A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := hLink S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.exists_of_lt_card (L.and (L.and hR hR') (hMetric S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.reduceFiltration P y) (S.point2 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.reduceFiltration P y') (S.point2 w b P E) ≤ e' := h2.2 E hE
  have hENonneg : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hPAux S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, hma, hRadius⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.upper_companion P).M.F, |norm2 x - norm2 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hMassOne : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have hNormSub : |norm2 y - weightDist S a 0| ≤ e := by
    rw [← A.norm_reduce P y, ← hna]
    exact (key _ _).trans d1
  have hIntegralZero : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.point2 w u P E).firstMoment = 0 →
      dist (A.reduceFiltration P x) (S.point2 w u P E) ≤ c → |x.firstMoment| ≤ c := fun x c u hu hx => by
    have t := Filtration2.abs_firstMoment_sub_le_dist hMassOne (A.reduceFiltration P x) (S.point2 w u P E)
    rw [A.degree_reduce, hu, sub_zero] at t
    exact t.trans hx
  have hIntegralA := hIntegralZero y e a hma d1
  have hIntegralB := hIntegralZero y' e' b hmb d2
  have hReductionDistLe : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (A.lipschitz_reduce P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, hNormSub, hIntegralA⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.point2 w a P E) (S.point2 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hReduce := A.inner_le_inner_reduce P y y'
    rw [Filtration2.inner_centerByFirstMoment (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass2), ← hRadius]
    have hInnerYY := abs_inner_sub_le_norm_mul_dist (A.reduceFiltration P y) (A.reduceFiltration P y') (S.point2 w b P E)
    have hInnerBA := abs_inner_sub_le_norm_mul_dist (S.point2 w b P E) (A.reduceFiltration P y) (S.point2 w a P E)
    rw [inner_comm (S.point2 w b P E) (A.reduceFiltration P y), inner_comm (S.point2 w b P E) (S.point2 w a P E), hnb] at hInnerBA
    rw [A.norm_reduce] at hInnerYY
    have hg : 0 ≤ weightDist S b 0 := Real.sqrt_nonneg _
    have m1 : norm2 y * dist (A.reduceFiltration P y') (S.point2 w b P E) ≤ e' * norm2 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (normOf_nonneg _)
    have hScaledDist : weightDist S b 0 * dist (A.reduceFiltration P y) (S.point2 w a P E) ≤ e * weightDist S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have hMulLe : e' * norm2 y ≤ e' * (weightDist S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hNormSub).2]) hENonneg
    have hFirstMomentProdLe : |y.firstMoment * y'.firstMoment| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hIntegralA hIntegralB (abs_nonneg _) ((abs_nonneg _).trans hIntegralA)
    have hFirstAbsBounds := abs_le.1 hInnerYY
    have hAbsBound := abs_le.1 hInnerBA
    have hAbsBoundY := abs_le.1 hFirstMomentProdLe
    rw [abs_le]
    constructor <;> nlinarith [hFirstAbsBounds.1, hFirstAbsBounds.2, hAbsBound.1, hAbsBound.2, hAbsBoundY.1, hAbsBoundY.2]
  · have hc : A.reduceFiltration P y.centerByFirstMoment = (A.reduceFiltration P y).centerByFirstMoment := by
      rw [show y.centerByFirstMoment = y.translate2 (-y.firstMoment) from rfl, A.reduce_translate, ← A.degree_reduce P y]
      rfl
    have hz : (S.point2 w a P E).centerByFirstMoment = S.point2 w a P E := by
      rw [show (S.point2 w a P E).centerByFirstMoment = (S.point2 w a P E).translate2 (-(S.point2 w a P E).firstMoment) from rfl, hma,
        neg_zero]
      simp
    rw [← A.norm_reduce P y.centerByFirstMoment, hc, ← hna, ← hz]
    exact (key _ _).trans ((Filtration2.dist_centerByFirstMoment_le hMassOne _ _).trans d1)

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

theorem cone_halving_distance_bound : ConeHalvingDistanceBound := by
  intro X _ _ _ y z r e hr hd hRadiusCondition he
  have hDistZeroLe : norm2 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq_norm_sq_sub_inner, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - norm2 y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - norm2 y), sq_nonneg (e ^ 2 / r)]

end ArithmeticCore.NumberFields.SlopeEstimates

end

end
