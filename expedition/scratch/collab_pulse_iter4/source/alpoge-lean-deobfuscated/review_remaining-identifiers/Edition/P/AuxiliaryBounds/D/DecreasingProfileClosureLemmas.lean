/- Reading edition
Proves closure properties of decreasing profiles under sums, monotone compositions,
gluing, and iterated bounds, together with size parameter consequences such as n·log P ≤
S.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.I.IntegerShearBranchingData
public import P.ZeroEstimates.T.ThresholdIterateBasicProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.NodalReductionStatement
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem profileParams_of_bounds {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasUniformProfileBounds ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem iterateBound_le_quarter {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (thresholdProfile γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [thresholdProfile]
  rw [Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)]
  exact ThresholdIteration.iterateBound_le_quarter (hγ μ) he N i

theorem isDecreasingProfile_iterateBound {γ : ℝ → ℝ} (hGammaMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, thresholdProfile γ e N i μ = 0) : IsDecreasingProfile n (thresholdProfile γ e N) := by
  refine ⟨fun i => (ThresholdIteration.measurable_iterate hGammaMeasurable e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact iterateBound_le_quarter hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (ThresholdIteration.iterate_antitone he N (Nat.le_succ i))

theorem sizeParams_log_bound {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : SizeParams ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨hLogBound28, affine_height_le_projection_add_const⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [affine_height_le_projection_add_const P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := hLogBound28

theorem size_params_of_depth_le {ω : PrimeWeights2} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : SizeParams ω S n (fun _ : Unit => q)) :
    SizeParams ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨hLogBound28, affine_height_le_projection_add_const⟩ := hq α
  refine ⟨hLogBound28, fun P hP => le_trans ?_ (affine_height_le_projection_add_const P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem size_params_of_between {ω : PrimeWeights2} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : SizeParams ω S n (fun _ : Unit => q₀))
    (h₁ : SizeParams ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    SizeParams ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem isDecreasingProfile_comp_monotone {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (hFMeasurable3 : Measurable F) : IsDecreasingProfile n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => hFMeasurable3.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem isDecreasingProfile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) :
    IsDecreasingProfile n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem isDecreasingProfile_glue (j : ℕ) (lo hi : ℝ) : IsDecreasingProfile j (glue2 j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold glue2
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold glue2
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold glue2
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold glue2
    rw [if_neg (by omega)]

end ZeroEstimates.NodalReductionStatement
