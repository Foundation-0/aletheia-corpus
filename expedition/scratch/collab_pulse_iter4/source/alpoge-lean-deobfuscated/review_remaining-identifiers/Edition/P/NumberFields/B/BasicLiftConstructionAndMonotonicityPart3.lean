/- Reading edition
Combines single-coordinate and zero-weight lift constructions with monotonicity,
restriction to supported rows, and extension along injective coordinate maps.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4
import P.Arithmetic.W.WittCoordinateLawAssemblyPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace BasicLiftProperties

variable {A : LocalExpansionData} {n : ℕ}

theorem epsilon_nonneg3 (L : LiftParameters A n) : 0 ≤ L.ε := by
  unfold LiftParameters.ε
  positivity

theorem h_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.h := by
  have hJNonneg : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftParameters.h
  positivity

theorem mu_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.levelBounds3.2.2.1

theorem witt_representation_mono (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsWittRepresentation Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsWittRepresentation Z w a y e' p' m' := by
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim2)),
    fun P hP hPMem10 => ⟨(hq P hP hPMem10).1, fun E hE => ((hq P hP hPMem10).2 E ?_).trans he⟩⟩
  unfold ModApprox at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftParameters A n} (hL : L.ParameterConditions) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hDataZ
  obtain ⟨y, ⟨compatibility_of_successive_data, hYCondition, hYSpec⟩, hr⟩ := h Z hDataZ
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨compatibility_of_successive_data, hYCondition, hYSpec.trans hD⟩, witt_representation_mono _ hr (mul_le_mul_of_nonneg_right hc' (epsilon_nonneg3 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (mu_nonneg hL))⟩

theorem topPath (hp : ModelPointGeometry) (L : LiftParameters A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (hw : ∀ P, IsFrameAtPrime P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨LocalExpansionData.isFiniteBasic.topPath, LocalModels.IsIntegerStep.mono PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero (Nat.zero_le _),
    by simp [A.D_zero]⟩, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hMetricAux := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : hRelation3 L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [hRelation3, blockMinGramForm]
  rw [h0, normOf_eq_zero] at hMetricAux
  have hEvalZero : A.restrictValue P 0 = 0 := normOf_eq_zero.1 (by rw [LocalExpansionData.norm_reduce]; exact normOf_eq_zero.2 rfl)
  rw [hMetricAux, hEvalZero, dist_self]
  simp

theorem lift_of_injective_reindex (hp : ModelPointGeometry) {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hDataZ
  obtain ⟨y, hy, hr⟩ := h Z hDataZ
  refine ⟨y, hy, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPMem10 => ⟨(hq P hP hPMem10).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP hPMem10).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP hPMem10).2 E hE

theorem coordinateVectors (hm : FrameApproximationLawsHold) {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoordPolynomial) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, tripleForm w' α v = tripleForm w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hDataZ : JointLawApproximation (Z' ∘ f) z 0 := by
    have := ArithmeticCore.E.witt_coordinate_laws.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hDataZ
  refine ⟨y, hy, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPMem10 => ?_⟩
  have off : IsAdapted (renameFamily2 1 (Z' ∘ f)) (map_mem2 (fun v => v ∘ f) Z') 0 := by
    change PrimeCoordinates.prob (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [PrimeCoordinates.prob]
  have hPrecomp : IsRowFormPullback (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP hPMem10)).carry Z' _ w' 1 0 (fun α => hDataZ.1 α) off hPrecomp

theorem single_coordinate_lift_of_base (hf : WittRepresentationTransfer) (hb : CoordinateShiftProfileEstimates) {L : LiftParameters A n} (hL : L.ParameterConditions) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hDataZ
  obtain ⟨y, R, ⟨compatibility_of_successive_data, -, hy⟩, hr⟩ := hB j Z hDataZ
  have hπ : 0 < L.π := hL.piBound2.1
  have hPiCondition : L.S.StructuralData Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.piBound2.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.piBound2.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hDataZ).1 L.S (fun _ => hz) P hP
    unfold ModApprox at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.IsWittRepresentation Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact witt_representation_mono _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [h_nonneg hL]
  have off : IsAdapted (renameFamily2 1 (map_mem2 id Z)) Z L.π := by
    change PrimeCoordinates.prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [PrimeCoordinates.prob] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.sizes2.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos compatibility_of_successive_data hD hrep hPiCondition
    (fun α => hDataZ.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.piBound2.2.2.2.2.1) hsum
  refine ⟨y', hy', witt_representation_mono _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [mu_nonneg hL]

end BasicLiftProperties

theorem basic_lift_properties_of_inputs : representationConsequence := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BasicLiftProperties.single_coordinate_lift_of_base hf hb hL z hz hB j, fun z w =>
    ⟨BasicLiftProperties.topPath hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BasicLiftProperties.mono hL h hD hc, fun f hf ha => BasicLiftProperties.lift_of_injective_reindex hp h f hf ha,
        fun f z' w' hf hz hw => BasicLiftProperties.coordinateVectors hm h f z' w' hf hz hw⟩⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
