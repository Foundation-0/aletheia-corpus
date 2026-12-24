/- Reading edition
Shows adapted shears yield local factor networks for sheared weights, then transfers these
to frame conditions on transformed filtration steps with error 1/Q³², assembling the
resulting reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem local_network_of_adapted_renaming (hR : UniversalLocalFactorNetworkLaws) (hF : ShearFrameLaws) {a : LocalGeodesicModel K dep τ} (hK : K.Admissible6)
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
