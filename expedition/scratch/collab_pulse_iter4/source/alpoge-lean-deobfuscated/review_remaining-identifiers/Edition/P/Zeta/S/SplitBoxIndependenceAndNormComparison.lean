/- Reading edition
Proves injectivity and independence for two complementary box components and bounds the
transformed family norm by a comparison norm plus an explicit error.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.C.CarryBitsAndShearAdditivity
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.SplitBoxComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {σ Pl Rest : Type}

theorem box_parts_injective (e : PairDecomposition Pl Rest σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.nonLowerPart B, e.maskedBox B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [PairDecomposition.nonLowerPart, PairDecomposition.maskedBox] at h1 h2
  by_cases hα : e.isLower α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem box_parts_independent [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : SampleDomain → Box q') (hX : Uniform2 X) :
    Indep (fun o => e.nonLowerPart (X o)) (fun o => e.maskedBox (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.isLower α) (fun α => ZMod (q' α))
  have hU : Uniform2 fun o => f (X o) := Locality.nondegenerate_comp_equiv hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (nondegenerate_pair_iff.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [PairDecomposition.nonLowerPart]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [PairDecomposition.maskedBox]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem transformed_norm_le_comparison_norm {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (hALeTwo2 : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn5 : 1 ≤ Hn) (hIndexJ : 4 ≤ J) (hModulusSeparation : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (hVarpiNonneg2 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : StructuralData w (Box q)) (X : SampleDomain → Box (e.scaledModuli a q)) (hX : Uniform2 X) :
    norm2 ((e.transformedShearFamily hν wi t R ha y).Y X) ≤
      norm2 ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.transformedFamily2 (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := norm_regularize_le (w := w) 1 e.nonLowerPart e.maskedBox (box_parts_injective e)
    (reweight 1 (e.rescalingCarryClass a wi) (comap2 (e.ex a wi) (e.ex_balanced ha wi)
      (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.transformedFamily2 (ν v) y))) X hX
    (box_parts_independent e X hX)
  have hF : norm2 (partitionValue w.A.toEquivariantModel fun o => e.rescalingCarryClass a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.rescalingCarryClass a wi (X o)) := hX.1.comp (e.rescalingCarryClass a wi)
    have hsq := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hL
    have hH := e.entropy_ternaryCarries_le ha hALeTwo2 hw hwH hOneLeHn5 hIndexJ X hX hModulusSeparation
    rw [← hϖ] at hH
    have h0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel fun o => e.rescalingCarryClass a wi (X o)) := normOf_nonneg _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hVarpiNonneg2, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change norm2 ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.transformedFamily2 (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.rescalingCarryClass a wi (X o)) ≤ _
  refine (EventMeasure.norm_box_le_add _ _).trans ?_
  rw [normOf_smul]
  simp only [NNReal.coe_one, one_mul]
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.SplitBoxComparison
