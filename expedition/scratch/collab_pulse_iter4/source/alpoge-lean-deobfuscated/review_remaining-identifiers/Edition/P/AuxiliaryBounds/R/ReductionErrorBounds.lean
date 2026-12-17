/- Reading edition
Proves existence of a constant c and error weights bounding, via an explicit height
budget, how far reduced filtration steps at good primes deviate from the characteristic
zero steps.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.G.GenericFibreStepAsGradedImage
public import P.AuxiliaryBounds.S.SaturatedSectionHeightBound
public import P.AuxiliaryBounds.S.ShiftedFamilyHeightBound
public import P.AuxiliaryBounds.E.ExpansionPolynomialHouseBounds
public import P.AuxiliaryBounds.E.EvaluationRowHeightLoss
public import P.AuxiliaryBounds.R.ReductionErrorEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def scaledExpansionHeightBound (c : ℝ) {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) : ℝ :=
  c * ((E.degree2 : ℝ) + 1) * (∑ v, h.negativeDegreeIntegral (E.z v) +
    ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) + ((E.degree2 : ℝ) + 1) * Real.log Hp)

theorem exists_reduction_error_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → Place2 L → ℝ, ∀ j < 2 * E.degree2, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (Place2 L), ∑ q ∈ s, ε j q * h.logPrimeWeight q ≤ scaledExpansionHeightBound h c E Hp) ∧
      -h.normalizedDegreeScore ((E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))).step (E.degree2 - j)) ≤ scaledExpansionHeightBound h c E Hp ∧
      ∀ (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k), E.IsReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ValuedLattice.dist2 ((h.res q).red ((E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))).step (E.degree2 - j)))
          ((E'.supportFiltration.eval2 (q.1.ι p.1, q.1.ι p.2)).step (E.degree2 - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := ExpansionHeightCosts.exists_neg_saturated_height_bound h
  obtain ⟨c2, hc2Prop, H2⟩ := ExpansionHeightCosts.exists_generated_height_bound h
  obtain ⟨auxConst, hc3, hFinalCond⟩ := ExpansionHeightCosts.exists_score_bound_by_shift_span h
  obtain ⟨slotLabels, hcFour, hSlotSpec⟩ := ExpansionHeightCosts.exists_eval_row_height_bound h
  obtain ⟨widthFactor, hcPow, hWidthSpec⟩ := ExpansionHeightCosts.graded_piece_map_le h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + auxConst + slotLabels + widthFactor, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := hWidthSpec E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have hjLeTwiceRadius : j + 1 ≤ 2 * E.degree2 := by omega
  obtain ⟨hε0, hEpsUpper, hEpsBound⟩ := hε (j + 1) he1 hjLeTwiceRadius
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have hAuxIdentity := ExpansionHeightCosts.generic_fiber_step_eq_graded_image E.toData2 hq j
  have hlb : ∀ c, scaledExpansionHeightBound h c E Hp = ExpansionHeightCosts.scaledExpansionCost h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (hEpsUpper s).trans (ExpansionHeightCosts.scaledExpansionCost_mono_coeff h ?_ E hHp)
    linarith
  · rw [hAuxIdentity, hlb]
    have g1 := H1 E (j + 1) he1 hjLeTwiceRadius
    have g2 := H2 E (j + 1) he1 hjLeTwiceRadius
    have hFinalAtSucc := hFinalCond E (j + 1) he1 hjLeTwiceRadius
    have hSlotAtSucc := hSlotSpec E p Hp hp hHp hp1 hp2 (j + 1) he1 hjLeTwiceRadius
    have hLowerC2 := ExpansionHeightCosts.scaledExpansionCost_one_le h hc2Prop E hHp
    have hLowerC3 := ExpansionHeightCosts.scaledExpansionCost_one_le h hc3 E hHp
    have hLowerC1 := ExpansionHeightCosts.mul_heightBound_le_scaledCost h (c := c1) E hHp
    have hFactorNonneg : (0 : ℝ) ≤ 2 * (E.degree2 : ℝ) + 1 := by positivity
    have hScaledLe : (2 * (E.degree2 : ℝ) + 1) * -h.normalizedDegreeScore (E.sectionSubmodule (j + 1)) ≤ (2 * (E.degree2 : ℝ) + 1) * ExpansionHeightCosts.expansionHeightBound h c1 E :=
      mul_le_mul_of_nonneg_left g1 hFactorNonneg
    have hsum : ExpansionHeightCosts.scaledExpansionCost h (2 * max 1 c1) E Hp + ExpansionHeightCosts.scaledExpansionCost h c2 E Hp + ExpansionHeightCosts.scaledExpansionCost h auxConst E Hp +
        ExpansionHeightCosts.scaledExpansionCost h slotLabels E Hp + ExpansionHeightCosts.scaledExpansionCost h widthFactor E Hp =
        ExpansionHeightCosts.scaledExpansionCost h (2 * max 1 c1 + c2 + auxConst + slotLabels + widthFactor) E Hp := by
      simp only [ExpansionHeightCosts.scaledExpansionCost_add_coeff]
    have hWidthNonneg : 0 ≤ ExpansionHeightCosts.scaledExpansionCost h widthFactor E Hp := by
      rw [ExpansionHeightCosts.scaledExpansionCost_eq_mul_bracket]
      have := ExpansionHeightCosts.jacobianBracket_nonneg h E hHp
      have : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have hRadiusEq : E'.degree2 = E.degree2 := by
      unfold LocalModels.Data2.degree2
      rw [hE.2.2]
    have hAuxPrime := ExpansionHeightCosts.generic_fiber_step_eq_graded_image E' hq' j
    rw [hRadiusEq] at hAuxPrime
    rw [hAuxIdentity, hAuxPrime]
    exact hEpsBound q E' hE hq'

end ZeroEstimates.Field.ReductionErrorBounds
