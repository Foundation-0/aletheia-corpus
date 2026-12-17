/- Reading edition
Shows chart entries are integral at finite places under unit conditions and that pivoted
triangular factors of an integral matrix stay integral at nonarchimedean places, then
bounds the finite-place chart entries.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions
import P.Arithmetic.R.RectanglePlaceMatrixConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.UniformExplicitBoundsForm ArithmeticCore.UniformExplicitBoundsForm.LocalAgreementHeightBound RectanglePlaceMatrixConditions
open ArithmeticCore.One (lead LeadingMinorPivotBounds)

namespace FinitePlaceChartBound
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem finite_place_rectangle_entry_le_one {w : FinitePlace F} {κ : RectangleRepresentation (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (hLeadNe8 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (rectanglePlaceMatrix κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := update_col_mul_column_inverse (Int.cast_ne_zero.2 (hLeadNe8 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, columnUpdateInverse,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact int_cast_place_le_one w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem pivoted_factors_le_one_of_nonarchimedean (minorBound : LeadingMinorPivotBounds) (pivotFactor : TriangularFactorization) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((reductionPair M (choosePivotOrder w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((reductionPair M (choosePivotOrder w M)).2 i k) ≤ 1 := by
  unfold reductionPair
  split_ifs with h
  · set τ := choosePivotOrder w M
    obtain ⟨Y, B, hBSpec⟩ := pivotFactor F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B), hBSpec⟩
    have hτ : ∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := minorBound F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end FinitePlaceChartBound
open FinitePlaceChartBound

theorem finite_place_chart_bound2 : FinitePlaceChartBound := by
  intro minorBound pivotFactor F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨hInitialWitness, hWitnessSpec, -, huw, hExp, hOrderSpec⟩ := hfin w
  have hUFalse := (hu false).1
  obtain ⟨orderBound, horder⟩ := hC.2.1 (d.κ₁ w) hInitialWitness
    fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j)
  replace orderBound : ch.shape (d.finitePlaceClass ch w) = d.κ₁ w := orderBound
  replace horder : ch.order (d.finitePlaceClass ch w) =
      fun j : Fin (s + 1) => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (rectanglePlaceMatrix (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    finite_place_rectangle_entry_le_one hUFalse huw hInitialWitness.2.2 fun h => (hOrderSpec h).2
  have hM : ∀ (stage2 : ℕ) l levelStepCount, w (d.scaledStageMatrix ch (d.κ₁ w) stage2 l levelStepCount) ≤ 1 := by
    intro stage2 l levelStepCount
    simp only [HeightSetup.scaledStageMatrix, hWitnessSpec, HeightSetup.inverseScale2, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (levelStepCount : ℕ) < stage2 ∧ (levelStepCount : ℕ) < s
    · simpa [Matrix.mul_apply, HeightSetup.eventual_base_mem, hk] using (hMin.2.2.1 l ⟨levelStepCount, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, HeightSetup.eventual_base_mem, hk] using hΦ l (ch.π stage2 levelStepCount)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.stageFactorization ch (d.finitePlaceClass ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.stageFactorization ch (d.finitePlaceClass ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [HeightSetup.stageFactorization, orderBound, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact pivoted_factors_le_one_of_nonarchimedean minorBound pivotFactor (fun x y => w.add_le x y) (hM j₀)
  have hFactor := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderBound, hWitnessSpec] using huw
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderBound, hWitnessSpec] using (hExp l).1
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderBound, hWitnessSpec, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (hExp l).2 using 2
    by_cases hKindTwo : (d.κ₁ w).kind = 2 <;>
      simp only [hKindTwo, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ hUFalse, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderBound, hWitnessSpec, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactor.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderBound, hWitnessSpec, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactor.1 _ _ | simp
  · simp [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, HeightSetup.inverseScale2, orderBound, hWitnessSpec]
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives] using hFactor.2 q.1 q.2

end ArithmeticCore.FixedDegree2
