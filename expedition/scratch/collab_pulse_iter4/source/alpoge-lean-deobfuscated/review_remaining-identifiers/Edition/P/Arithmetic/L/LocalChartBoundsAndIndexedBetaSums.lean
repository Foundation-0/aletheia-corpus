/- Reading edition
Bounds chart coordinates at finite and infinite places and combines logarithmic identities
with local estimates to bound indexed beta log sums below by the field degree times J.
-/

import P.Arithmetic.R.RelativeHeightInequalityAndDescent
import P.Arithmetic.N.NonsingularColumnsAndUnindexedBetaSums

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open StatementData (ht)

namespace InfinitePlaceChartBoundFromGrowth
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ parameterHeight c := by
  unfold parameterHeight
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)]

omit [NumberField F] in
theorem field_constant_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem log_field_constant_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ fieldConstant2 K := by
  unfold fieldConstant2
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), field_constant_nonneg K]

theorem projective_level_two_pos (additionLawsExistIff : GrowthIterationProperties) {g : ℕ} (hg : 0 < g) : 0 < importedProjectiveLevelBound 0 2 g :=
  hg.trans_le (((additionLawsExistIff 0).2.2 (baseGrowth 0) (additionLawsExistIff 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem one_le_scale2 (d : HeightSetup F s r) : 1 ≤ d.scale_transfer_props :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem log_scale_pos (d : HeightSetup F s r) (hIndexJ : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.logScale5 := by
  unfold HeightSetup.logScale5 HeightSetup.scale_transfer_props
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem mul_inv_pow_le_inv_two_pow {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem le_ceil_div_mul {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem infinite_place_chart_matrix_le {φ : Type} (d : HeightSetup F s r) (ch : StageChoices s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.logScale5) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : RectangleRepresentation (Fin s ⊕ Fin r)} (hKindNe : κ.kind ≠ 1) (hReal3 : κ.real = true) (level23 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.scaledStageMatrix ch κ level23 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [HeightSetup.scaledStageMatrix, rectanglePlaceMatrix]
  simp only [hKindNe, HeightSetup.inverseScale2, hReal3, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have hVPos : (0 : ℝ) < d.scale_transfer_props := by exact_mod_cast one_le_scale2 d
  by_cases hk : (k : ℕ) < level23 ∧ (k : ℕ) < s
  · refine mul_inv_pow_le_inv_two_pow (A := max (d.L ⟨k, hk.2⟩) 0) ?_ hVPos ?_
    · simp only [HeightSetup.eventual_base_mem, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [HeightSetup.size, hk, and_self, ↓reduceDIte]
      exact le_ceil_div_mul hℓ
  · refine mul_inv_pow_le_inv_two_pow (A := 0) ?_ hVPos ?_
    · simp only [HeightSetup.eventual_base_mem, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [HeightSetup.size, hk, ↓reduceDIte, zero_add]
      exact le_ceil_div_mul hℓ

omit [NumberField F] in
theorem pivoted_factors_le_one (hMinorBound4 : LeadingMinorPivotBounds) (hFactorization14 : TriangularFactorization) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((reductionPair M (choosePivotOrder w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((reductionPair M (choosePivotOrder w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold reductionPair
  split_ifs with h
  · set τ := choosePivotOrder w M
    obtain ⟨Y, B, hFactorData2⟩ := hFactorization14 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B), hFactorData2⟩
    have hτ : ∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := hMinorBound4 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end InfinitePlaceChartBoundFromGrowth
open InfinitePlaceChartBoundFromGrowth

theorem infinite_place_chart_bound_from_growth : InfinitePlaceChartBoundFromGrowth := by
  intro additionLawsExistIff hMinorBound4 hFactorization14 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, hKProp, -, hKW, -, -, hMinor, -, -, hIndexJ, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨hInitialWitness, hReal3, hBoundThird, huw, hEdgeExpansion⟩ := hinf w
  have hUPos := (hu true).1
  obtain ⟨order4, horder⟩ := hC.2.1 (d.integerShift w) hInitialWitness
    fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j)
  replace order4 : ch.shape (d.infinitePlaceClass ch w) = d.integerShift w := order4
  replace horder : ch.order (d.infinitePlaceClass ch w) =
      fun j : Fin (s + 1) => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans hMinor)
  have hOneLe : (1 : ℝ) ≤ importedProjectiveLevelBound 0 2 g := by exact_mod_cast projective_level_two_pos additionLawsExistIff hg
  have hJPos : 0 < d.J := by
    have h1 := one_le_height2 c
    have h2 := log_field_constant_nonneg F
    nlinarith
  have hℓ := log_scale_pos d hJPos (by omega) (by omega)
  have hKindNe : (d.integerShift w).kind ≠ 1 := by rw [hBoundThird]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [HeightSetup.stageFactorization, order4, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact pivoted_factors_le_one hMinorBound4 hFactorization14
      (infinite_place_chart_matrix_le d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) hKindNe hReal3 j₀)
  have hFactorEntry := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3] using huw
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3] using (hEdgeExpansion l).1
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, hBoundThird, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (hEdgeExpansion l).2 using 2
    simp only [pow_one, zpow_add₀ hUPos, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactorEntry.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactorEntry.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, HeightSetup.inverseScale2, order4, hReal3,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_scale2 d)
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using hFactorEntry.2 q.1 q.2

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.UniformExplicitBoundsForm ArithmeticCore.UniformExplicitBoundsForm.LocalModelEstimates RectanglePlaceMatrixConditions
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
theorem pivoted_factors_le_one (hMinorBound4 : LeadingMinorPivotBounds) (hFactorization14 : TriangularFactorization) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((reductionPair M (choosePivotOrder w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((reductionPair M (choosePivotOrder w M)).2 i k) ≤ 1 := by
  unfold reductionPair
  split_ifs with h
  · set τ := choosePivotOrder w M
    obtain ⟨Y, B, hFactorData2⟩ := hFactorization14 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B), hFactorData2⟩
    have hτ : ∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := hMinorBound4 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ))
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
  intro hMinorBound4 hFactorization14 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨hInitialWitness, hReal3, -, huw, hEdgeExpansion, hOrderSpec⟩ := hfin w
  have hUPos := (hu false).1
  obtain ⟨order4, horder⟩ := hC.2.1 (d.κ₁ w) hInitialWitness
    fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j)
  replace order4 : ch.shape (d.finitePlaceClass ch w) = d.κ₁ w := order4
  replace horder : ch.order (d.finitePlaceClass ch w) =
      fun j : Fin (s + 1) => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (rectanglePlaceMatrix (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    finite_place_rectangle_entry_le_one hUPos huw hInitialWitness.2.2 fun h => (hOrderSpec h).2
  have hM : ∀ (level23 : ℕ) l levelStepCount, w (d.scaledStageMatrix ch (d.κ₁ w) level23 l levelStepCount) ≤ 1 := by
    intro level23 l levelStepCount
    simp only [HeightSetup.scaledStageMatrix, hReal3, HeightSetup.inverseScale2, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (levelStepCount : ℕ) < level23 ∧ (levelStepCount : ℕ) < s
    · simpa [Matrix.mul_apply, HeightSetup.eventual_base_mem, hk] using (hMin.2.2.1 l ⟨levelStepCount, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, HeightSetup.eventual_base_mem, hk] using hΦ l (ch.π level23 levelStepCount)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.stageFactorization ch (d.finitePlaceClass ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.stageFactorization ch (d.finitePlaceClass ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [HeightSetup.stageFactorization, order4, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact pivoted_factors_le_one hMinorBound4 hFactorization14 (fun x y => w.add_le x y) (hM j₀)
  have hFactorEntry := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3] using huw
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3] using (hEdgeExpansion l).1
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (hEdgeExpansion l).2 using 2
    by_cases hKindTwo : (d.κ₁ w).kind = 2 <;>
      simp only [hKindTwo, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ hUPos, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactorEntry.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, order4, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactorEntry.1 _ _ | simp
  · simp [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, HeightSetup.inverseScale2, order4, hReal3]
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using hFactorEntry.2 q.1 q.2

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace IndexedBetaLogSumLowerBound
variable {F : Type} [Field F]

theorem upper_factor_diagonal_ne_zero (hD : TriangularFactorization) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (reductionPair M τ).2 i i ≠ 0 := by
  unfold reductionPair
  split_ifs with h
  · obtain ⟨Y, B, hFactorData2⟩ := hD F ι n M τ h
    have hF : PivotedFactorizationConditions M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => PivotedFactorizationConditions M τ p.1 p.2)
      ⟨(Y, B), hFactorData2⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_abs_pow_product_div (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (hWitness : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos hWitness).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem hasSum_prod_four {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_outside_mul_support [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_add_le_div_of_mul_add_le {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem clear_denominators_in_difference {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end IndexedBetaLogSumLowerBound

open IndexedBetaLogSumLowerBound in
theorem indexed_beta_log_sum_lower_bound : IndexedBetaLogSumLowerBound := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFirst, -, hSecond, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, hFinite⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := hFirst.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.stageFactorization ch f j).2 i i ≠ 0 := fun f i =>
    upper_factor_diagonal_ne_zero hD _ _ i
  have hDiagProdNe : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have hCeilPos : (0 : ℕ) < d.scale_transfer_props := Nat.ceil_pos.2 (Real.exp_pos _)
  have hWitness : ∀ a, d.inverseScale2 a ≠ 0 := by
    intro a
    cases a
    · simp [HeightSetup.inverseScale2]
    · simp [HeightSetup.inverseScale2, hCeilPos.ne']
  have hLogEq : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.evaluationData3 ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.stageFactorization ch f j).2 i i)) -
        ((ch.shape f).sideLength2 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.power2 j * Real.log (w (d.inverseScale2 (ch.shape f).real))) := by
    intro w f
    have h1 := log_abs_pow_product_div w hX (hDiagProdNe f) (hu (ch.shape f).real).1 (hWitness (ch.shape f).real) d.D
      (d.T - 2 * d.sectionMassDefect j - 1) ((ch.shape f).sideLength2 d.D d.W) (d.power2 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.stageFactorization ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have hShapeInf : ∀ v, ch.shape (d.infinitePlaceClass ch v) = d.integerShift v := fun v =>
    (hC.2.1 (d.integerShift v) (hinf v).1 _).1
  have hShapeFin : ∀ w, ch.shape (d.finitePlaceClass ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have hLogInf : ∀ v : InfinitePlace F,
      Real.log (v ((d.evaluationData3 ch e).β (some j) (d.infinitePlaceClass ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)) -
          ((d.integerShift v).sideLength2 d.D d.W * Real.log (v (d.u true)) + d.power2 j * -d.logScale5) := by
    intro v
    have h1 := hLogEq v.1 (d.infinitePlaceClass ch v)
    have h2 : v.1 (d.inverseScale2 true) = ((d.scale_transfer_props : ℕ) : ℝ)⁻¹ := by
      simp only [HeightSetup.inverseScale2, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.scale_transfer_props)
    rw [hShapeInf v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have hLogFin : ∀ w : FinitePlace F,
      Real.log (w ((d.evaluationData3 ch e).β (some j) (d.finitePlaceClass ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) -
          (d.κ₁ w).sideLength2 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := hLogEq w.1 (d.finitePlaceClass ch w)
    have h2 : w.1 (d.inverseScale2 false) = 1 := by simp [HeightSetup.inverseScale2]
    rw [hShapeFin w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have hSupportFinite : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.stageFactorization ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ hSupportFinite.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have hSupportSub : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hSupportFinite.mem_toFinset.2 hw)))
  have hSupportFin : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.stageFactorization ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hZeroOutside : ∀ w ∉ S, (((d.κ₁ w).sideLength2 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [RectangleRepresentation.sideLength2, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_outside_mul_support (hSupportFin _ i) hw
  have hSumFin : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.evaluationData3 ch e).β (some j) (d.finitePlaceClass ch w))) =
      ∑ w ∈ T, Real.log (w ((d.evaluationData3 ch e).β (some j) (d.finitePlaceClass ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hNot2 => hw ?_
    beta_reduce
    rw [hLogFin w, log_eq_zero_outside_mul_support hSupportSub hNot2, hGf w hNot2,
      hZeroOutside w fun h => hNot2 (hST h)]
    ring
  have hSumDiag : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hNot2 => hw (hGf w hNot2)
  have hSumInf := hasSum_prod_four Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.evaluationData3 ch e).β (some j) (d.infinitePlaceClass ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.integerShift v).sideLength2 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) (d.power2 j * d.logScale5)
    (fun v _ => by rw [hLogInf v]; ring)
  have E2 := hasSum_prod_four T
    (fun w : FinitePlace F => Real.log (w ((d.evaluationData3 ch e).β (some j) (d.finitePlaceClass ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).sideLength2 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [hLogFin w]; ring)
  have hSumT : ∑ w ∈ T, ((d.κ₁ w).sideLength2 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).sideLength2 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ hWNotMem => by rw [hZeroOutside w hWNotMem, zero_mul]).symm
  have hProductFormula : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ hSupportSub, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have hHeightEq : d.negLogDiagonalSum ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i))) := by
    rw [HeightSetup.negLogDiagonalSum, hSumDiag]
  have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hDivNonneg : 0 ≤ finiteKindOneLogSum d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : finiteKindOneLogSum d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : finiteKindOneLogSum d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left hSecond (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have hGBound := div_add_le_div_of_mul_add_le hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have hMBound := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (finiteKindOneLogSum d S / finrank ℚ F)
    (d.negLogDiagonalSum ch j / finrank ℚ F) hDivNonneg hR1 (by linarith [hGBound])
  have hMulLe := mul_le_mul_of_nonneg_left hMBound hd.le
  rw [clear_denominators_in_difference hd.ne'] at hMulLe
  have hScaled := congrArg (fun z : ℝ => (d.D : ℝ) * z) hProductFormula
  have hScaledEq := congrArg (fun z : ℝ => ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) * z) hHeightEq
  simp only [mul_add, mul_zero, mul_neg] at hScaled hScaledEq
  rw [negLogPlaceSum, hSumFin, hSumInf, E2, hSumT, hMultSum]
  unfold finiteKindOneLogSum at hMulLe
  linarith

end ArithmeticCore.FixedDegree2

end
