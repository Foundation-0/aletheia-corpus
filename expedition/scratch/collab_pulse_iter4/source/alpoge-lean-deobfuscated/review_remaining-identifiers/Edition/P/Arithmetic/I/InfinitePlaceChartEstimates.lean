/- Reading edition
Uses logarithmic scaling to make chart matrix entries small at infinite places and applies
pivoted minor estimates to bound the resulting matrix factors by one.
-/

import P.Arithmetic.G.GrowthConditionedStatementAliases

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open StatementData (ht)

namespace InfinitePlaceChartBoundFromGrowth
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height2 c := by
  unfold height2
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
    {κ : RectangleRepresentation (Fin s ⊕ Fin r)} (hOneLeK18 : κ.kind ≠ 1) (hReal3 : κ.real = true) (stage3 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.scaledStageMatrix ch κ stage3 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [HeightSetup.scaledStageMatrix, rectanglePlaceMatrix]
  simp only [hOneLeK18, HeightSetup.inverseScale2, hReal3, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have hVPos : (0 : ℝ) < d.scale_transfer_props := by exact_mod_cast one_le_scale2 d
  by_cases hk : (k : ℕ) < stage3 ∧ (k : ℕ) < s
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
theorem pivoted_factors_le_one (pivotedMinorBound2 : LeadingMinorPivotBounds) (pivotedFactorization : TriangularFactorization) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((reductionPair M (choosePivotOrder w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((reductionPair M (choosePivotOrder w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold reductionPair
  split_ifs with h
  · set τ := choosePivotOrder w M
    obtain ⟨Y, B, hBSpec⟩ := pivotedFactorization F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B), hBSpec⟩
    have hτ : ∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := pivotedMinorBound2 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ))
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
  intro additionLawsExistIff pivotedMinorBound2 pivotedFactorization F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, hKProp, -, hKW, -, -, hMinor, -, -, hIndexJ, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨hInitialWitness, hReal3, hBoundThird, huw, hExp⟩ := hinf w
  have hTrueSpec := (hu true).1
  obtain ⟨orderWitness, horder⟩ := hC.2.1 (d.integerShift w) hInitialWitness
    fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j)
  replace orderWitness : ch.shape (d.infinitePlaceClass ch w) = d.integerShift w := orderWitness
  replace horder : ch.order (d.infinitePlaceClass ch w) =
      fun j : Fin (s + 1) => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans hMinor)
  have hOneLe : (1 : ℝ) ≤ importedProjectiveLevelBound 0 2 g := by exact_mod_cast projective_level_two_pos additionLawsExistIff hg
  have hJPos : 0 < d.J := by
    have h1 := one_le_height2 c
    have h2 := log_field_constant_nonneg F
    nlinarith
  have hℓ := log_scale_pos d hJPos (by omega) (by omega)
  have hOneLeK18 : (d.integerShift w).kind ≠ 1 := by rw [hBoundThird]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [HeightSetup.stageFactorization, orderWitness, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact pivoted_factors_le_one pivotedMinorBound2 pivotedFactorization
      (infinite_place_chart_matrix_le d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) hOneLeK18 hReal3 j₀)
  have hFactor := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderWitness, hReal3] using huw
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderWitness, hReal3] using (hExp l).1
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderWitness, hReal3, hBoundThird, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (hExp l).2 using 2
    simp only [pow_one, zpow_add₀ hTrueSpec, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderWitness, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactor.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, orderWitness, hReal3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFactor.1 _ _ | simp
  · simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives, HeightSetup.inverseScale2, orderWitness, hReal3,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_scale2 d)
  · simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.stageRepresentatives] using hFactor.2 q.1 q.2

end ArithmeticCore.FixedDegree2
