/- Reading edition
Combines bounded power sum representations on residue classes with dominant term estimates
and recurrence properties to derive positivity thresholds and finite criteria.
-/

module
public import P.Roth.C.ComputableRecurrencePositivityStatements

public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem exists_residue_power_sum_data (C : ℕ → ℕ → ℕ) (hCF : SimpleRecurrenceExpSumSpec) (hTE : TorsionOrderBoundSpec)
    (hRS : NondegenerateSubsequenceSpec) (hC : GeneratorDiscriminantBounds C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence2 k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ torsionBound2 (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ hasNondegenerateBases α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, scalarHeight (α s) ≤ rootHeightBound k H (Module.finrank ℚ K)) ∧
        (∀ s, scalarHeight (e s) ≤ rootHeightBound k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = powerSum (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, instField, iN, σ, τ, β, γ, hFieldDeg, hτ, hinj, hNonzero, hadj, hBetaScaleLeH, hCorrelation, hGamma, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, hLPos22, hOrderBound16, hLProp⟩ := hTE K
  refine ⟨K, instField, iN, σ, τ, L, hτ, hFieldDeg, hLPos22, hOrderBound16, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, hAlphaHeightLe, hEHeightLe, hSumEq⟩ :=
      hRS K k L H (recurrenceHeightConst k H) β γ hinj hNonzero hLPos22 hLProp hBetaScaleLeH hGamma r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ rootHeightBound k H (Module.finrank ℚ K) := by
        unfold rootHeightBound
        calc L * H ≤ torsionBound2 (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ hOrderBound16
          _ ≤ recurrenceHeightConst        k H + torsionBound2 (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (recurrenceHeightConst   k H + torsionBound2 (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (hAlphaHeightLe s).trans ?_
      exact_mod_cast hN
    · have hN : k * (recurrenceHeightConst k H + L * H + 1) ≤ rootHeightBound k H (Module.finrank ℚ K) := by
        unfold rootHeightBound
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H hOrderBound16; omega)
      refine (hEHeightLe s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [hSumEq m]
        _ = powerSum (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [powerSum, map_sum, map_mul, map_pow]

theorem injective_embedding_of_nondegenerate {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : hasNondegenerateBases α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra hNonzero
  exact hα.2 i j hNonzero 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem exists_max_embedding_norm {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem positivity_threshold_of_power_sums (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : SimpleRecurrenceExpSumSpec) (hTE : TorsionOrderBoundSpec) (hRS : NondegenerateSubsequenceSpec) (hRadiusRestriction : RealPowerSumRadiusRestriction)
    (hCS : DominantSignAgreementSpec A) (hInfinitelyNeg : DominantSumInfinitelyNegSpec) (hC : GeneratorDiscriminantBounds C) :
    EventualNonnegativityCutoff (eventualNonnegativityBound A C) := by
  intro k H a u hu hEventuallyNonneg m₀ hm₀
  obtain ⟨K, hNumberField3, iN, σ, τ, L, hτ, hFieldDeg, hLPos22, hOrderBound16, hD, hResidueSpec3⟩ :=
    exists_residue_power_sum_data C hCF hTE hRS hC hu
  obtain ⟨lowerThreshold, hEventually⟩ := Filter.eventually_atTop.1 hEventuallyNonneg
  have hr : m₀ % L < L := Nat.mod_lt _ hLPos22
  obtain ⟨n, α, e, hnk, hnd, he, hAlphaHeightLe, hEHeightLe, hNondegenerate19⟩ := hResidueSpec3 (m₀ % L) hr
  have hmDivMod : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← hNondegenerate19 m]; simp
  have hProgression : ∀ m, (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← hNondegenerate19 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := hProgression (m₀ / L)
    simp only [powerSum, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← hmDivMod]
    exact_mod_cast h.le
  obtain ⟨R, hR1, hRMax⟩ := exists_max_embedding_norm σ α hn
  have hRPos : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => hRadiusRestriction n _ _ (injective_embedding_of_nondegenerate σ hnd) hW R m
  have hSignAgree := fun m hm =>
    hCS K σ τ hτ n (rootHeightBound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he hAlphaHeightLe hEHeightLe hD hW R hR1 hRMax m hm
  have hq : recursiveLayerBound A n (Module.finrank ℚ K) (rootHeightBound k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => recursiveLayerBound A n (Module.finrank ℚ K)
      (rootHeightBound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound2 d * ((Finset.range (k + 1)).sup
      (fun n => recursiveLayerBound A n d (rootHeightBound k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hFieldDeg))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLPos22).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul hOrderBound16 (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have hSumNeg2 : (powerSum (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [hProgression, hmDivMod]; exact_mod_cast hneg
  have hReNeg : (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (hSignAgree _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 hSumNeg2.le)
    · exact h.2
  obtain ⟨m', hm', hmPrimeNeg⟩ := hInfinitelyNeg n _ _ R hRPos hV _ hReNeg (max (m₀ / L) lowerThreshold)
  have hSumPrimeNeg : (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (hSignAgree m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 hmPrimeNeg.le)
    · exact h.1
  rw [hProgression] at hSumPrimeNeg
  have hThresholdLe4 : lowerThreshold ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' hLPos22
    omega
  have := hEventually _ hThresholdLe4
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem positivity_finite_of_power_sums (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : SimpleRecurrenceExpSumSpec) (hTE : TorsionOrderBoundSpec) (hRS : NondegenerateSubsequenceSpec) (hRadiusRestriction : RealPowerSumRadiusRestriction)
    (hCS : DominantSignAgreementSpec A) (hNegWindow : DominantSumNegativityWindowSpec) (hC : GeneratorDiscriminantBounds C) :
    FiniteNonnegativityTest (finiteNonnegativityTestBound A C) := by
  intro k H a u hu hAssump m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, hNumberField3, iN, σ, τ, L, hτ, hFieldDeg, hLPos22, hOrderBound16, hD, hResidueSpec3⟩ :=
    exists_residue_power_sum_data C hCF hTE hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ hLPos22
  obtain ⟨n, α, e, hnk, hnd, he, hAlphaHeightLe, hEHeightLe, hNondegenerate19⟩ := hResidueSpec3 (m₀ % L) hr
  have hmDivMod : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← hNondegenerate19 m]; simp
  have hProgression : ∀ m, (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← hNondegenerate19 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := hProgression (m₀ / L)
    simp only [powerSum, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [hmDivMod] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, hRMax⟩ := exists_max_embedding_norm σ α hn
  have hV : ∀ m, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => hRadiusRestriction n _ _ (injective_embedding_of_nondegenerate σ hnd) hW R m
  have hSignAgree := fun m hm =>
    hCS K σ τ hτ n (rootHeightBound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he hAlphaHeightLe hEHeightLe hD hW R hR1 hRMax m hm
  set T := recursiveLayerBound A n (Module.finrank ℚ K) (rootHeightBound k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set boundConst := dominantRootBound n (Module.finrank ℚ K) (rootHeightBound k H (Module.finrank ℚ K))
  have hbound : L * (T + boundConst + 1) ≤ finiteNonnegativityTestBound A C k H := by
    have h1 := Finset.le_sup (f := fun n => recursiveLayerBound A n (Module.finrank ℚ K)
      (rootHeightBound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        dominantRootBound n (Module.finrank ℚ K) (rootHeightBound k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound2 d * ((Finset.range (k + 1)).sup
      (fun n => recursiveLayerBound A n d (rootHeightBound k H d) (C k d * (1 + k * H)) +
        dominantRootBound n d (rootHeightBound k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hFieldDeg))
    exact (Nat.mul_le_mul hOrderBound16 (Nat.succ_le_succ h1)).trans h2
  have hThresholdLe4 : finiteNonnegativityTestBound A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (hAssump m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLPos22).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + boundConst + 1)).trans (hbound.trans hThresholdLe4.le)
  have hSumNeg2 : (powerSum (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [hProgression, hmDivMod]; exact_mod_cast hneg
  have hReNeg : (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (hSignAgree _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 hSumNeg2.le)
    · exact h.2
  obtain ⟨m', hmPrimeLe, hmPrimeBound, hmPrimeNeg⟩ :=
    hNegWindow K σ τ hτ n (rootHeightBound k H (Module.finrank ℚ K)) α e R hnd.1 hAlphaHeightLe hEHeightLe hV ⟨_, hReNeg⟩ T
  have hSumPrimeNeg : (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (hSignAgree m' hmPrimeLe).2 with h | h
    · exact absurd h.2 (not_lt.2 hmPrimeNeg.le)
    · exact h.1
  rw [hProgression] at hSumPrimeNeg
  have hIndexLe : L * m' + m₀ % L ≤ finiteNonnegativityTestBound A C k H := by
    have hIndexLt : L * m' + m₀ % L < L * (T + boundConst + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + boundConst + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := hAssump _ hIndexLe
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem positivity_criteria_of_aux_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : SimpleRecurrenceExpSumSpec) (hTE : TorsionOrderBoundSpec) (hRS : NondegenerateSubsequenceSpec) (hRadiusRestriction : RealPowerSumRadiusRestriction)
    (hNormSeparation2 : EmbeddingNormSeparation) (hBasic7 : BasicScalarHeightBounds) (hFormHeight : FormHeightComparisonSpec) (hDominantSignRed : DominantSignAgreementReduction)
    (hTR : ArbitrarilyLateTorusReturns) (hGrowthInput : DominantSumInfinitelyNegReduction) (hNegWindow : DominantSumNegativityWindowSpec) :
    RecurrenceThresholdReduction A C := by
  intro hA hC
  have hCS := hDominantSignRed A hNormSeparation2 hRadiusRestriction hBasic7 hFormHeight hA
  exact ⟨positivity_threshold_of_power_sums A C hCF hTE hRS hRadiusRestriction hCS (hGrowthInput hTR) hC,
    positivity_finite_of_power_sums A C hCF hTE hRS hRadiusRestriction hCS hNegWindow hC⟩

theorem negative_radius_sum_in_interval (hEstimateInput2 : DominantSumNegativityWindowReduction) (hTE : TorsionOrderBoundSpec)
    (hBase38 : MultiplicativeRelationBasisReduction) (hBaseAux10 : SmallHeightImpliesTorsion) (hScale18 : HeightAbsoluteLogFormula) (hBasic7 : BasicScalarHeightBounds)
    (hTorusParam : BoundedTorusParametrization) (hKW : QuantitativeTorusApproximation) (hKernel5 : TorusLaurentNegativityGapReduction) (hPerturbedMin : PerturbedTorusMinimumConditions)
    (hCriticalEigen : CriticalValueEigenmatrixSpec) (hUnboundedRoot : UnboundedRootLeadingCoeffZeroSpec) (hCharPolyHeight : CharPolyHeightAndDegreeSpec) (hRootLowerBound : NonzeroPolynomialRootLowerBound) :
    DominantSumNegativityWindowSpec :=
  hEstimateInput2 hTE (hBase38 hBaseAux10 hScale18 hBasic7) hTorusParam hKW (hKernel5 hPerturbedMin hCriticalEigen hUnboundedRoot hCharPolyHeight hRootLowerBound hBasic7) hBasic7

theorem exists_positivity_bounds (hCF : SimpleRecurrenceExpSumSpec) (hTE : TorsionOrderBoundSpec)
    (hRS : NondegenerateSubsequenceSpec) (hRadiusRestriction : RealPowerSumRadiusRestriction) (hNormSeparation2 : EmbeddingNormSeparation) (hBasic7 : BasicScalarHeightBounds)
    (hFormHeight : FormHeightComparisonSpec) (cauchy_schwarz_bound : DominantSignAgreementReduction) (hTR : ArbitrarilyLateTorusReturns) (hGrowthInput : DominantSumInfinitelyNegReduction)
    (hNegWindow : DominantSumNegativityWindowSpec) (hThresholdSpec2 : ThresholdAndFiniteComputableSpec) : ComputableNonnegativityBounds := by
  rintro ⟨A, hAComputable, hA⟩ C hCComputable hC
  obtain ⟨h1, h2⟩ := positivity_criteria_of_aux_bounds (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF hTE hRS hRadiusRestriction hNormSeparation2 hBasic7 hFormHeight cauchy_schwarz_bound hTR hGrowthInput hNegWindow hA hC
  obtain ⟨c1, c2⟩ := hThresholdSpec2 A C hAComputable hCComputable
  exact ⟨_, _, c1, c2, h1, h2⟩

end ArithmeticCore.Roth2.Subspace2
