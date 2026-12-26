/- Reading edition
Extends graded data by an independent matrix row and combines filtration norm and modular
shift estimates to bound orders at finite residue points.
-/

module

public import P.AuxiliaryBounds.I.InterpolationNormGain
public import P.AuxiliaryBounds.E.EnergyIncrementFromFinitePoints
public import P.AuxiliaryBounds.E.ExtensionEndomorphismOrderBound
public import P.PrimeCoordinates.C.ChartFiberPointProperties
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

private def appendGradedData {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (hDetOne5 : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : IsIntegerStep z R) :
    LocalModels.Data2 A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using hDetOne5
    | cast v => simpa using D.det v
  pairwise_first_rows_independent := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.pairwise_first_rows_independent fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem norm_generic_fiber_le_sum {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ ∑ v, norm2 (D.z v) := by
  let D' : LocalModels.Data2 A.M k :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero }
  have hRadiusZero : D'.degree2 = 0 := by simp [LocalModels.Data2.degree2, D']
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hNormNonpos : norm2 (D'.supportFiltration.eval2 p).center2 ≤ 0 := by
    have h := IntegralEvaluation.norm_truncation_le (D'.supportFiltration_eval_boundedBy hp)
    rwa [hRadiusZero, Nat.cast_zero] at h
  have hFiberMeanZero : (D'.supportFiltration.eval2 p).mean2 = 0 := by
    rw [D'.supportFiltration_degree_eq_sum hp]
    simp [D', Filtration2.first_moment_eq_zero2]
  have hsq := Filtration2.normOf_truncation_sq hm (D'.supportFiltration.eval2 p)
  have h0 : norm2 (D'.supportFiltration.eval2 p) = 0 := by
    have hc0 : norm2 (D'.supportFiltration.eval2 p).center2 = 0 := le_antisymm hNormNonpos (normOf_nonneg _)
    rw [hc0, hFiberMeanZero] at hsq
    have h2 : norm2 (D'.supportFiltration.eval2 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := LocalModels.dist_supportFiltration_eval_le D D' rfl p hp
  calc norm2 (D.supportFiltration.eval2 p) ≤ dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) + norm2 (D'.supportFiltration.eval2 p) := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm2 (D.z v) := rfl

private theorem exists_digit_expansion_for_shifts {A : ArithmeticModel} {T : ℝ} {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid]
    (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid) (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T)
    (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (U : SampleDomain → ℤ) (hU : determinedBy U T₁) (P : Nat.Primes) :
    ∃ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top A.toEquivariantModel) ^ 2 ≤ 3 * T ∧
      A.restrictValue P (hSignedDigits.top A.toEquivariantModel) ⊞₂ A.restrictValue P (hSignedDigits.neg2 A.toEquivariantModel) = 0 ∧
      ∀ u : ℤ, A.restrictValue P (partitionValue A.toEquivariantModel T₁) ⊞₂
        A.restrictValue P (partitionValue A.toEquivariantModel fun ω => (shift2 X (fun ω => u * U ω) ω, T₀ ω)) = A.restrictValue P (hSignedDigits.top A.toEquivariantModel) := by
  classical
  obtain ⟨hSignedDigits, hSecondNondegenerate, -⟩ := Uniform2.exists_representative_of_blocks hNondegData (FiniteProbability.indep_const_unit hNondegData.1)
  have hTPos4 : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨hSignedDigits, ?_, ?_, ?_⟩
  · rw [SignedDigitExpansion.Is.top hSecondNondegenerate, normFromZero_partitionElement_sq hNondegData.1]
    refine (entropy_le_log_card hNondegData.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × Nodes × Grid)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hTPos4]
    · have hc : (Fintype.card (ZMod N × Nodes × Grid) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have hExpThree : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hExpThree]
        have hCardNonneg : (0 : ℝ) ≤ (Fintype.card Nodes : ℝ) := by positivity
        have hCardIdxNonneg : (0 : ℝ) ≤ (Fintype.card Grid : ℝ) := by positivity
        have hNNonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul hCardLe35 hCardSecondLe hCardIdxNonneg (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × Nodes × Grid)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.restrictValue P (hSignedDigits.top A.toEquivariantModel) = hSignedDigits.top (A.res P) := by
      rw [SignedDigitExpansion.Is.top hSecondNondegenerate, SignedDigitExpansion.Is.top hSecondNondegenerate, reduce_partitionElement P hNondegData.1]
    have hneg : A.restrictValue P (hSignedDigits.neg2 A.toEquivariantModel) = hSignedDigits.neg2 (A.res P) := by
      unfold SignedDigitExpansion.neg2 indexElement
      rw [reduce_smul_action]
      congr 1
      exact ArithmeticModel.reduce_filtration_of_adapted A P (negStep_top_adapted _)
    rw [htop, hneg, MetricCone.box_comm]
    exact DigitPartitions.neg_box_top2 hSignedDigits
  · intro u
    have hE : Uniform2 (pair2 (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := Locality.nondegenerate_comp_equiv hNondegData (Equiv.prodAssoc (ZMod N) Nodes Grid).symm
      exact h
    obtain ⟨hENonneg, hFirst2, hind⟩ := nondegenerate_pair_iff.1 hE
    let f : Grid → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : Grid → (ZMod N × Nodes) ≃ (ZMod N × Nodes) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl Nodes)
    obtain ⟨hIndepLeft, hIndepRight⟩ := Indep.shearMatrix hENonneg hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (shift2 X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, shift2, hf ω]
    rw [hY] at hIndepLeft hIndepRight
    rw [reduce_partitionElement P hFirst2.1, reduce_partitionElement P hIndepLeft.1, SignedDigitExpansion.Is.top hSecondNondegenerate, reduce_partitionElement P hNondegData.1,
      ← (partitionElement_pair_of_indep (W := A.res P) hIndepRight.symm).1]
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [shift2, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [shift2, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scaleUpper lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

theorem finite_order_le_shear_error (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scaleUpper) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scaleUpper) (he₁ : e₁ ≤ scaleUpper)
    (hScaledSqLeR : scaleUpper ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ scaleUpper) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogCoeffBound : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (hVNoneEq : V none = lift2 X)
    (hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', determinedBy (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (hLogUlBound : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (hcNeUl : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.ForMostGoodPrimes ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (hWrapProb : ∀ v, prob (fun ω => lift2 (shift2 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      lift2 X ω + ul v * V (some (.inr j)) ω) ≤ gatherBound)
    {θ : ℝ} (hθ : 0 < θ) (hThetaLeOne : θ ≤ 1) (hRatioLe10 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * shearGridSize scaleUpper T ≤ q) (v : ZMod P) :
    filtrationDefect P D.supportFiltration v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have hOneLeK : 1 ≤ k := le_trans (by norm_num) hk
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hTPos4 : (0 : ℝ) ≤ T := by linarith only [hT]
  have hMulSpecNonneg : (0 : ℝ) ≤ scaleUpper := by linarith only [hScaleLarge]
  have hLoNonneg : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have hENonneg2 : 0 ≤ e₁ := by
    have hEpsLtOne : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have hKAddTwoNonneg : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h hKAddTwoNonneg, hε, hOneLeKReal]
    obtain ⟨P', hP', hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (hCover18 ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) hEpsLtOne
    obtain ⟨E, hE⟩ := hExistsApproximation P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨hMemSpec, hValSpec, hzBound, hNotMaxIdeal, hneg⟩ := gram_lower_bound_of_profile_bounds w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3
    hint hk hEval13 (by linarith only [hlo]) hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogCoeffBound hMostPrimes3 hg hR hfin hD hCover18 hε hΛ
  obtain ⟨y, -, hyIntegral, hyStep, hyAux, hySpec⟩ := normSq_gain_lower_bound w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3
    hint hk hEval13 hlo hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogCoeffBound hMostPrimes3 hg hR hfin hD hCover18 hε hΛ X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe
    hVNoneEq hVLeft hV₁
  have hPointwise := fun v : ZMod P => energy_increment_ge w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3
    hint hk hEval13 hlo hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogCoeffBound hMostPrimes3 hg hR hfin hD hCover18 hε hΛ X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe
    hVNoneEq hVLeft hV₁ (ul v) (hLogUlBound v) (hv' v) (hWrapProb v)
  choose x _ hxPointwise hxd hxn hPointwise7 using hPointwise
  obtain ⟨hSignedDigits, hSecondNondegenerate, hBoundSpec, hFinalSpec⟩ := exists_digit_expansion_for_shifts (A := w.A) X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe (V (some (.inr j))) (hV₁ j) P
  have hTermNonneg : 0 ≤ shearErrorBound scaleUpper T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold shearErrorBound entropyScale
    positivity
  have hSumLe : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleUpper * T + 10 * scaleUpper ^ 2 * T + 1 ≤
      shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold shearErrorBudget
    linarith only [hTermNonneg]
  have hOneLeMulT : (1 : ℝ) ≤ scaleUpper * T := by nlinarith only [hScaleLarge, hT]
  have hKLeKSq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hOneLeKReal]
  have hDetNe : (chartMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [chartMatrix, Matrix.det_fin_two_of]
  have hNeInfty : ∀ v, D.g v 0 0 * chartMatrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * chartMatrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [chartMatrix, shear6]
  have hDetNeV : ∀ v : ZMod P, (shear6 (ul v)).det ≠ 0 := by
    intro v
    simp [shear6, Matrix.det_fin_two_of]
  have hNeV : ∀ (v : ZMod P) w', D.g w' 0 0 * shear6 (ul v) 0 1 ≠ D.g w' 0 1 * shear6 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast hcNeUl v w'
    simp only [shear6, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let extData := appendGradedData D (chartMatrix OnePoint.infty) hDetNe hNeInfty y (shearGridSize scaleUpper T) hyIntegral
  let placeData : ZMod P → LocalModels.Data2 w.A.M (k + 1) := fun v =>
    appendGradedData D (shear6 (ul v)) (hDetNeV v) (hNeV v) (x v) (shearGridSize scaleUpper T) (hxPointwise v)
  have hgi : ∀ w' : Fin k, extData.g w'.castSucc = D.g w' := fun w' => by simp [extData, appendGradedData]
  have hzi : ∀ w' : Fin k, extData.z w'.castSucc = D.z w' := fun w' => by simp [extData, appendGradedData]
  have hExtR : ∀ w' : Fin k, extData.R w'.castSucc = D.R w' := fun w' => by simp [extData, appendGradedData]
  have hPlaceG : ∀ v (w' : Fin k), (placeData v).g w'.castSucc = D.g w' := fun v w' => by simp [placeData, appendGradedData]
  have hPlaceZ : ∀ v (w' : Fin k), (placeData v).z w'.castSucc = D.z w' := fun v w' => by simp [placeData, appendGradedData]
  have hPlaceR : ∀ v (w' : Fin k), (placeData v).R w'.castSucc = D.R w' := fun v w' => by simp [placeData, appendGradedData]
  have hExtGLast : extData.g (Fin.last k) = chartMatrix OnePoint.infty := by simp [extData, appendGradedData]
  have hExtZLast : extData.z (Fin.last k) = y := by simp [extData, appendGradedData]
  have hExtRLast : extData.R (Fin.last k) = shearGridSize scaleUpper T := by simp [extData, appendGradedData]
  have hgl : ∀ v, (placeData v).g (Fin.last k) = shear6 (ul v) := fun v => by simp [placeData, appendGradedData]
  have hPlaceZLast : ∀ v, (placeData v).z (Fin.last k) = x v := fun v => by simp [placeData, appendGradedData]
  have hPlaceRLast : ∀ v, (placeData v).R (Fin.last k) = shearGridSize scaleUpper T := fun v => by simp [placeData, appendGradedData]
  have hHiCoe : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hLoCoe : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg
  have hLoPos : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have hLoLeHi : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hRatioLe : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [hHiCoe, hLoCoe]; exact hRatioLe10
  have hsq := Real.sq_sqrt hMemSpec
  have hs0 := Real.sqrt_nonneg (selfPairingSum n b)
  have hKSqNonneg : 0 ≤ (k : ℝ) ^ 2 * scaleUpper * T := by positivity
  have hz2 : ∀ w', norm2 (D.z w') ^ 2 ≤ selfPairingSum n b + 3 * scaleUpper * T * e₁ := by
    intro w'
    have h2 : norm2 (D.z w') ^ 2 ≤ (√(selfPairingSum n b) + e₁) ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) (hzBound w') 2
    have h3 := mul_le_mul_of_nonneg_right hValSpec hENonneg2
    have h4 := mul_le_mul_of_nonneg_right he₁ hENonneg2
    have h5 : scaleUpper * e₁ * 1 ≤ scaleUpper * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg hMulSpecNonneg hENonneg2)
    nlinarith only [h2, hsq, h3, h4, h5]
  have hScaledZNormSqBound : ∀ w', (k : ℝ) ^ 2 * norm2 (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * selfPairingSum n b +
      shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * scaleUpper * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleUpper * T := by
      nlinarith only [hKSqNonneg, hENonneg2]
    nlinarith only [h1, h2, hSumLe, hMulSpecNonneg, hTPos4]
  have hCostNonneg : 0 ≤ shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleUpper * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [hENonneg2]
      positivity
    nlinarith only [this, hSumLe, hMulSpecNonneg, hTPos4]
  have hFiberNormBound : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ k * (scaleUpper * T + e₁) := by
    refine (norm_generic_fiber_le_sum D (by simp)).trans ?_
    calc ∑ w', norm2 (D.z w') ≤ ∑ summandIndex : Fin k, (scaleUpper * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (hzBound w').trans (by linarith only [hValSpec])
      _ = k * (scaleUpper * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (scaleUpper * T)) ≤ 300 * ((k : ℝ) ^ 2 * scaleUpper * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hKLeKSq (by positivity : (0 : ℝ) ≤ scaleUpper * T), hKSqNonneg]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * scaleUpper * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right hKLeKSq hENonneg2
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (scaleUpper * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, hOneLeMulT]
      nlinarith only [h3, h4, hENonneg2, hKSqNonneg]
    have hScaledErrorIdentity : 100 * ((k : ℝ) ^ 2 * scaleUpper * T) * e₁ + 300 * ((k : ℝ) ^ 2 * scaleUpper * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleUpper * T := by ring
    nlinarith only [hFiberNormBound, h1, h2, hScaledErrorIdentity, hSumLe, hMulSpecNonneg, hTPos4]
  have hAux := hNotMaxIdeal
  have hYSpec := hySpec extData hgi hzi hExtR hExtGLast hExtZLast hExtRLast
  rw [← hHiCoe] at hYSpec
  have hLoBound : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (totalWeight5 n (b none) +
      profileMassSum n (fun a : σ₀ => b (some (.inl a)))) - shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm2 ((placeData v).supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
    intro v
    rw [hLoCoe]
    exact hPointwise7 v (placeData v) (hPlaceG v) (hPlaceZ v) (hPlaceR v) (hgl v) (hPlaceZLast v) (hPlaceRLast v)
  have hHiLowerBound : -(k * (hi.toNNReal : ℝ) * (profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) +
      (totalWeight5 n (b none) + profileMassSum n (fun a : σ₀ => b (some (.inl a)))))) -
      shearErrorBudget scaleUpper T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', pairing2 (D.z w') (hSignedDigits.neg2 w.A.toEquivariantModel) := by
    rw [hHiCoe]
    set M := profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) +
      (totalWeight5 n (b none) + profileMassSum n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', pairing2 (D.z w') (hSignedDigits.neg2 w.A.toEquivariantModel) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ summandIndex : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg hSignedDigits hSecondNondegenerate w'
    have h1 := mul_le_mul_of_nonneg_left hsum hHiNonneg
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleUpper * T := by
      have hErrorMulTNonneg : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [hENonneg2]
        positivity
      have h3 : hi * (k : ℝ) ≤ scaleUpper * (k : ℝ) ^ 2 :=
        mul_le_mul hhi hKLeKSq (by positivity) hMulSpecNonneg
      have hpos : 0 ≤ scaleUpper * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 hErrorMulTNonneg, hpos]
    nlinarith only [h1, h2, hSumLe, hMulSpecNonneg, hTPos4]
  have key := endomorphismOrders_le_of_extension (A := w.A) P hOneLeK D extData placeData hgi hzi hExtR hPlaceG hPlaceZ hPlaceR hLoPos hLoLeHi hθ hThetaLeOne hRatioLe
    (fun v => partitionValue w.A.toEquivariantModel fun ω => (shift2 X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul hBoundSpec (fun v => hFinalSpec (ul v)) hq x hyIntegral hxPointwise hExtGLast hExtZLast hExtRLast hgl hPlaceZLast hPlaceRLast hyStep hxd hCostNonneg hScaledZNormSqBound hAux hYSpec
    hLoBound hHiLowerBound hyAux hxn hδ v
  rw [hHiCoe, hLoCoe] at key
  exact key

end ZeroEstimates
