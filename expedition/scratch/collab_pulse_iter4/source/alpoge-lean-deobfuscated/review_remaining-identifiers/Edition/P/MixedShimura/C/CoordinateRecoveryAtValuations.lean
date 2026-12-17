/- Reading edition
Shows local weight bounds combine over finite unions, defines when valuations of
coordinates are recovered from a uniformizer and integer exponents, and constructs such
exponents at suitable primes.
-/

import P.MixedShimura.H.HeightWeightsAndSpecialTranslates
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open Siegel2.uniformHeightOrSubspace.AnalyticRigidity (encodedChartWitness)

theorem local_weight_exists_union (wt : WeightedTensor) {k : ComplexSubfield} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, LaurentPoly k (P i) (t i)) : LaurentPoly k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem valuation_bound_add_of_prime_cover (wt : WeightedTensor) {k : ComplexSubfield} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : LaurentPoly k P t)
    (h' : LaurentPoly k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : LaurentPoly k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def hVolumeBound {k : ComplexSubfield} (u : PreservesUpper g r M → k) (normSq8 : UpperIndex r → ℕ) (C N₀ : ℕ) (c₁ : LayeredIndex g M) (a : PreservesUpper g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : AuxVar2 g, ∀ c, Siegel2.uniformHeightOrSubspace.SchemeClass b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * normSq8 c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * normSq8 c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem exists_coordinate_recovery (M0 : 0 < M) {T : CoordinateFamily (g + r)} {k : ComplexSubfield} [NumberField k] {y : PreservesUpper g r M × PreservesUpper g r M → k} (hy : specializationData4 M T k y)
    {U : Finset (LayeredIndex g M)} (hU : IsCharacteristicCover U) (off : ∀ c ∈ U, MixedShimura2.co M T (none, c) ≠ 0) {normSq8 : UpperIndex r → ℕ} (n0 : normSq8 none = 0)
    (n1 : ∀ o, normSq8 o ≤ r ∧ (o ≠ none → 0 < normSq8 o)) (C : ℕ) {A : ℕ} (hAPos9 : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (hValM2 : O.valuation (M : ℂ) = 1) (hNotGood : ¬ maximalThetaAtPlace M T O)
    (scaleChain : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : LayeredIndex g M) (a : PreservesUpper g r M → Fin (A + (C + 1) * A * A * r)),
      hVolumeBound (fun c => y (c, none, c₀)) normSq8 C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (LayeredIndex g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, hMax2⟩ := Finite.exists_max fun c => O.valuation (MixedShimura2.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 hNotGood
  obtain ⟨c₁, hc1Mem, hIsFormula⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (MixedShimura2.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ hc1Mem))).trans_le (hMax2 c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (MixedShimura2.co M T x) / O.valuation (MixedShimura2.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, coordinateRatio, map_div₀]
  have hInvEntry : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, coordinateRatio, coordinateRatio, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ hc1Mem)) d0.ne' this.symm
  obtain ⟨π, hPiNe6, hValLt9, hPiProp, ord⟩ := exists_uniformizer_of_prime_lt_one (k := k) pp vp
  have hStepAux5 : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => hPiNe6 (Subtype.ext e))
  have : ∀ x : PreservesUpper g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → Siegel2.uniformHeightOrSubspace.SchemeClass b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := scaleChain _ x0 π hValLt9
    have a2 := scaleChain ((none, c₀), x) (by rw [hInvEntry]; exact inv_ne_zero x0) π hValLt9
    rw [hInvEntry, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ hStepAux5 hValLt9] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ hStepAux5 hValLt9] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ hStepAux5 hValLt9, ← e, v]
      exact div_le_one_of_le₀ (hMax2 c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ hStepAux5 hValLt9, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (hMax2 c').trans h⟩
  choose b b1 b2 hPolyBound14 hEncodeIff using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (hPolyBound14 (none, c₁) rfl)
  have hBetaPos : 0 < β := by have := (hEncodeIff _ z0).2 rfl hIsFormula; omega
  have hBetaLe : β ≤ A := by have := b2 (none, c₁); omega
  have : ∀ x : PreservesUpper g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * normSq8 x.1 : ℕ) := fun x => by
    have k1_2 : (C + 1) * A * β * normSq8 x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ hBetaLe) (n1 _).1
    have k2 : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * normSq8 x.1 := by
      by_cases h : x.1 = none
      · exact .inl (hPolyBound14 x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ hBetaPos)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := b1 x
    have := b2 x
    generalize (C + 1) * A * β * normSq8 x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have hCastEq : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := hCastEq c₁; omega
  refine ⟨c₀, c₁, a, hValM2, z0, hBetaPos.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, hPiNe6, hValLt9, hPiProp,
    fun x h => ?_⟩
  · have := (hEncodeIff _ h).2 rfl cl
    have := hCastEq c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * normSq8 x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨b1 x, b2 x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(hEncodeIff _ h).1, (hEncodeIff _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ hStepAux5.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem refinement_statement_of_inputs (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (hM : isBoundedMeasurable2) : TameLevelAssembly := by
  intro hC h2 wt b1 _ g M lw r
  classical
  have M0 := pos_of_level_witness lw
  obtain ⟨m, I, hI⟩ := exists_refinement_witness_index g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨normSq8, n0, n1⟩ := exists_weight_encoding_dot_self r
  obtain ⟨c', 𝒯, hFamilyCondition, hT⟩ := lw.2.1 g (.inl rfl)
  have hMApplied := hM g r M c' 𝒯 hFamilyCondition
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (LayeredIndex g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) = q := ⟨_, rfl⟩
  have chartTwoMul := (encodedChartWitness.const 2).mul encodedChartWitness.id2
  have chartScaled := (encodedChartWitness.const (C + 1)).mul chartTwoMul
  have pE := chartTwoMul.add ((chartScaled.mul chartTwoMul).mul (encodedChartWitness.const r))
  have chartPowQ := (encodedChartWitness.const q₀).mul ((encodedChartWitness.const q₀).mul (pE.pow q))
  have chartProduct := (((encodedChartWitness.const 2).mul pE).add (encodedChartWitness.const 1)).mul ((encodedChartWitness.const 1).add (chartScaled.mul (encodedChartWitness.const r)))
  have chartSum := ((chartTwoMul.mul (chartPowQ.mul ((encodedChartWitness.const m).mul chartProduct))).add pE).add (encodedChartWitness.const 2)
  obtain ⟨e, he⟩ := (encodedChartWitness.const (M + 1)).add ((chartPowQ.add (encodedChartWitness.const 1)).mul (chartSum.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := exists_nat_pow_compare_bound A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, hProdNeZero⟩, hOffBound⟩ := hMApplied.off T hy.1
  have hLocalBound := fun O p => exists_coordinate_recovery (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 hProdNeZero) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top hLocalBound
  generalize (C + 1) * (2 * a) = N₀ at top hLocalBound
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have hPPowNonneg : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have hNMulPPowNonneg : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  have hYSpec := ht_nonneg y
  obtain ⟨H, hb, hH⟩ := exists_height_scale_bound y
  have hPowEightMSqEqOne : Special2.seq2 M ^ (8 * M ^ 2) = 1 := Siegel2.uniformHeightOrSubspace.R.exp_pow_eq_one M0
  have hEightMSqNe : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : LayeredIndex g M) (o : PreservesUpper g r M → ℕ), (∀ x, o x ≤ E) →
      LaurentPoly k (hVolumeBound (fun x => y (x, none, c₀)) normSq8 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o hOrder
    by_cases ex : ∃ O, hVolumeBound (fun x => y (x, none, c₀)) normSq8 C N₀ c₁ o O
    swap
    · exact local_weight_of_never (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, hNum, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have intToComplex : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : MixedShimura2.co M T (none, c₀) ≠ 0 := fun e => intToComplex (by rw [← hz, hy.2.2, coordinateRatio, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : CoordinateFamily r) ∈ baseChangeSubmodule ℂ (symmetricSpan r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := co_add_grid_corner l b1 M span_closed_under_operations hy.1 hS
    have w₁ := (((l.hMatrixInput g r).2.2 T hy.1).2.2.2.2.2 _ span_closed_under_operations).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + idempotent_combination_mul g _ = T₁ at sh w₁
    replace sh : ∀ x, MixedShimura2.co M T₁ x = MixedShimura2.co M T x * z ^ (N₀ * normSq8 x.1) := fun x => by
      have e : indexedQuadraticForm2 1 x.1 = normSq8 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [indexedQuadraticForm2, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, indexed_quadratic_form_smul, e, Siegel2.ex]
      nth_rewrite 2 [← exp_log intToComplex]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : MixedShimura2.co M T₁ (none, c₀) = MixedShimura2.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : specializationData4 M T₁ k fun i => y i * z ^ (N₀ * normSq8 i.1.1) / z ^ (N₀ * normSq8 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [coordinateRatio, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, coordinateRatio]⟩
    obtain ⟨u, hu⟩ : ∃ u : PreservesUpper g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * normSq8 x.1) = u x := ⟨_, fun _ => rfl⟩
    have hUEqZ : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have hNeZeroOfCo : ∀ x, MixedShimura2.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have hUEq : ∀ x, (u x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T₁ x := fun x => by
      rw [F.embed2, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, coordinateRatio]
    have bu : ∀ x, DegreeAndLogHeightBound H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : DegreeAndLogHeightBound H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have hHeightBound : ∀ x, DegreeAndLogHeightBound H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have hQuotHeight : ∀ x, DegreeAndLogHeightBound H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).isBetweenAt_of_affine ((hUEqZ ▸ bu _ : DegreeAndLogHeightBound H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := hOrder x; have := hOrder (none, c₁); omega))
    obtain ⟨ξ, yz, hXiProp, -, -, hyEq, hYzEq, hyBound, hInterp, hImportedBound⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : FieldInequalityAt I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [hXiProp],
      fun x => ⟨by simp only [hyEq, hUEq], by simp only [hYzEq, hUEq]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [hUEqZ] using z0, hNum, fun x => (hOrder x).trans (by omega), by rw [yz, hyEq, hUEqZ], fun x => by rw [hyEq, hYzEq],
        fun x h => by simpa [hyEq] using h, fun x h => ⟨by rw [hyEq, yz, hyBound, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, hNeZeroOfCo _ (Finset.prod_ne_zero_iff.1 hProdNeZero x h)⟩⟩, fun o => (hOffBound o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hNeZeroOfCo _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [hyBound, hInterp]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have hLogHeightZero := (hHeightBound (none, c₁)).of_logHeight_eq_zero (y := 0) Height.logHeight₁_zero W
    refine valuation_bound_mono2 ((hC I c₀ _ T₁ T₁ (symmetricSpan r) k ξ hat his (by rwa [yz]) span_closed_under_operations rfl).resolve_left
      fun o => nd (is_special_of_mem_mono hBase49 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (hImportedBound (DegreeAndLogHeightBound H · W) (hUEqZ ▸ hHeightBound _) (hLogHeightZero.of_logHeight_eq_zero (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.logHeight_root_of_unity_eq_zero hEightMSqNe (Subtype.ext hPowEightMSqEqOne)) _) hLogHeightZero hLogHeightZero hHeightBound hHeightBound hQuotHeight
          fun x => (hQuotHeight x).inv2)) (Nat.cast_nonneg _)) _)
    rintro O ⟨hValM2, -, -, -, -, π, hPiNe6, hValLt9, hMax2, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have hStepAux5 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => hPiNe6 (Subtype.ext e)
    have hValZEq : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := hUEqZ ▸ ord _ (hUEqZ ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' hValLt9.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow hNum.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, hValZEq, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ hStepAux5)
    refine ⟨hImportedBound (fun x => (x : ℂ) ∈ O) (hUEqZ ▸ mem _) ((O.valuation_le_one_iff _).1 (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.val_eval2_eq_zero O hEightMSqNe hPowEightMSqEqOne).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, hValZEq]; exact pow_lt_one' hValLt9 hNum.ne',
      fun O' e p j pp hPoint _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := target_matches e
    obtain ⟨N, s', k1_2, k2, hLower, hWeightedMulLe⟩ := h2 g r M lw c₀ T₁ k _ (symmetricSpan r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) span_closed_under_operations pp (by omega)
      (by rw [map_mul, valuation_cast_eq_one_of_comap_eq e hValM2, vp, one_mul]) π.2 (fun e => hPiNe6 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 hValLt9)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (hMax2 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using hValZEq))
      fun h => by have := Nat.le_of_dvd hNum h; have := hOrder (none, c₁); omega
    rw [yz]
    exact ⟨N, s', k1_2, k2, hLower, fun a η D i _ => hWeightedMulLe a η D i⟩
  have f1 := local_weight_exists_union wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases hyPos : y i = 0
      · exact local_weight_of_never (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 hyPos
      · exact valuation_bound_mono2 ((wt k).2.2.1 (y i) (2 * a) hyPos (by omega)) (fun O h => h.2) le_rfl
  have f2 := local_weight_exists_union wt _ _ fun c₀ => local_weight_exists_union wt _ _ fun c₁ => local_weight_exists_union wt _ _ fun o : PreservesUpper g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine valuation_bound_mono2 (valuation_bound_add_of_prime_cover wt ((wt k).2.1 M M0) (valuation_bound_add_of_prime_cover wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact hLocalBound O p pp vp v h fun i hyPos π hValLt9 => not_le.1 fun le => hn ⟨i, hyPos, π, hValLt9, le⟩
  · have := scaled_weight_fraction_le (n := n) (w := m * W) (P := P) hYSpec A2 a1 (by omega)
    have := Real.log_le_self hMNonneg
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hYSpec (by positivity) (by push_cast; linarith)
    linarith
end MixedShimura2.Special2.OrbitCountingAndSpecialization
