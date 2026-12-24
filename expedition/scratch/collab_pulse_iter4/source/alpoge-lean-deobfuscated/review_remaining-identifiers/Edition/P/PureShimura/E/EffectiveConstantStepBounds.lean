/- Reading edition
Proves stepwise effective constant estimates, deriving one bound from another using
torsion and integrality inputs, and combines them to show a constant bounded by an
explicit tower function exists.
-/

import P.SpecialPoints.C.ChosenConstantsFromStatements
import P.PureShimura.C.ConjugateCoefficientNormEstimates
import P.PureShimura.G.GaloisClosureAndDerivationExtension
import P.PureShimura.T.TaggedRankFromGrowthAndNewtonSums

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial
theorem coefficient_bound_step (e : ℕ) : PureShimuraBounds2.EffectiveStabilizerBounds.C.firstScheduleConst e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ hKappa hY
  obtain ⟨-, -, -, hDerivative, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (hDerivative i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (hDerivative i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = basisCombination4 x φ P ∧
      (∀ b, isShiftedHomogeneous (P b) (κ b) (κ a + d)) ∧ ∀ b, coeffsIn algebraicSubring (P b) :=
    fun i a => exists_coeffs_of_boundedRepresentation x φ κ algebraicSubring (κ a + d) _ ((hφ a).2 i)
  choose Q hQ hQDegree hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M hAtlasBound hM using fun i a b => exists_conjCoeffNorm_bound_of_algebraic (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have hLNonneg : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hAtlasBound i a b
  have hL : ∀ τ i a, ∑ b, conjCoeffNorm τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => hAtlasBound i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => hAtlasBound i' a' b) (Finset.mem_univ i)))
  have hDegreeRange : isShiftedHomogeneous 𝔇 0 (d + 1) := isShiftedHomogeneous_of_isHomogeneous 𝔇 (d + 1) hh
  have hSupportCardNonneg : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, conjCoeffNorm τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold conjCoeffNorm
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (hKappa μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSupportCardBound : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := card_support_le_of_shifted_homogeneous 𝔇 (d + 1) hDegreeRange
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have hIntegralOnSf : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (hKappa μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => hIntegralOnSf z hz
  let coeffRing : Subring ℂ := K.toSubalgebra.toSubring
  have hDCoeffsMem : coeffsIn coeffRing 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem coeffRing
  have hQCoeffsMem : ∀ i a b, coeffsIn coeffRing (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem coeffRing
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have hInitialEvalEq : basisCombination4 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold basisCombination4
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, isShiftedHomogeneous (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact isShiftedHomogeneous_zero _ _
  have hInitialCoeffsMem : ∀ b, coeffsIn coeffRing (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem coeffRing
      · exact zero_mem coeffRing
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem coeffRing
  have hIteratedDerivativeEq := basisCombination_iteratedDerivCoeffs x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [hInitialEvalEq] at hIteratedDerivativeEq
  have hIterateDegreeBound := isShiftedHomogeneous_iteratedDerivCoeffs 𝔇 Q κ d hDegreeRange hQDegree k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← hIteratedDerivativeEq]
    exact boundedRepresentation_basisCombination x φ κ coeffRing K (fun c hc => hc) _ _ hIterateDegreeBound (coeffsIn_iteratedDerivCoeffs coeffRing 𝔇 Q hDCoeffsMem hQCoeffsMem P₀ hInitialCoeffsMem l)
  · intro τ χ hχ
    have hr0 : coeffVectorNorm τ P₀ ≤ 1 := by
      unfold coeffVectorNorm
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, conjCoeffNorm_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (conjCoeffNorm_monomial_le τ μ 1).trans (by simp)
    have hIterateNormBound := coeffVectorNorm_iteratedDerivCoeffs_le τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L hDegreeRange hQDegree (hA τ) (hL τ) hLNonneg k P₀ h0 l
    have hb := norm_basisCombination_le x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ hIterateDegreeBound
    have hBoundNonneg : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg hSupportCardNonneg (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < multinomialDenom l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hFactorialLe : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (multinomialDenom l : ℕ) := by
      have := factorial_length_le_card_pow_mul_prod l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := derivative_growth_le_exp_pow e d Y _ hY hSupportCardNonneg hSupportCardBound
    have hArithmeticBound := pow_div_le_exp_of_factorial_bound l.length k (multinomialDenom l) e _ L (Y ^ (2 * e + 5)) hF hFactorialLe hBoundNonneg hLNonneg hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (multinomialDenom l : ℂ))‖ = 1 / (multinomialDenom l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold normalizedDerivative2
    rw [Algebra.smul_def, map_mul, hχ, ← hIteratedDerivativeEq, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (multinomialDenom l : ℝ) * ‖χ (basisCombination4 x φ (iteratedDerivCoeffs 𝔇 Q P₀ l))‖
        ≤ 1 / (multinomialDenom l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hIterateNormBound.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / multinomialDenom l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArithmeticBound (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end PureShimura2.Auxiliary56
namespace PureShimura2.Auxiliary56.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem bound_step_of_torsion (fin : ThetaTorsionAndClosedSubgroupBounds) (finite_rank_holds : normalizedDerivativeIntegrality) {e c : ℕ} (arithmetic_action_preserves_curve : PureShimuraBounds2.EffectiveStabilizerBounds.C.firstScheduleConst e c) : PureShimuraBounds2.EffectiveStabilizerBounds.C.secondScheduleConst e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, finite_rank_holds⟩ := And.intro (fin e) (finite_rank_holds e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, hFin⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => exists_relation_of_integral h (f2 a).1 (mono_subring algebraic_integers_le_algebraic_numbers (f2 a).2)
  have hLogNuNonneg := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, hCBound, hKBound⟩ := arithmetic_action_preserves_curve R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => hFin _ _ ((h.shiftDerivation i).1 _ _ (f2 a).1)
      (f1 i _ (mono_subring algebraic_integers_le_algebraic_numbers (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, hNSpec⟩ := finite_rank_holds R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, hCBound, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (hFin k r a i), fun g hg => ⟨⟨mem_grade_of_monomialSpan h (fun a => (f2 a).1) hg, fun l =>
      ⟨hNSpec k g hg l, fun τ χ t => ?_⟩⟩, fun l => (hKBound k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have hOneLeYPow : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have hPowSumLe : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans hOneLeYPow), sq_nonneg Y]
  rw [show normalizedDerivative2 x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * normalizedDerivative2 x δ 𝔇 1 l g by
    rw [normalizedDerivative2, normalizedDerivative2, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((hKBound k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left hPowSumLe l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left hPowSumLe k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end PureShimura2.Auxiliary56.A
namespace PureShimura2.Auxiliary56.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem exists_bounded_constant2 {degBound5 : ℕ} (specLinear : PureShimuraBounds2.ScaleAtLeast65536 degBound5) {S : Scheme2} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hHomogeneous12 : gradedModularAlgebraAxioms) (minimalBreakpoints : ExistsGoodChart S) {n : ℕ} (_ : n ≤ degBound5) :
    ∃ c ≤ PureShimuraBounds2.A 9 degBound5, PureShimuraBounds2.EffectiveStabilizerBounds.C.specScheduleConst S n c := by
  obtain ⟨c, hCPos, hc⟩ := PureShimuraBounds2.Setup6.exists_aeval_power_bound (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, hCPos.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift specLinear (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad specLinear | apply PureShimuraBounds2.Setup6.segmentProfile specLinear | apply PureShimuraBounds2.Setup6.scale2 specLinear | apply PureShimuraBounds2.Setup6.toPoint2 specLinear), fun D Γ M w Ξ Y s 𝔇 β h x _ hEmb ch dl _ => ?_⟩
  obtain ⟨lv, hLevel⟩ := ch.level2
  have hRouting := lv.2.2.1.trans lv.2.2.2
  have hExistsDelta : ∀ Γ, GeometricPointStabilizers.GradingRep D Γ M → ∃ δ, GradedDerivationSystem (Point3 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := minimalBreakpoints D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.bounded_wronskian_power_expansion, l, hLevel⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, hDelta⟩, _, hOther⟩ := And.intro (hExistsDelta _ ⟨lv.1, lv.2.1, le_rfl, hRouting⟩) (hExistsDelta _ ⟨lv.1, lv.2.1, hRouting, le_rfl⟩)
  have ext : ∀ {a b : ModularFunctionAlgebra D M w}, (∀ y t, evalAlgHom4 y t a = evalAlgHom4 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨hEmbed, hBase, -⟩ := budget ch
  obtain ⟨_, Δ, z, hZProp, em, -⟩ := ch.emb
  have hIndepBound : ∀ N, 0 < N → D.level2 N ≤ D.level2 3 → ∀ k n (f : Fin n → ModularFunctionAlgebra D M w), (∀ i, f i ∈ Point3 M w (D.level2 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.domainComplexDimension D := fun N hNPos l k n f m i =>
    em.dim N _ n (fun i => evalAtOne3 (f i)) hNPos (fun i => (((hHomogeneous12 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom hHomogeneous12 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [subst_computed_eq_eval_one y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, hTraceSpan⟩ := exists_trace_decomposition (w := w) cn height_bound_of_offdiag hHomogeneous12 ⟨lv.1, lv.2.1, hRouting, le_rfl⟩
  have en := (le_dimension D).trans hEmb
  have y2 := hLevel.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.domainComplexDimension D * (W.domainComplexDimension D + 2) ^ (W.domainComplexDimension D + 1), le_trans ?_ (hc Y y2), fun f _ => finiteRank_of_dimension_bound hDelta hEmbed ?_
    (hIndepBound M lv.1 hRouting) f fun _ => (hHomogeneous12 D M w).2.2.1.ge trivial, (⨆ k, Point3 M w (D.level2 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 hOther.inducedMap.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (hOther.inducedMap.2.1 i),
    finiteRank_of_dimension_bound hOther hEmbed le_rfl (hIndepBound 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg hBase _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.domainComplexDimension D * (W.domainComplexDimension D + 2) ^ (W.domainComplexDimension D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (hOther.inducedMap.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ Point3 M w (D.level2 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, GeometricPointStabilizers.OrbitClosuresAndStabilizers.weighted_sections_antitone lv.2.2.1 a, b⟩) m
  choose v hWitness using (hTraceSpan k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (hWitness i₀ y t).trans (e₀ k r m y t)⟩,
    coeff_charpoly_mem _ v fun j => ?_⟩
  obtain ⟨u, u1, hUSpec⟩ := (hTraceSpan _ _ (pow_mem_graded4 hDelta m j)).1
  exact (ext fun y t => by simp only [hUSpec, map_sum, map_pow, hWitness] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end PureShimura2.Auxiliary56.A
