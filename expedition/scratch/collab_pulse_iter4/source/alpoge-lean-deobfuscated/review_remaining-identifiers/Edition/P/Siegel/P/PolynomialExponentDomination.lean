/- Reading edition
Finds a single exponent such that given polynomial expressions in sizes, degrees and a
real parameter are dominated by a power of their combined size, for use in height
estimates.
-/

import P.Siegel.T.ThetaCharacteristicsAndCuspLimits
import P.Siegel.R.ReducedPointLevelStructureBounds
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}

theorem exists_exponent_dominating_bounds (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have hTwoLeSumPowOne : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have hDLeSumPowM : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) b1 m)
  have hXAddTwoXZLeSumPowFive : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := GaloisActionOnDomainPoints.add_le_pow_add_add_one hW b1 (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) hTwoLeSumPowOne (GaloisActionOnDomainPoints.mul_le_pow_add6 hW h3 b1 b2))
  have hOneLePowZero : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW hDLeSumPowM hXAddTwoXZLeSumPowFive) hTwoLeSumPowOne) c) (Nat.le_add_right _ _),
    GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) (hk.trans (GaloisActionOnDomainPoints.natCast_le_pow hW k))
      (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW hDLeSumPowM hOneLePowZero) hXAddTwoXZLeSumPowFive) hOneLePowZero)) (Nat.le_add_left _ _)⟩
theorem filtrationScore_le_genericInner {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : integralClosureSubring T →+* F} (polynomialGrowthLiftSubring : ImportedModel S X Z T ξ ev N) (i : Fin m) : FrobeniusProjectiveFiltration.indexWeight T (N * ξ i) ≤ X := by
  have := polynomialGrowthLiftSubring.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := baseKernel T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (baseKernel T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := baseKernel T) a).trans polynomialGrowthLiftSubring.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem eval_specialization_eq_zero {σ L : Type} [Field L] {T : σ → L} (φ : integralClosureSubring T →+* ℂ) {a : L} (h : a ∈ integralClosureSubring T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (intPolyEval T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, intPolyEval T f ∈ integralClosureSubring T := FrobeniusProjectiveFiltration.aeval_mem (integralClosureSubring T) (FrobeniusProjectiveFiltration.var_mem_rational_hull T)
  rw [Polynomial.eval₂_eq_sum_range, FrobeniusProjectiveFiltration.val_sum12 φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), FrobeniusProjectiveFiltration.val_zero2] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FrobeniusProjectiveFiltration.val_mul52 φ (h2 _) (pow_mem h k), FrobeniusProjectiveFiltration.eval_hom_apply, FrobeniusProjectiveFiltration.valuation_pow2 φ h, FrobeniusProjectiveFiltration.val_aeval6 φ (FrobeniusProjectiveFiltration.var_mem_rational_hull T)]; rfl

theorem admissible_of_index (routing_lower_bound : GramDeterminantBounds) (p1 : FrobeniusProjectiveFiltration.hMulBound6) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : ThetaAndLieBounds.IntegerRelationBound) : sourceThreeBounds := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, hExpansion⟩, -⟩, -, ce, hFinalCondition⟩
  obtain ⟨C, hC⟩ := hSizeBound9 g M c' 𝒯 hExpansion c1
  obtain ⟨e, he⟩ := exists_exponent_dominating_bounds m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ polynomialGrowthLiftSubring hX hY hZSpec W hW p hp ⟨q, a, q0, hQSpec, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := hZSpec.periodPoints2 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_finSuccEquiv_apply]
  have hValXi : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (mem_closure_of_nat_mul_mem polynomialGrowthLiftSubring.pos (polynomialGrowthLiftSubring.hs i).1), FrobeniusProjectiveFiltration.val_natCast2, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, hPSpec⟩ := h3 _ L T polynomialGrowthLiftSubring.basis _ (polynomialGrowthLiftSubring.hs i).1
      have hPhiBound := eval_specialization_eq_zero φ (polynomialGrowthLiftSubring.hs i).mem_adjoin (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hValXi] at hPhiBound
      have := GaloisActionOnDomainPoints.scaled_root_isIntegral_degree_le a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (hPSpec _ _ (one_le_pow₀ one_le_two) (polynomialGrowthLiftSubring.hs i) k)).1) _ hPhiBound
      exact ⟨this.1, this.2.trans (a2 ▸ filtrationScore_le_genericInner polynomialGrowthLiftSubring i)⟩
  obtain ⟨k, hKSpec, hKAddTwo, hKCondition⟩ := GaloisActionOnDomainPoints.exists_finite_field_containing _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast polynomialGrowthLiftSubring.pos.ne')
  have hPMem : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (hKCondition i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hKAdmissible : ThetaAndLieBounds.Support2 M k (zilber_pink_main p.2) := ⟨hτ, hKSpec, hz ▸ hPMem _, fun c₁ c => by
    have := div_mem (hPMem (I.u c)) (hPMem (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, valueRatio, valueRatio, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : ThetaAndLieBounds.HasIntegralHeightBound M k (zilber_pink_main p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / thetaConstantAtLevel M (zilber_pink_main p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← valueRatio, ← (hr c).1, mul_assoc]
    refine ⟨hKCondition _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have hValCompSigma : ∀ x ∈ integralClosureSubring T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx, FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx]; rfl
    have b1 := (polynomialGrowthLiftSubring.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [hValCompSigma _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [hValCompSigma _ (polynomialGrowthLiftSubring.hs _).mem_adjoin, hValXi] at b1
    have b2 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, hNOne⟩ := he X Y _ W hX hY hW (by simpa using hKAddTwo)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := hFinalCondition _ k _ hKAdmissible ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨witness, hWitnessSpec⟩ := (hComp11 g γ _).2 M c' 𝒯 k hExpansion hM hKAdmissible
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [imagPartMatrix, show sym (act5 γ (blockComponent3 false p.2.1)) = _ from sym_of_isSymm (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).1.1]
  exact ((hC _ k _ (ReducedLevelBounds.reduced_mono2 hγ c2 c1.le) witness (hWitnessSpec _ ho) i j).trans hNOne).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end Siegel2.uniformHeightOrSubspace.R
