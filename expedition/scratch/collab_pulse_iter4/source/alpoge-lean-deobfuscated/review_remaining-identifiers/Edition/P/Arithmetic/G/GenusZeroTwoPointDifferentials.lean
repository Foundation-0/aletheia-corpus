/- Reading edition
For a genus zero curve with two distinct places, constructs a coordinate with simple zero
and pole there, derives rotation constraints on automorphisms, and finds a normalized
quadratic differential spanning the space.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace GenusZeroTwoPoints

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem coeff_le_degree_of_nonneg3 (D : Divisor2 L K) (h : ∀ Q, 0 ≤ D Q) (P : Place5 L K) : D P ≤ D.indexWeight := by
  classical
  unfold Divisor2.indexWeight Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem eq_one_of_fixes_generator (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem multiplier_mul_eq_one_and_swap (hC : FunctionFieldInputs) (hFrameAxioms : PullbackActionLaws) (X : Frame L K) (P Q : Place5 L K) (x : K)
    (hxP : P.order3 x = 1) (hxQ : Q.order3 x = -1) (hxR : ∀ R : Place5 L K, R ≠ P → R ≠ Q → R.order3 x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (act2 φ P = P → act2 φ Q = Q → localMultiplier φ P * localMultiplier φ Q = 1) ∧ (act2 φ P = Q → act2 φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := hFrameAxioms L K X
  have hbij := (hA φ φ).2.2.2.1
  have hAProp := (hA φ φ).2.2.2.2.1
  have hM := hC.existence3
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hxP
    exact absurd hxP (by norm_num)
  have hPhiXNeZero : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have hOrderZero10 : ∀ R : Place5 L K, R.order3 (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(act2 φ R').order_div9 hM hPhiXNeZero hx0, (hAProp R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : act2 φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : act2 φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.liftBound2 L K _ (fun R => Or.inr (hOrderZero10 R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero hPhiXNeZero hx0 hc
    have hValP := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have hValQ := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.valuation_algebraMap_eq_one3 hM hC.dualSpan hC.valZero hC.valMul, hxP, zpow_one] at hValP
    rw [hc, Q.valuation_algebraMap_eq_one3 hM hC.dualSpan hC.valZero hC.valMul, hxQ, zpow_neg_one] at hValQ
    have hPhiQNeZero : localMultiplier φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at hValQ
      exact hc0 hValQ
    rw [← hValP, hValQ, inv_mul_cancel₀ hPhiQNeZero]
  · intro hP hQ
    have hOrderZero10 : ∀ R : Place5 L K, R.order3 (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ hPhiXNeZero hx0, (hAProp R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : act2 φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : act2 φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.liftBound2 L K _ (fun R => Or.inr (hOrderZero10 R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero hPhiXNeZero hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact eq_one_of_fixes_generator (φ ^ 2) x hgen h2

theorem uniformizer5 (hC : FunctionFieldInputs) (X : Frame L K) (P Q : Place5 L K) (x : K)
    (hxP : P.order3 x = 1) (hxQ : Q.order3 x = -1) (hxR : ∀ R : Place5 L K, R ≠ P → R ≠ Q → R.order3 x = 0)
    (R : Place5 L K) (hRNeP : R ≠ P) (hRNeQ : R ≠ Q) : X.K R = -R.order3 (X.D x) := by
  have hM := hC.existence3
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hxP
    exact absurd hxP (by norm_num)
  have hTailX : ∀ R' : Place5 L K, R' ≠ Q → R'.OrderAtLeast3 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have hTailOneT : R.OrderAtLeast3 1 t := by rw [ht]; exact R.sub_val_upperTail hC.valMul (hTailX R hRNeQ)
  have hTNeZero : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.valZero L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have hTailT : ∀ R' : Place5 L K, R' ≠ Q → R'.OrderAtLeast3 0 t := fun R' h => by
    rw [ht]; exact R'.bounded_sub8 hM hC.dualSpan (hTailX R' h) (R'.ordGe_zero_algebraMap hC.valZero _)
  have hTailNegOneQ : Q.OrderAtLeast3 (-1) t := by
    rw [ht]
    exact Q.bounded_sub8 hM hC.dualSpan (Or.inr (le_of_eq hxQ.symm)) (Q.bounded_mono232 (by norm_num) (Q.ordGe_zero_algebraMap hC.valZero _))
  have hD0 : ∀ R', 0 ≤ (principalDivisor L t + Finsupp.single Q 1 : Divisor2 L K) R' := by
    intro R'
    rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hTNeZero, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.upperTail_iff_of_ne_zero hTNeZero).1 hTailNegOneQ
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.upperTail_iff_of_ne_zero hTNeZero).1 (hTailT R' h)
      omega
  have hs1 : Divisor2.indexWeight (Finsupp.single Q (1 : ℤ) : Divisor2 L K) = 1 := by simp [Divisor2.indexWeight]
  have hle := coeff_le_degree_of_nonneg3 _ hD0 R
  rw [Divisor2.degree_add3, hC.gluingBound L K t hTNeZero, zero_add, hs1, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hTNeZero,
    Finsupp.single_apply, if_neg (Ne.symm hRNeQ)] at hle
  have hto : R.order3 t = 1 := by
    have := (R.upperTail_iff_of_ne_zero hTNeZero).1 hTailOneT
    omega
  have hDerivEq : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.valSub2 L K X R t hto, hDerivEq]

theorem exists_quadratic_differential_generator (hC : FunctionFieldInputs) (X : Frame L K) (P Q : Place5 L K) (hg : genus2 L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.order3 x = 1) (hxQ : Q.order3 x = -1) (hxR : ∀ R : Place5 L K, R ≠ P → R ≠ Q → R.order3 x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) = 1 ∧
      Q.val (y * (Q.uniformizer5 / X.D Q.uniformizer5) ^ 2) = 1 := by
  have hM := hC.existence3
  have hI := hC.spaceMono
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨hDxEq, hKP⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hxP
  have hxi : Q.order3 x⁻¹ = 1 := by rw [Q.valuation_order_inv hM hx0, hxQ]; norm_num
  obtain ⟨hAtQ, hAwayQ⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have hKQ : X.K Q = -(Q.order3 (X.D x)) - 2 := by
    have := congrArg Q.order3 hlb
    rw [hM L K Q _ _ hAtQ hx0, Q.order_neg10 hM, hM L K Q _ _ (inv_ne_zero hx0) hDxEq, Q.valuation_order_inv hM hx0, hxQ] at this
    rw [hAwayQ]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hDxEq hx0)
  have hyo : ∀ R : Place5 L K, R.order3 ((X.D x / x) ^ 2) = 2 * (R.order3 (X.D x) - R.order3 x) := by
    intro R
    rw [R.order_pow18 hM (div_ne_zero hDxEq hx0), R.order_div9 hM hDxEq hx0]
    push_cast
    ring
  have hMemR : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ riemannRochSpace2 L _
    rw [hI]
    intro R
    rw [R.upperTail_iff_of_ne_zero hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, hKQ]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, uniformizer5 hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : Place5 L K, Divisor2.indexWeight (Finsupp.single R (2 : ℤ) : Divisor2 L K) = 2 :=
    fun R => by simp [Divisor2.indexWeight]
  have hDegZero : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).indexWeight = 0 := by
    rw [Divisor2.degree_add3, Divisor2.degree_add3, Divisor2.degree_zsmul, hC.degreeAdd L K X, hs, hs, hg]
    norm_num
  have hdim := hC.weightPos L K _ (le_of_eq hDegZero.symm)
  rw [hDegZero] at hdim
  have hFinrankLe : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.finiteDim L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hMemR)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.order_uniformizer hC.valNeZero
    have hCoordNe9 := P.uniformizer_ne_zero4 hC.valNeZero
    obtain ⟨hDz, hCanonicalOrder⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
    have hCApply2 := hC.dualCount L K X P x hx0
    rw [hxP, Int.cast_one] at hCApply2
    have hUpperTail9 : P.OrderAtLeast3 (-(X.K P) - 1) (X.D x / x) := by
      rw [P.upperTail_iff_of_ne_zero (div_ne_zero hDxEq hx0), P.order_div9 hM hDxEq hx0, hxP, hKP]
      omega
    have hCLower := hC.basisBound L K X P P.uniformizer5 _ hz hUpperTail9
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.uniformizer5 / X.D P.uniformizer5 := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← hCLower, hCApply2]
    have hsOrderZero : P.order3 s = 0 := by
      rw [hs, P.order_div9 hM (mul_ne_zero (div_ne_zero hDxEq hx0) hCoordNe9) hDz,
        hM L K P _ _ (div_ne_zero hDxEq hx0) hCoordNe9, P.order_div9 hM hDxEq hx0, hxP, hz]
      linarith [hKP, hCanonicalOrder]
    have hSqEq6 : (X.D x / x) ^ 2 * (P.uniformizer5 / X.D P.uniformizer5) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [hSqEq6, P.val_pow2 hC (Or.inr hsOrderZero.ge), hvs, one_pow]
  · have hz := Q.order_uniformizer hC.valNeZero
    have hCoordNe9 := Q.uniformizer_ne_zero4 hC.valNeZero
    obtain ⟨hDz, hCanonicalOrder⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 Q hz
    have hCApply2 := hC.dualCount L K X Q x hx0
    rw [hxQ] at hCApply2
    have hUpperTail9 : Q.OrderAtLeast3 (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.upperTail_iff_of_ne_zero (div_ne_zero hDxEq hx0), Q.order_div9 hM hDxEq hx0, hxQ, hKQ]
      omega
    have hCLower := hC.basisBound L K X Q Q.uniformizer5 _ hz hUpperTail9
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.uniformizer5 / X.D Q.uniformizer5 := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← hCLower, hCApply2]
      push_cast
      ring
    have hsOrderZero : Q.order3 s = 0 := by
      rw [hs, Q.order_div9 hM (mul_ne_zero (div_ne_zero hDxEq hx0) hCoordNe9) hDz,
        hM L K Q _ _ (div_ne_zero hDxEq hx0) hCoordNe9, Q.order_div9 hM hDxEq hx0, hxQ, hz]
      linarith [hKQ, hCanonicalOrder]
    have hSqEq6 : (X.D x / x) ^ 2 * (Q.uniformizer5 / X.D Q.uniformizer5) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [hSqEq6, Q.val_pow2 hC (Or.inr hsOrderZero.ge), hvs]
    norm_num

end GenusZeroTwoPoints

theorem genus_zero_two_point_holds : SchemeSettingImplication := by
  intro hC hFrameAxioms L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.weightGlobal L K P Q hg hPQ
  exact ⟨fun φ => GenusZeroTwoPoints.multiplier_mul_eq_one_and_swap hC hFrameAxioms X P Q x hxP hxQ hxR hgen φ,
    GenusZeroTwoPoints.exists_quadratic_differential_generator hC X P Q hg hPQ x hxP hxQ hxR⟩

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
