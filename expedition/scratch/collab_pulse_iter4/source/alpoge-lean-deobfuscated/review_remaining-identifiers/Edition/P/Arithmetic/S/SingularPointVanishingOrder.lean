/- Reading edition
Proves that at a planar singular point, where a partial derivative of the defining
polynomial vanishes, the unique place above it gives the coordinate difference vanishing
order at least two.
-/

import P.Arithmetic.B.BivariateEvaluationRegularity

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus

open ArithmeticCore.ValuedFunctionFields

private theorem fin_two_eq_of_ne_of_ne {i lt varIdx2 : Fin 2} (hNonzero : lt ≠ varIdx2) (hi : i ≠ varIdx2) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases varIdx2 <;> simp_all

private theorem eval2_polyInVar_eq_aeval {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt varIdx2 : Fin 2}
    (hNonzero : lt ≠ varIdx2) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (polyInVar varIdx2 g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w varIdx2) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polyInVar, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polyInVar, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polyInVar, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = varIdx2
    · subst hi
      simp
    · have hEq := fin_two_eq_of_ne_of_ne hNonzero hi
      subst hEq
      simp [hi]

private theorem derivative_polyInVar_eq_pderiv {k : Type} [Field k] (varIdx2 : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (polyInVar varIdx2 g) = polyInVar varIdx2 (MvPolynomial.pderiv varIdx2 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polyInVar, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polyInVar, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polyInVar, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = varIdx2
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem regular_and_val_aeval {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    (hL : FunctionFieldInputs) (P : Place5 k K) {x : K} (hx : P.OrderAtLeast3 0 x) (q : Polynomial k) :
    P.OrderAtLeast3 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.ordGe_zero_algebraMap hL.valZero c, P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.val_add16 hL.existence3 hL.dualSpan hL.valZero hL.valMul hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.dualSpan k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul ih.1 hx, ih.2]
    exact ⟨by simpa using P.bounded_mul67 hL.existence3 ih.1 hx, rfl⟩

theorem vanishing_order_two_of_pderiv_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (lt varIdx2 : Fin 2) (hNonzero : lt ≠ varIdx2) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (hMonic75 : (polyInVar varIdx2 g).Monic)
    (hDegEq23 : ((polyInVar varIdx2 g).natDegree : ℤ) = (principalDivisor k (v lt)).poleDegree)
    (hgen : IntermediateField.adjoin k {v lt, v varIdx2} = ⊤)
    (hreg : ∀ Q : Place5 k F, Q.OrderAtLeast3 0 (v lt) → Q.OrderAtLeast3 0 (v varIdx2))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : Place5 k F, ∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : Place5 k F, (∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : Place5 k F, (∀ i, Q'.OrderAtLeast3 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv varIdx2 g) = 0 →
      Q.OrderAtLeast3 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨hSupBound4, hFieldProp⟩ := hL.auxB2 k F _ hF0
  obtain ⟨-, hpd⟩ := hL.poleDegree k F (v lt) hnc
  set adjField : IntermediateField k F := IntermediateField.adjoin k {v lt} with hFieldDef2
  have := hSupBound4
  have := hFieldProp
  obtain ⟨t0, ht0Map⟩ : ∃ t0 : adjField, algebraMap adjField F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (polyInVar varIdx2 g).natDegree = Module.finrank adjField F := by exact_mod_cast hDegEq23.trans hpd
  obtain ⟨H, hHDef⟩ : ∃ H : Polynomial adjField, H = (polyInVar varIdx2 g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, hPolyDef⟩ :
      ∃ h0 : Polynomial k, h0 = (polyInVar varIdx2 g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have hHMonic : H.Monic := hHDef ▸ hMonic75.map _
  have hHDegree : H.natDegree = Module.finrank adjField F := by rw [hHDef, hMonic75.natDegree_map, hn]
  have hcomp : (algebraMap adjField F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← ht0Map]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k adjField F) t0 q).symm
  have hHs : Polynomial.aeval (v varIdx2) H = 0 := by
    rw [hHDef, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval2_polyInVar_eq_aeval hNonzero v g, hg]
  have hAevalEval : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have hEvalRoot2 : h0.eval (p varIdx2) = 0 := by
    rw [hPolyDef, Polynomial.eval_map, eval2_polyInVar_eq_aeval hNonzero p g, hAevalEval, hp]
  have hPderivZeroImp : MvPolynomial.eval p (MvPolynomial.pderiv varIdx2 g) = 0 →
      (Polynomial.derivative h0).eval (p varIdx2) = 0 := by
    intro hd
    rw [hPolyDef, Polynomial.derivative_map, derivative_polyInVar_eq_pderiv, Polynomial.eval_map,
      eval2_polyInVar_eq_aeval hNonzero p, hAevalEval, hd]
  have hint : IsIntegral adjField (v varIdx2) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin adjField {v varIdx2} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v varIdx2} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have hMinpolyDeg : (minpoly adjField (v varIdx2)).natDegree = Module.finrank adjField F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hHEqMinpoly : H = minpoly adjField (v varIdx2) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hHMonic
      (minpoly.dvd adjField _ hHs) (by rw [hHDegree, hMinpolyDeg])
  have hχs : Polynomial.aeval (v varIdx2) (LinearMap.mulLeft adjField (v varIdx2)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft adjField (v varIdx2))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul adjField F) (v varIdx2)
      (LinearMap.mulLeft adjField (v varIdx2)).charpoly
    have h3 := congrArg (fun f : Module.End adjField F => f 1) (h2.symm.trans h1)
    simpa using h3
  have hCharpolyEq : (LinearMap.mulLeft adjField (v varIdx2)).charpoly = H := by
    rw [hHEqMinpoly]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd adjField _ hχs)
      (by rw [LinearMap.charpoly_natDegree, hMinpolyDeg])
  obtain ⟨u0, huDef2⟩ : ∃ u0 : adjField, u0 = t0 - algebraMap k adjField (p lt) := ⟨_, rfl⟩
  have hMapU : algebraMap adjField F u0 = v lt - algebraMap k F (p lt) := by
    rw [huDef2, map_sub, ht0Map, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hMapU
    exact hu hMapU.symm
  have ht0Ne : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at ht0Map
    exact hnc 0 (by rw [map_zero, ht0Map])
  have hTailTransfer : ∀ Q : Place5 k F, Q.OrderAtLeast3 1 (v lt - algebraMap k F (p lt)) → (Q.le_ack_five_factorial_add adjField).OrderAtLeast3 1 u0 := by
    intro Q hQ
    have h1 := (Q.upperTail_iff_of_ne_zero hu).mp hQ
    rw [← hMapU, hL.regular6 k adjField F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.le_ack_five_factorial_add adjField).order3 u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.ramificationIndex adjField) : (0 : ℤ) ≤ _)]
  have hTailNonzero : ∀ Q : Place5 k F, (Q.le_ack_five_factorial_add adjField).OrderAtLeast3 1 u0 → Q.ramificationIndex adjField ≠ 0 →
      Q.OrderAtLeast3 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← hMapU, hL.regular6 k adjField F Q u0 hu0]
    have h1 := ((Q.le_ack_five_factorial_add adjField).upperTail_iff_of_ne_zero hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.ramificationIndex adjField := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : Place5 k adjField, P0.OrderAtLeast3 1 u0 → P0.OrderAtLeast3 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [huDef2] at h
    refine ⟨?_, P0.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul h⟩
    have e : t0 = (t0 - algebraMap k adjField (p lt)) + algebraMap k adjField (p lt) := by ring
    rw [e]
    exact hL.dualSpan k adjField P0 0 _ _ (P0.bounded_mono232 (by norm_num) h) (P0.ordGe_zero_algebraMap hL.valZero _)
  have hTailZero : ∀ Q : Place5 k F, (Q.le_ack_five_factorial_add adjField).OrderAtLeast3 1 u0 → Q.OrderAtLeast3 0 (v varIdx2) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.le_ack_five_factorial_add adjField).upperTail_iff_of_ne_zero ht0Ne).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← ht0Map, hL.regular6 k adjField F Q t0 ht0Ne]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : Place5 k adjField, P0.OrderAtLeast3 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨hP0Spec, hP0Sign⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (regular_and_val_aeval hL P0 hP0Spec ((polyInVar varIdx2 g).coeff i)).2
      rw [hP0Sign] at h1
      rw [hHDef, hPolyDef, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [hPolyDef, hHDef, hMonic75.natDegree_map, hMonic75.natDegree_map]
    omega
  have hTailImp : ∀ Q : Place5 k F, Q.OrderAtLeast3 1 (v lt - algebraMap k F (p lt)) →
      Q.OrderAtLeast3 1 (v varIdx2 - algebraMap k F (p varIdx2)) → ∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = varIdx2
    · subst hi
      exact h2
    · rw [fin_two_eq_of_ne_of_ne hNonzero hi]
      exact h1
  have hExtendPlaces : ∀ P0 : Place5 k adjField, P0.OrderAtLeast3 1 u0 → ∃ S : Finset (Place5 k F),
      (∀ Q, Q.le_ack_five_factorial_add adjField = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v varIdx2))) ^ Q.ramificationIndex adjField := by
    intro P0 hP
    obtain ⟨S, hS, -, hProdEq35⟩ := hL.regularCover k adjField F P0 (v varIdx2)
      (fun Q hQ => hTailZero Q (by rw [hQ]; exact hP))
    rw [hCharpolyEq, hLHS P0 hP] at hProdEq35
    exact ⟨S, hS, hProdEq35⟩
  refine ⟨?_, ?_⟩
  ·
    have hExistsTail : ∃ Q : Place5 k F, Q.OrderAtLeast3 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : Place5 k F, Q.order3 (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [Place5.OrderAtLeast3, not_or, not_le] at h
        omega
      have hExistsNegVal : ∃ Q : Place5 k F, Q.order3 (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.liftBound2 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨topIndex, hTopSpec⟩ := hExistsNegVal
      have hDegreeAux := hL.gluingBound k F _ hu
      simp only [Divisor2.indexWeight, Finsupp.sum] at hDegreeAux
      have hmem : topIndex ∈ (principalDivisor k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, principal_divisor_apply2 hL.finiteSupport2 hu topIndex]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, principal_divisor_apply2 hL.finiteSupport2 hu topIndex] at hDegreeAux
      have hErasedSum : ∑ x ∈ (principalDivisor k (v lt - algebraMap k F (p lt))).support.erase topIndex,
          (principalDivisor k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [principal_divisor_apply2 hL.finiteSupport2 hu Q]; exact hle Q
      omega
    obtain ⟨lowerPlace, hQLower⟩ := hExistsTail
    have hP := hTailTransfer lowerPlace hQLower
    obtain ⟨S, hS, hProdEq35⟩ := hExtendPlaces _ hP
    have h := congrArg (Polynomial.eval (p varIdx2)) hProdEq35
    rw [hEvalRoot2, Polynomial.eval_prod] at h
    obtain ⟨Q, hQMem25, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.ramificationIndex adjField ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have hWitness : Q.val (v varIdx2) = p varIdx2 := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.le_ack_five_factorial_add adjField).OrderAtLeast3 1 u0 := by rw [(hS Q).mpr hQMem25]; exact hP
    refine ⟨Q, hTailImp Q (hTailNonzero Q hPQ hr) ?_⟩
    have h2 := Q.sub_val_upperTail hL.valMul (hTailZero Q hPQ)
    rwa [hWitness] at h2
  ·
    intro Q hQ huniq hQExtra
    have hP := hTailTransfer Q (hQ lt)
    obtain ⟨S, hS, hProdEq35⟩ := hExtendPlaces _ hP
    have hQMem25 : Q ∈ S := (hS Q).mp rfl
    have hValEq : Q.val (v varIdx2) = p varIdx2 :=
      Q.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul (hQ varIdx2)
    rw [← Finset.mul_prod_erase S _ hQMem25, hValEq] at hProdEq35
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v varIdx2))) ^ Q'.ramificationIndex adjField).eval (p varIdx2) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.ramificationIndex adjField = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro hWitness
      have hv' : Q'.val (v varIdx2) = p varIdx2 := (sub_eq_zero.mp hWitness).symm
      obtain ⟨hne', hQS⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.le_ack_five_factorial_add adjField).OrderAtLeast3 1 u0 := by rw [(hS Q').mpr hQS]; exact hP
      have h2 := Q'.sub_val_upperTail hL.valMul (hTailZero Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (hTailImp Q' (hTailNonzero Q' hPQ hr) h2))
    have hTwoLe : 2 ≤ Q.ramificationIndex adjField := by
      by_contra hlt
      have hZeroOrOne : Q.ramificationIndex adjField = 0 ∨ Q.ramificationIndex adjField = 1 := by omega
      rcases hZeroOrOne with h | h
      · rw [h, pow_zero, one_mul] at hProdEq35
        rw [hProdEq35] at hEvalRoot2
        exact hR hEvalRoot2
      · have hd := hPderivZeroImp hQExtra
        rw [hProdEq35, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← hMapU, hL.regular6 k adjField F Q u0 hu0]
    have h1 := ((Q.le_ack_five_factorial_add adjField).upperTail_iff_of_ne_zero hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.ramificationIndex adjField := by exact_mod_cast hTwoLe
    nlinarith

end ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus
