/- Reading edition
Shows that positive order is preserved by powers and holds for scaled sections at branch
points, deducing that Taylor polynomials of scaled section powers vanish at every branch
point.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace taylor_vanishing_at_branch_holds

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem upper_tail_one_iff_mem_and_inv_not_mem (hM : OrderMul) (hR : memRingIffUpperTail) (Q : Place5 k K) {a : K} (ha : a ≠ 0) :
    Q.OrderAtLeast3 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.upperTail_iff_of_ne_zero ha, Q.upperTail_iff_of_ne_zero ha, Q.upperTail_iff_of_ne_zero (inv_ne_zero ha),
    Q.valuation_order_inv hM ha]
  omega

theorem upper_tail_zero_prod (hM : OrderMul) (Q : Place5 k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.OrderAtLeast3 0 (f i)) : Q.OrderAtLeast3 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.order_one13 hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.bounded_mul67 hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem upper_tail_pow (hM : OrderMul) (Q : Place5 k K) {n : ℤ} {a : K} (ha : Q.OrderAtLeast3 n a) (m : ℕ) :
    Q.OrderAtLeast3 (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.order_one13 hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.bounded_mul67 hM ih ha
    convert this using 1
    push_cast
    ring

theorem upperTail_one_pow (hM : OrderMul) (Q : Place5 k K) {a : K} (ha : Q.OrderAtLeast3 1 a) {m : ℕ} (hm : 0 < m) :
    Q.OrderAtLeast3 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.bounded_mono232 (by linarith) (upper_tail_pow hM Q ha m)

theorem exists_zero_of_nonconstant (hDataZ : orderFiniteSupport) (hD : principalDegreeZero) (hP : poleDegreeEqFinrank) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : Place5 k K, Q.OrderAtLeast3 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : Place5 k K, Q.order3 a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.upperTail_iff_of_ne_zero ha0).2 (by omega)⟩
  obtain ⟨hfin, hPSpec⟩ := hP k K a ha
  have hDSpec := hD k K a ha0
  have h1 : (ValuedFunctionFields.principalDivisor k a).poleDegree = -(ValuedFunctionFields.principalDivisor k a).indexWeight := by
    unfold ValuedFunctionFields.Divisor2.poleDegree ValuedFunctionFields.Divisor2.indexWeight
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [principal_divisor_apply2 hDataZ ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem upperTail_one_at_branch (hC : FunctionFieldInputs) (hV : Val.BoxEstimates) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : GoodReductionData X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : Place5 k K) (hy : y.OrderAtLeast3 1 (X.x - algebraMap k K (b l))) : y.OrderAtLeast3 1 (φ * exists_conjugating X b ^ w) := by
  obtain ⟨hDecodeBase, -, -, -, hO⟩ := hV.exists_order_set_card_eq_finrank k K X s b hB
  obtain ⟨-, -, hK, -, hOSpec⟩ := (hO y).2 (b l) hy
  have hSpaceMono := (hC.spaceMono k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at hSpaceMono
  rw [hK] at hSpaceMono
  have hNonzero : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply hDecodeBase
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.order3 (X.x - algebraMap k K (b l)) := (y.upperTail_iff_of_ne_zero hNonzero).1 hy
  have hFactor : exists_conjugating X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.OrderAtLeast3 (y.order3 (X.x - algebraMap k K (b l))) (exists_conjugating X b) := by
    rw [hFactor]
    have := y.bounded_mul67 hC.existence3 (Or.inr le_rfl : y.OrderAtLeast3 (y.order3 (X.x - algebraMap k K (b l))) _)
      (upper_tail_zero_prod hC.existence3 y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (hOSpec (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.bounded_mul67 hC.existence3 hSpaceMono (upper_tail_pow hC.existence3 y hd w)
  refine y.bounded_mono232 ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have hOrdEq : -((w : ℤ) * (y.order3 (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.order3 (X.x - algebraMap k K (b l)) = w := by ring
  omega

end taylor_vanishing_at_branch_holds

theorem taylor_vanishing_at_branch_holds : ResidueDegreesOfPrerequisites := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨hDecodeBase, hfd, -, -, -⟩ := hV.exists_order_set_card_eq_finrank Qbar K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin Qbar {X.x}) K := hfd
  have hAdjoinNeBot : IntermediateField.adjoin Qbar {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin Qbar {X.x} :=
      IntermediateField.mem_adjoin_simple_self Qbar X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact hDecodeBase (hc ▸ isAlgebraic_algebraMap c)
  have : IsCurveFunctionField Qbar (IntermediateField.adjoin Qbar {X.x}) :=
    (hC.auxB2 Qbar K _ hAdjoinNeBot).1
  have ha0 : ∀ c : Qbar, X.x - algebraMap Qbar K (b l) ≠ algebraMap Qbar K c := by
    intro c hc
    apply hDecodeBase
    have : X.x = algebraMap Qbar K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap Qbar K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := taylor_vanishing_at_branch_holds.exists_zero_of_nonconstant hC.finiteSupport2 hC.gluingBound hC.poleDegree ha0
  let g := IntermediateField.AdjoinSimple.gen Qbar X.x
  let u : IntermediateField.adjoin Qbar {X.x} := g - algebraMap Qbar _ (b l)
  have hu : algebraMap (IntermediateField.adjoin Qbar {X.x}) K u =
      X.x - algebraMap Qbar K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.le_ack_five_factorial_add (IntermediateField.adjoin Qbar {X.x})
  have hOrdGe := (taylor_vanishing_at_branch_holds.upper_tail_one_iff_mem_and_inv_not_mem hC.existence3 hC.hMemIff Q hane).1 hQ
  have hOverP2 : ∀ Q' : Place5 Qbar K, Q'.le_ack_five_factorial_add (IntermediateField.adjoin Qbar {X.x}) = P →
      Q'.OrderAtLeast3 1 (X.x - algebraMap Qbar K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin Qbar {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.le_ack_five_factorial_add (IntermediateField.adjoin Qbar {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, Place5.le_ack_five_factorial_add, ValuationSubring.mem_comap] using this
    rw [taylor_vanishing_at_branch_holds.upper_tail_one_iff_mem_and_inv_not_mem hC.existence3 hC.hMemIff Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact hOrdGe
  have hUpperTailOne : P.OrderAtLeast3 1 u := by
    rw [taylor_vanishing_at_branch_holds.upper_tail_one_iff_mem_and_inv_not_mem hC.existence3 hC.hMemIff P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, Place5.le_ack_five_factorial_add, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, Place5.le_ack_five_factorial_add, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact hOrdGe
  have hψ : ∀ Q' : Place5 Qbar K, Q'.le_ack_five_factorial_add (IntermediateField.adjoin Qbar {X.x}) = P →
      Q'.OrderAtLeast3 1 ((φ * exists_conjugating X b ^ w) ^ i) := fun Q' h =>
    taylor_vanishing_at_branch_holds.upperTail_one_pow hC.existence3 Q'
      (taylor_vanishing_at_branch_holds.upperTail_one_at_branch hC hV X b hB hw hφ l Q' (hOverP2 Q' h)) hi
  have hOverP : ∀ Q' : Place5 Qbar K, Q'.le_ack_five_factorial_add (IntermediateField.adjoin Qbar {X.x}) = P →
      Q'.val ((φ * exists_conjugating X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, hCoverSpec, hCoverMem⟩ := hC.regularCover Qbar (IntermediateField.adjoin Qbar {X.x}) K P
    ((φ * exists_conjugating X b ^ w) ^ i) (fun Q' h => Q'.bounded_mono232 (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin Qbar {X.x}) K := Module.finrank_pos
  have hMulLeftEq : (LinearMap.mulLeft (IntermediateField.adjoin Qbar {X.x})
      ((φ * exists_conjugating X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin Qbar {X.x}) K := LinearMap.charpoly_natDegree _
  have hCharpolyMonic := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin Qbar {X.x})
      ((φ * exists_conjugating X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * exists_conjugating X b ^ w) ^ i))) ^
      Q'.ramificationIndex (IntermediateField.adjoin Qbar {X.x}) =
      (Polynomial.X : Qbar[X]) ^ ∑ Q' ∈ S, Q'.ramificationIndex (IntermediateField.adjoin Qbar {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [hOverP Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at hCoverMem
  have hCoeffBound2 : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin Qbar {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin Qbar {X.x})
        ((φ * exists_conjugating X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : Qbar[X]) ^
        ∑ Q' ∈ S, Q'.ramificationIndex (IntermediateField.adjoin Qbar {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : Qbar[X] => p.coeff j) hCoverMem
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, hMulLeftEq] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := hCoeffBound2 _ le_rfl
  rw [← hMulLeftEq, hCharpolyMonic.coeff_natDegree, hMulLeftEq, Polynomial.coeff_X_pow] at htop
  have hValOne : P.val (1 : IntermediateField.adjoin Qbar {X.x}) = 1 := by
    have := P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul (1 : Qbar)
    rwa [map_one] at this
  rw [hValOne] at htop
  have hm : Module.finrank (IntermediateField.adjoin Qbar {X.x}) K =
      ∑ Q' ∈ S, Q'.ramificationIndex (IntermediateField.adjoin Qbar {X.x}) := by
    by_contra hNonzero
    rw [ite_eq_right hNonzero] at htop
    exact one_ne_zero htop
  have hsub := hCoeffBound2 (Module.finrank (IntermediateField.adjoin Qbar {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin Qbar {X.x}) K ((φ * exists_conjugating X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin Qbar {X.x})
        ((φ * exists_conjugating X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin Qbar {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin Qbar {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.sub_val_upperTail hC.valMul
    (hCoverSpec (Module.finrank (IntermediateField.adjoin Qbar {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have hTraceBound : P.OrderAtLeast3 1 (Algebra.trace (IntermediateField.adjoin Qbar {X.x}) K
      ((φ * exists_conjugating X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.bounded_neg7 hC.existence3 hc1
  have hReduce := (hV.isolation Qbar K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := translateWitt X ((φ * exists_conjugating X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) -
      algebraMap Qbar _ ((translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have hgMem : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.hMemIff Qbar _ P u).2 (P.bounded_mono232 (by norm_num) hUpperTailOne)
    have : g = u + algebraMap Qbar _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.algebraMapMem (b l))
  have hAevalMem : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.algebraMapMem _) (pow_mem hgMem _)
  have hUpperTailProd : P.OrderAtLeast3 1 (u * Polynomial.aeval g q) := by
    have := P.bounded_mul67 hC.existence3 hUpperTailOne ((hC.hMemIff Qbar _ P _).1 hAevalMem)
    rwa [add_zero] at this
  rw [← hrel] at hUpperTailProd
  have hAevalEq7 : Polynomial.aeval g (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin Qbar {X.x}) K ((φ * exists_conjugating X b ^ w) ^ i) := hReduce
  rw [hAevalEq7] at hUpperTailProd
  have hfin := P.bounded_sub8 hC.existence3 hC.dualSpan hTraceBound hUpperTailProd
  rw [sub_sub_cancel] at hfin
  exact P.eq_zero_of_const_upperTail_one hC.valZero hfin

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
