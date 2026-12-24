/- Reading edition
Proves linear independence of residue indicators over the parameter field by repeated
polynomial divisibility and uses finite dimension to bound valuation fibers.
-/

module
public import P.Arithmetic.N.NearPlaceCountViaApproximation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section

open Module Polynomial

namespace ArithmeticCore.HankelDeterminantsAndCurves.ValuationFiberBoundReduction

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem finite_dimensional_over_parameter3 (h : IsOneVarFunctionField F K) (t : K)
    (ht : Transcendental F t) : FiniteDimensional (IntermediateField.adjoin F {t}) K := by
  have hi : AlgebraicIndependent F (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff).2 ht
  have hb : IsTranscendenceBasis F (fun _ : Unit => t) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite hi (by rw [h.trdeg]; simp)
  have halg := IsTranscendenceBasis.isAlgebraic_field hb
  rw [Set.range_const] at halg
  obtain ⟨S, hS⟩ := h.fg
  set L := IntermediateField.adjoin F {t}
  have htop : IntermediateField.adjoin L (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin F (S : Set K) := by rw [hS]; trivial
    have : x ∈ IntermediateField.restrictScalars F (IntermediateField.adjoin L (S : Set K)) := by
      rw [IntermediateField.adjoin_adjoin_left]
      exact IntermediateField.adjoin.mono F _ _ Set.subset_union_right hx
    exact this
  have hfin : FiniteDimensional L (IntermediateField.adjoin L (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg.isAlgebraic x).isIntegral)
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := L) (E := K)).toLinearEquiv.finiteDimensional

theorem aeval_mem_valuation_subring23 {O : ValuationSubring K} (hO : ContainsConstants F K O) {t : K} (ht : t ∈ O)
    (Q : F[X]) : aeval t Q ∈ O := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using hO c
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | monomial n c _ => simpa using O.mul_mem _ _ (hO c) (O.pow_mem ht (n + 1))

theorem valuation_aeval_sub_eval_lt_one {O : ValuationSubring K} (hO : ContainsConstants F K O) {t : K}
    (ht : t ∈ O) {a : F} (hPowAux4 : O.valuation (t - algebraMap F K a) < 1) (Q : F[X]) :
    O.valuation (aeval t Q - algebraMap F K (Q.eval a)) < 1 := by
  obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := Q)
  have h := congrArg (aeval t) hR
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h, map_mul]
  exact mul_lt_one_of_lt_of_le hPowAux4 (O.valuation_le_one ⟨_, aeval_mem_valuation_subring23 hO ht R⟩)

theorem valuation_algebra_map_eq_one14 {O : ValuationSubring K} (hO : ContainsConstants F K O) {c : F}
    (hc : c ≠ 0) : O.valuation (algebraMap F K c) = 1 := by
  refine le_antisymm (O.valuation_le_one ⟨_, hO c⟩) ?_
  calc (1 : _) = O.valuation (algebraMap F K c * algebraMap F K c⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    _ ≤ O.valuation (algebraMap F K c) * 1 := by
        rw [map_mul]; exact mul_le_mul_right (O.valuation_le_one ⟨_, hO c⁻¹⟩) _
    _ = _ := mul_one _

section Family
variable {r : ℕ} {O : Fin r → ValuationSubring K} {t : K} {a : F} {x : Fin r → K}

theorem eval_eq_zero_of_sum_aeval_mul_eq_zero (hO : ∀ i, ContainsConstants F K (O i)) (ht : ∀ i, t ∈ O i)
    (hPowAux4 : ∀ i, (O i).valuation (t - algebraMap F K a) < 1) (hx1 : ∀ i, (O i).valuation (x i - 1) < 1)
    (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1) {Q : Fin r → F[X]}
    (hQ : ∑ i, aeval t (Q i) * x i = 0) (i : Fin r) : (Q i).eval a = 0 := by
  by_contra hNonzero
  set c := algebraMap F K ((Q i).eval a)
  have hc : (O i).valuation c ≤ 1 := (O i).valuation_le_one ⟨_, hO i _⟩
  have hValLtOne : ∀ j, (O i).valuation (aeval t (Q j) * x j - if j = i then c else 0) < 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      have hValXLe : (O j).valuation (x j) ≤ 1 := by
        have := Valuation.map_add ((O j).valuation) (x j - 1) 1
        rw [sub_add_cancel, map_one] at this
        exact this.trans (max_le (hx1 j).le le_rfl)
      simp only [↓reduceIte]
      rw [show aeval t (Q j) * x j - c = (aeval t (Q j) - c) * x j + c * (x j - 1) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact mul_lt_one_of_lt_of_le (valuation_aeval_sub_eval_lt_one (hO j) (ht j) (hPowAux4 j) _) hValXLe
      · rw [map_mul, mul_comm]
        exact mul_lt_one_of_lt_of_le (hx1 j) hc
    · simp only [hj, ↓reduceIte, sub_zero]
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (hx0 j i (Ne.symm hj))
        ((O i).valuation_le_one ⟨_, aeval_mem_valuation_subring23 (hO i) (ht i) _⟩)
  have hsum : ∑ j, (aeval t (Q j) * x j - if j = i then c else 0) = -c := by
    rw [Finset.sum_sub_distrib, hQ, Finset.sum_ite_eq']
    simp
  have := Valuation.map_sum_lt (O i).valuation one_ne_zero (fun j (_ : j ∈ Finset.univ) => hValLtOne j)
  rw [hsum, Valuation.map_neg, valuation_algebra_map_eq_one14 (hO i) hNonzero] at this
  exact lt_irrefl _ this

theorem pow_sub_dvd_of_sum_aeval_mul_eq_zero (hTransc12 : Transcendental F t) (hO : ∀ i, ContainsConstants F K (O i)) (ht : ∀ i, t ∈ O i)
    (hPowAux4 : ∀ i, (O i).valuation (t - algebraMap F K a) < 1) (hx1 : ∀ i, (O i).valuation (x i - 1) < 1)
    (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1) {P : Fin r → F[X]}
    (hP : ∑ i, aeval t (P i) * x i = 0) (k : ℕ) (i : Fin r) : (X - C a) ^ k ∣ P i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    choose Q hQ using ih
    have hNonzero : t - algebraMap F K a ≠ 0 :=
      sub_ne_zero.2 (fun h => hTransc12 (h ▸ isAlgebraic_algebraMap a))
    have hsum : ∑ i, aeval t (Q i) * x i = 0 := by
      have : ∑ i, aeval t (P i) * x i = (t - algebraMap F K a) ^ k * ∑ i, aeval t (Q i) * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQ i, map_mul, map_pow]
        simp [mul_assoc]
      rw [this] at hP
      exact (mul_eq_zero.1 hP).resolve_left (pow_ne_zero _ hNonzero)
    rw [hQ i, pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 (eval_eq_zero_of_sum_aeval_mul_eq_zero hO ht hPowAux4 hx1 hx0 hsum i))

theorem polynomial_eq_zero_of_sum_aeval_mul_eq_zero (hTransc12 : Transcendental F t) (hO : ∀ i, ContainsConstants F K (O i)) (ht : ∀ i, t ∈ O i)
    (hPowAux4 : ∀ i, (O i).valuation (t - algebraMap F K a) < 1) (hx1 : ∀ i, (O i).valuation (x i - 1) < 1)
    (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1) {P : Fin r → F[X]}
    (hP : ∑ i, aeval t (P i) * x i = 0) (i : Fin r) : P i = 0 :=
  eq_zero_of_dvd_of_natDegree_lt (pow_sub_dvd_of_sum_aeval_mul_eq_zero hTransc12 hO ht hPowAux4 hx1 hx0 hP ((P i).natDegree + 1) i)
    (by simp)


theorem exists_aeval_div_of_mem_adjoin {t : K} {y : K} (hy : y ∈ IntermediateField.adjoin F {t}) :
    ∃ p q : F[X], aeval t q ≠ 0 ∧ y = aeval t p / aeval t q := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem linear_independent_of_residue_conditions (hTransc12 : Transcendental F t) (hO : ∀ i, ContainsConstants F K (O i))
    (ht : ∀ i, t ∈ O i) (hPowAux4 : ∀ i, (O i).valuation (t - algebraMap F K a) < 1)
    (hx1 : ∀ i, (O i).valuation (x i - 1) < 1) (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1) :
    LinearIndependent (IntermediateField.adjoin F {t}) x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose p q hq hpq using fun i => exists_aeval_div_of_mem_adjoin (g i).2
  set D := ∏ j, aeval t (q j)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hq j
  have hAevalProd : ∀ i, aeval t (p i * ∏ j ∈ Finset.univ.erase i, q j) = (g i : K) * D := by
    intro i
    rw [map_mul, map_prod, hpq i, show D = aeval t (q i) * ∏ j ∈ Finset.univ.erase i, aeval t (q j) from
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm, ← mul_assoc, div_mul_cancel₀ _ (hq i)]
  have hP : ∑ i, aeval t (p i * ∏ j ∈ Finset.univ.erase i, q j) * x i = 0 := by
    have : ∑ i, (g i : K) * x i = 0 := by
      simpa [Algebra.smul_def] using congrArg (fun z : K => z) hg
    simp_rw [hAevalProd, mul_right_comm _ D, ← Finset.sum_mul]
    rw [this, zero_mul]
  intro i
  have h0 := congrArg (aeval t) (polynomial_eq_zero_of_sum_aeval_mul_eq_zero hTransc12 hO ht hPowAux4 hx1 hx0 hP i)
  rw [hAevalProd, map_zero] at h0
  exact Subtype.ext ((mul_eq_zero.1 h0).resolve_right hD)

end Family
end ArithmeticCore.HankelDeterminantsAndCurves.ValuationFiberBoundReduction

namespace ArithmeticCore.HankelDeterminantsAndCurves

theorem valuation_fiber_bound_reduction : ValuationFiberBoundReduction := by
  intro hsep hTraceBound F K _ _ _ hC t hTransc12 a
  have := ValuationFiberBoundReduction.finite_dimensional_over_parameter3 hC t hTransc12
  set S := {O ∈ positive_genus_bound_after_three_jumps F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hTFinite : T.Finite := Set.finite_of_encard_eq_coe hT
  have := hTFinite.fintype
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hT
  set e := Fintype.equivFin T
  set O : Fin (Fintype.card T) → ValuationSubring K := fun i => (e.symm i).1
  have hmem : ∀ i, O i ∈ S := fun i => hTS (e.symm i).2
  have hIncomp : ∀ i j, i ≠ j → ¬ O i ≤ O j := fun i j hij hle =>
    hij (e.symm.injective (Subtype.ext (hTraceBound F K hC _ _ (hmem i).1 (hmem j).1 hle)))
  choose x hx1 hx0 using hsep K (Fintype.card T) O hIncomp
  have hli := ValuationFiberBoundReduction.linear_independent_of_residue_conditions hTransc12 (fun i => (hmem i).1.1) (fun i => (hmem i).2.1)
    (fun i => (hmem i).2.2) hx1 hx0
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  have hcard : Fintype.card T = finrank (IntermediateField.adjoin F {t}) K + 1 := by
    exact_mod_cast hT
  omega

end ArithmeticCore.HankelDeterminantsAndCurves

end
