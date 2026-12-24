/- Reading edition
Clears denominators in weighted kernel sums, characterizes regularity at infinity by
vanishing moments, and shows that an admissible polynomial correction must be constant.
-/

module

public import P.Consequences.W.WeightedNodalPolynomialMoments

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace KernelMomentCriterion

open Polynomial BasisCoordinateAlgebra IntegralBasisEvaluation CoordinateSubalgebraLocalRings AdmissibleCoordinateSubalgebra WeightedNodalPolynomials Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem basis_eval_sum {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    weightedGeneratorSum 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, weightedGeneratorSum 𝓑 Y.y (G p) := by
  simp only [weightedGeneratorSum, map_sum, sum_mul]
  exact sum_comm

theorem param_value_ne_zero (p : 𝓑.Index2 ⊕ ι) : Y.chartDisplacement p ≠ 0 := by
  rw [param_value_eq_aeval]; exact aeval_coord_ne_zero Y (X_sub_C_ne_zero _)

def parameterValue (p : 𝓑.Index2 ⊕ ι) : P.L := P.x p 𝓑.t

def lossWeight (r : 𝓑.Index2 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.Index2 ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem denominator_mul_kernel_sum (r : 𝓑.Index2 ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (nodalPoly r.support (parameterValue (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      weightedGeneratorSum 𝓑 Y.y (fun l => weightedNodalSum r.support (parameterValue (P := P)) (lossWeight r l)) := by
  simp only [weightedNodalSum, basis_eval_sum, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (lossWeight r l p) * deletedNodalPoly r.support (parameterValue (P := P)) p) =
      fun l => deletedNodalPoly r.support (parameterValue (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [lossWeight, map_mul]; ring
  rw [e1, eval_basis_poly_mul_left, weightedGeneratorSum_C_mul, ← X_sub_C_mul_deletedNodalPoly _ _ hp, map_mul, kernel_eq_local_unit_div_param_value, parameterValue, ← param_value_eq_aeval]
  change _ = _ * (_ * localUnitPolynomial Y p)
  rw [Algebra.smul_def]
  field_simp [param_value_ne_zero Y p]

theorem evaluation_sum_apply_eq_moment (r : 𝓑.Index2 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • coordinateValue P p) ⟨l, j⟩ = weightedPowerSum r.support (parameterValue (P := P)) (lossWeight r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weightedPowerSum, lossWeight, parameterValue, coordinateValue, IntegralBasisData.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem evaluation_sum_zero_iff_moments_zero (r : 𝓑.Index2 ⊕ ι →₀ P.L) : (r.sum fun p c => c • coordinateValue P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → weightedPowerSum r.support (parameterValue (P := P)) (lossWeight r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [evaluation_sum_apply_eq_moment] at this
  · intro h
    funext ⟨l, j⟩
    rw [evaluation_sum_apply_eq_moment]
    exact h l j (by have := j.2; omega)

theorem kernel_denominator_ne_zero (r : 𝓑.Index2 ⊕ ι →₀ P.L) : nodalPoly r.support (parameterValue (P := P)) ≠ 0 :=
  (nodalPoly_monic _ _).ne_zero

theorem kernel_sum_mem_iff_eval_sum_zero (r : 𝓑.Index2 ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ boundedDenominatorSubalgebra Y ↔ (r.sum fun p c => c • coordinateValue P p) = 0 := by
  rw [evaluation_sum_zero_iff_moments_zero]
  set nodal3 := nodalPoly r.support (parameterValue (P := P))
  have hIndexWeightEq : nodal3.natDegree = r.support.card := natDegree_nodalPoly _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, hQSpec42⟩ l j hj
    refine power_sum_eq_zero_of_degree_deficit _ _ _ _ ?_ j hj
    have e : weightedGeneratorSum 𝓑 Y.y (fun l => nodal3 * c l) =
        weightedGeneratorSum 𝓑 Y.y (fun l => Q * weightedNodalSum r.support (parameterValue (P := P)) (lossWeight r l)) := by
      rw [eval_basis_poly_mul_left, eval_basis_poly_mul_left, ← denominator_mul_kernel_sum, ← hQSpec42]; ring
    have hl := congrFun (weightedGeneratorSum_injective Y e) l
    have hf := (hc l).mul_left2 nodal3
    rw [hl] at hf
    exact AdmissibleScale.of_mul_left_cancel hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨nodal3, kernel_denominator_ne_zero r, _, fun l => ?_, denominator_mul_kernel_sum Y r⟩
    rw [hIndexWeightEq]
    exact degree_deficit_of_power_sums_zero _ _ _ _ (h l)

theorem polynomial_correction_is_constant (r : 𝓑.Index2 ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ coordinateSubalgebra Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ boundedDenominatorSubalgebra Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, hQSpec42⟩ := hinf
  set nodal3 := nodalPoly r.support (parameterValue (P := P))
  set F := fun l => weightedNodalSum r.support (parameterValue (P := P)) (lossWeight r l)
  have hIndexWeightEq : nodal3.natDegree = r.support.card := natDegree_nodalPoly _ _
  have e : weightedGeneratorSum 𝓑 Y.y (fun l => nodal3 * c l) = weightedGeneratorSum 𝓑 Y.y (fun l => Q * (F l + nodal3 * b l)) := by
    have e2 : (fun l => Q * (F l + nodal3 * b l)) = (fun l => Q * F l) + fun l => Q * (nodal3 * b l) := by
      funext l; simp [mul_add]
    rw [e2, weightedGeneratorSum_add, eval_basis_poly_mul_left, eval_basis_poly_mul_left, eval_basis_poly_mul_left, eval_basis_poly_mul_left, ← denominator_mul_kernel_sum,
      ← hQSpec42, show nodalPoly r.support (parameterValue (P := P)) = nodal3 from rfl]
    ring
  have hDegBound : ∀ l, AdmissibleScale (F l + nodal3 * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (weightedGeneratorSum_injective Y e) l
    have hf := (hc l).mul_left2 nodal3
    rw [hl] at hf
    exact AdmissibleScale.of_mul_left_cancel hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (nodal3 * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (kernel_denominator_ne_zero r) hbl, hIndexWeightEq]
    have hsum : (F l + nodal3 * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + nodal3 * b l ≠ 0 := by
      rcases degree_deficit_weightedNodalSum r.support (parameterValue (P := P)) (lossWeight r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (kernel_denominator_ne_zero r) hbl⟩
      · have hlt : (F l).natDegree < (nodal3 * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases hDegBound l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have hbZero : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (weightedGeneratorSum_const 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, hbZero l hl]

end KernelMomentCriterion
end ArithmeticResults.Curves2
