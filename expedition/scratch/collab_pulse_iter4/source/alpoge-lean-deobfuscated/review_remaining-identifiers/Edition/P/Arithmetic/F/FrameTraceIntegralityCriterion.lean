/- Reading edition
Uses valuation bounds on coefficients of traces of u times powers of a plane generator to
establish a local membership criterion for integral u.
-/

module
public import P.Arithmetic.L.LocalParameterClosureViaGaussNorms
import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem IntegralPlaneModel.aeval_mem_of_degree_bound (h : η.IntegralPlaneModel l W y G) {Q : F[X]} (hQ : HasIntegralCoeffs l Q) :
    aeval η.T Q ∈ W :=
  h.mem_of_mem_local_integral_closure (aeval_mem_order_ring hQ)

private theorem IntegralPlaneModel.plane_coeffs_valuation_le_one (h : η.IntegralPlaneModel l W y G) (j : ℕ) : HasIntegralCoeffs l (G.coeff j) := by
  have hP := h.isPlaneModel
  have hlt : (G - X ^ G.natDegree).natDegree < η.degree3 := by
    rw [Frame.degree3, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.nat_degree_pos
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.yMem _)
  have hc := h.hCoeffsMem4 _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem IntegralPlaneModel.mem_of_trace_coeffs_integral (h : η.IntegralPlaneModel l W y G) {u : K} (hu : η.IsIntegralOverParameter u)
    (ht : ∀ j, j < η.degree3 → HasIntegralCoeffs l (η.tracePoly (u * y ^ j))) : u ∈ η.localIntegralClosure l := by
  have hP := h.isPlaneModel
  have hy : η.IsIntegralOverParameter y := integral_of_mem_order_ring h.y_mem_parameterClosure
  refine h.mem_local_integral_closure hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.exists_power_basis
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hCoeffMem : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.minpoly_eq_map_aeval, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.yMem)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.aeval_mem_of_degree_bound (h.plane_coeffs_valuation_le_one _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.minpoly_eq_map_aeval, derivative_map, aeval_map_adjoin_gen_eq_aevalAeval,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (hCoeffMem _) h.hInvDerivativeMem)
  have hi : (i : ℕ) < η.degree3 := by
    have h2 := i.2
    rw [Frame.degree3, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [IsIntegralOverParameter.trace_eq_aeval_trace_poly (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.aeval_mem_of_degree_bound (ht _ hi)

omit [NumberField F] in
theorem plane_generator_bounded_one (h : IsPlaneModel η.T y G) (hG : TotalDegreeLE G.natDegree G) : η.HasPoleBound2 1 y := by
  refine degree_bound_of_monic_equation h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
