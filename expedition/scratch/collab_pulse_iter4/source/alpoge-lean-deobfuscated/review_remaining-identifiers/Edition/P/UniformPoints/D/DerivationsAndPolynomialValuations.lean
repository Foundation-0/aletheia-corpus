/- Reading edition
Uses coordinate derivations to bound polynomial valuations from below by powers of a
uniformizer and characterizes a height conductor bound through a Jacobian valuation.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType

set_option autoImplicit false
namespace UniformPoints2.DifferentialValuationBounds
open MvPolynomial Set UniformBounds2
open BoundContext (Over)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [DecidableEq σ] {O : ValuationSubring K} {y : σ → K} {D : σ → Derivation k K K} {π : K}
theorem derivation_aeval_eq_aeval_pderiv (du : ∀ a b, D a (y b) = if a = b then 1 else 0) (a : σ) (p : MvPolynomial σ k) : D a (aeval y p) = aeval y (pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
  | add p q h h' => simp only [map_add, h, h']
  | mul_X p b h =>
    rw [map_mul, aeval_X, Derivation.leibniz, Derivation.leibniz, h, du, pderiv_X, Pi.single_apply]
    rcases eq_or_ne a b with rfl | n
    · simp
    · simp [n, n.symm]
theorem low {δ : Derivation k K K} (hCancels11 : PreservesValuationRingOn δ O univ) (un : IsValuationUniformizer O π) {n : ℕ} {f : K} (h : O.valuation π ^ n ≤ O.valuation (δ f)) : O.valuation π ^ (n + 1) ≤ O.valuation f := by
  obtain ⟨p0, p1, hLtOne⟩ := un
  have v0 : 0 < O.valuation π := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 p0)
  have hLeOne := (O.valuation_le_one_iff _).1 p1.le
  refine not_lt.1 fun c => ?_
  have m : f / π ^ (n + 1) / π ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, div_le_one₀ v0]
    exact hLtOne _ (by rwa [map_div₀, map_pow, div_lt_one₀ (pow_pos v0 _)]))
  generalize e : f / π ^ (n + 1) / π = g at m
  obtain rfl : f = π ^ (n + 2) * g := by rw [← e]; field_simp; ring
  have e' : δ (π ^ (n + 2) * g) = π ^ n * (π * (π * δ g + (n + 2 : ℕ) * δ π * g)) := by
    rw [δ.leibniz, δ.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one]
    ring
  rw [e', map_mul, map_mul, map_pow] at h
  exact h.not_gt (mul_lt_of_lt_one_right (pow_pos v0 _) ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
    (add_mem (mul_mem hLeOne (hCancels11 _ trivial m)) (mul_mem (mul_mem (natCast_mem O _) (hCancels11 _ trivial hLeOne)) m)))).trans_lt p1))
theorem ord2 [CharZero k] (hOver9 : Over k O) (du : ∀ a b, D a (y b) = if a = b then 1 else 0) (hCancels11 : ∀ a, PreservesValuationRingOn (D a) O univ) (un : IsValuationUniformizer O π) (n : ℕ) :
    ∀ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ n → O.valuation π ^ n ≤ O.valuation (aeval y p) := by
  have c0 : ∀ p ≠ (0 : MvPolynomial σ k), p.totalDegree = 0 → 1 ≤ O.valuation (aeval y p) := fun p p0 h => by
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have := (O.valuation_le_one_iff _).2 (hOver9 (p.coeff 0)⁻¹)
    rw [h, aeval_C]
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 ((map_ne_zero _).2 fun z => p0 (by rw [h, z, map_zero]))))] at this
  induction n with
  | zero => exact fun p p0 h => (pow_zero _).trans_le (c0 p p0 (Nat.le_zero.1 h))
  | succ n ih =>
    intro p p0 h
    by_cases z : p.totalDegree = 0
    · exact (pow_le_one' un.2.1.le _).trans (c0 p p0 z)
    obtain ⟨m, q, a, e⟩ : ∃ m ∈ p.support, ∃ a, m a ≠ 0 := by simpa only [totalDegree_eq_zero_iff, not_forall, exists_prop] using z
    refine low (hCancels11 a) un (derivation_aeval_eq_aeval_pderiv du a p ▸ ih _ (fun c => ?_) (Finset.sup_le fun s w => ?_))
    · have := coeff_pderiv (i := a) p (m - Finsupp.single a 1)
      rw [c, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero e))] at this
      exact mul_ne_zero (mem_support_iff.1 q) (Nat.cast_add_one_ne_zero _) this.symm
    · have := (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv (i := a) p s ▸ mem_support_iff.1 w)))).trans h
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
      exact Nat.le_of_succ_le_succ this
theorem height_conductor_bound_iff_valuation_le [Fintype σ] {D' : σ → Derivation k K K} (yo : ∀ i, y i ∈ O) (hCancels11 : ∀ a, PreservesValuationRingOn (D' a) O univ) (ch : ∀ u, map_log_jacobian_det D u = map_log_jacobian_det D y * map_log_jacobian_det D' u) (m : ℕ) (g : K) (γ : O.ValueGroup) :
    HasLogJacobianValuationBound D O m g γ ↔ O.valuation g ≤ γ * O.valuation (map_log_jacobian_det D y) ^ m := ⟨fun ⟨u, uo, h⟩ => h.trans (mul_le_mul_right (pow_le_pow_left' (by
  rw [ch u, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [map_log_jacobian_det, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => hCancels11 _ _ trivial (uo i))) m) γ), fun h => ⟨y, yo, h⟩⟩
end UniformPoints2.DifferentialValuationBounds
