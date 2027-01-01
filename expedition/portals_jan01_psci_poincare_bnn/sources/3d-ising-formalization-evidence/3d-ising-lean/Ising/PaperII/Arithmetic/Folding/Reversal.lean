import Ising.PaperII.MagneticField.Response.Response

/-!
# Stage P2S, part 2: spin reversal in the vertex fugacities and the Schur-Hadamard product

Paper II, `sections/07-yang-lee.tex`, lines 43-53, and `sections/05-zero-field.tex`, lines 49-58;
problems 2 and 4 of the audit of the main text.

* `p2S_reversal`: `Q_V(𝐭, y) = (∏_i t_i) Q_V(𝐭⁻¹, y)` for independent nonzero vertex fugacities,
  over every field and for every `y` in it.
* `p2S_polydisk_exterior`: `Q_V(𝐭, y) ≠ 0` when all `|t_i| > 1`, `0 < y ≤ 1`.
* `p2S_lee_yang_conditions`: the two nonvanishing conditions of a Lee-Yang polynomial together with
  the conclusion drawn from them, `|r_j| = 1` for every zero of `Q_V(t, y)`.
* `p2S_hadamard P Q`: the Schur-Hadamard (coefficientwise) product of two polynomials in finitely
  many variables (`p2S_coeff_hadamard`); `p2S_edgePoly v i j`: the polynomial
  `(1 + v t_i + v t_j + t_i t_j) ∏_{k ≠ i, j} (1 + t_k)`.
* `p2S_edge_hadamard`: on multiaffine polynomials the edge operator `v^{(θ_i - θ_j)²}` (stage H's
  `p2H_edgeOp v i j`) is the Schur-Hadamard product with `p2S_edgePoly v i j`;
  `p2S_hadamard_ne_zero`: this product preserves nonvanishing in the open unit polydisk.

`Q_V(𝐭, y)` is stage H's `p2H_Qy L y`, a polynomial in the fugacities `t_i`, `i ∈ InfraSite L`,
with the value `y` substituted.
-/

open MvPolynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Spin reversal -/

/-- **`07`, lines 45-48, spin reversal in the vertex fugacities.** For nonzero `t_i`,
`Q_V(𝐭, y) = (∏_i t_i) Q_V(𝐭⁻¹, y)`, `(𝐭⁻¹)_i = t_i⁻¹`. The identity holds in every field and for
every value of `y`; the paper has `t_i ∈ ℂ` and `0 < y ≤ 1`. -/
theorem p2S_reversal {F : Type*} [Field F] (L : ℕ) [NeZero L] (y : F) (z : InfraSite L → F)
    (hz : ∀ i, z i ≠ 0) :
    eval z (p2H_Qy L y) = (∏ i, z i) * eval (fun i ↦ (z i)⁻¹) (p2H_Qy L y) := by
  have hprod : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hz i
  rw [p2H_Qy_eq, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_bij' (fun S _ ↦ Finset.univ \ S) (fun S _ ↦ Finset.univ \ S)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun S _ ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ S))
    (fun S _ ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)) fun S _ ↦ ?_
  rw [map_mul, map_mul, eval_C, eval_C, exAH_pt_exponent_compl, map_prod, map_prod]
  simp only [eval_X]
  have h1 : (∏ i ∈ Finset.univ \ S, z i) * ∏ i ∈ S, z i = ∏ i, z i :=
    Finset.prod_sdiff (Finset.subset_univ S)
  have h2 : (∏ i ∈ Finset.univ \ S, z i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hz i
  rw [Finset.prod_inv_distrib, ← h1]
  field_simp

/-- **`07`, line 50.** For `0 < y ≤ 1` the polynomial `Q_V(𝐭, y)` is nonzero when all `|t_i| > 1`:
by spin reversal, from the nonvanishing in the open unit polydisk (`p2H_polydisk`). -/
theorem p2S_polydisk_exterior (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (z : InfraSite L → ℂ) (hz : ∀ i, 1 < ‖z i‖) : eval z (p2H_Qy L (y : ℂ)) ≠ 0 := by
  have hz0 : ∀ i, z i ≠ 0 := fun i h ↦ by
    have := hz i
    rw [h, norm_zero] at this
    linarith
  rw [p2S_reversal L (y : ℂ) z hz0]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ hz0 i)
    (p2H_polydisk L y hy0 hy1 _ fun i ↦ ?_)
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (hz i)

/-- **`07`, lines 43-53, assembled.** For `0 < y ≤ 1`: `Q_V(𝐭, y) ≠ 0` when all `|t_i| < 1`;
spin reversal at nonzero `t_i`; `Q_V(𝐭, y) ≠ 0` when all `|t_i| > 1`; and, setting every
`t_i = t`, every zero `r_j` of `Q_V(t, y)` has `|r_j| = 1`. -/
theorem p2S_lee_yang_conditions (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ z : InfraSite L → ℂ, (∀ i, ‖z i‖ < 1) → eval z (p2H_Qy L (y : ℂ)) ≠ 0) ∧
      (∀ z : InfraSite L → ℂ, (∀ i, z i ≠ 0) →
        eval z (p2H_Qy L (y : ℂ)) =
          (∏ i, z i) * eval (fun i ↦ (z i)⁻¹) (p2H_Qy L (y : ℂ))) ∧
      (∀ z : InfraSite L → ℂ, (∀ i, 1 < ‖z i‖) → eval z (p2H_Qy L (y : ℂ)) ≠ 0) ∧
      ∀ r : ℂ, (p2E_QF L (y : ℂ)).eval r = 0 → ‖r‖ = 1 := by
  refine ⟨p2H_polydisk L y hy0 hy1, p2S_reversal L (y : ℂ), p2S_polydisk_exterior L y hy0 hy1,
    fun r hr ↦ ?_⟩
  have hdiag : eval (fun _ : InfraSite L ↦ r) (p2H_Qy L (y : ℂ)) = 0 := by
    rw [← hr, p2H_Qy_eq, map_sum, p2E_QF, exAH_Q, Polynomial.map_sum,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, eval_C, map_prod, Polynomial.map_monomial, Polynomial.eval_monomial]
    simp
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · exact absurd hdiag (p2H_polydisk L y hy0 hy1 _ fun _ ↦ h)
  · exact h
  · exact absurd hdiag (p2S_polydisk_exterior L y hy0 hy1 _ fun _ ↦ h)

/-! ### The Schur-Hadamard product -/

/-- The Schur-Hadamard product of two polynomials: the coefficientwise product (`05`, lines
50-51). -/
def p2S_hadamard {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Q.coeff m)

/-- The coefficients of the Schur-Hadamard product are the products of the coefficients. -/
theorem p2S_coeff_hadamard {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p2S_hadamard P Q).coeff m = P.coeff m * Q.coeff m := by
  classical
  rw [p2S_hadamard, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_mul]

/-- The polynomial `(1 + v t_i + v t_j + t_i t_j) ∏_{k ∉ {i, j}} (1 + t_k)` of `05`, line 53. -/
def p2S_edgePoly {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (v : R) (i j : σ) :
    MvPolynomial σ R :=
  (1 + C v * X i + C v * X j + X i * X j) *
    ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (1 + X k)

/-- The coefficients of `(1 + v t_i + v t_j + t_i t_j) ∏_{k ∉ {i, j}} (1 + t_k)`: the polynomial
is the sum over the sets `S` of sites of `∏_{k ∈ S} t_k` with the weight `v` if exactly one of
`i`, `j` is in `S` and `1` otherwise. -/
theorem p2S_edgePoly_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (v : R) (i j : σ)
    (hij : i ≠ j) :
    p2S_edgePoly v i j =
      ∑ S : Finset σ, C (if i ∈ S ↔ j ∈ S then 1 else v) * ∏ k ∈ S, X k := by
  set T : Finset σ := Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j with hT
  have hjT : j ∉ T := by simp [hT]
  have hiT : i ∉ insert j T := by simp [hT, hij]
  have huniv : (Finset.univ : Finset σ) = insert i (insert j T) := by
    ext k
    simp only [hT, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  have hmem : ∀ S ∈ T.powerset, i ∉ S ∧ j ∉ S := fun S hS ↦
    ⟨fun h ↦ hiT (Finset.mem_insert_of_mem (Finset.mem_powerset.1 hS h)),
      fun h ↦ hjT (Finset.mem_powerset.1 hS h)⟩
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert hiT,
    Finset.sum_powerset_insert hjT, Finset.sum_powerset_insert hjT, p2S_edgePoly, ← hT,
    Finset.prod_one_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hi, hj⟩ := hmem S hS
  have hij' : i ∉ insert j S := by simp [hij, hi]
  have hji : j ≠ i := hij.symm
  rw [Finset.prod_insert hi, Finset.prod_insert hj, Finset.prod_insert hij',
    Finset.prod_insert hj]
  simp only [hi, hj, hij, hji, Finset.mem_insert, or_true, or_false, iff_true, iff_false,
    not_true_eq_false, ↓reduceIte, map_one]
  ring

/-- **The Schur-Hadamard sentence** (`05`, lines 49-54): on multiaffine polynomials the action of
a single edge, `v^{(θ_i - θ_j)²}`, amounts to taking the Schur-Hadamard product with
`(1 + v t_i + v t_j + t_i t_j) ∏_{k ∉ {i, j}} (1 + t_k)`. The sites are any finite type, the
coefficients any commutative ring, `i ≠ j`. -/
theorem p2S_edge_hadamard {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (v : R) (i j : σ)
    (hij : i ≠ j) (P : MvPolynomial σ R) (hP : p2H_Multiaffine P) :
    p2H_edgeOp v i j P = p2S_hadamard P (p2S_edgePoly v i j) := by
  ext m
  rw [p2S_coeff_hadamard, p2H_edgeOp, p2H_coeff_diag, mul_comm]
  by_cases hm : P.coeff m = 0
  · rw [hm, zero_mul, zero_mul]
  congr 1
  have hm1 : ∀ k, m k ≤ 1 := hP m (mem_support_iff.2 hm)
  have hind : m = ∑ k ∈ m.support, Finsupp.single k 1 := by
    ext k
    rw [p2H_ind_apply]
    split_ifs with h
    · have h0 := Finsupp.mem_support_iff.1 h
      have h1 := hm1 k
      omega
    · exact Finsupp.notMem_support_iff.1 h
  have hinj : ∀ S : Finset σ, (∑ k ∈ S, Finsupp.single k 1 : σ →₀ ℕ) = m → S = m.support := by
    intro S hS
    ext k
    rw [← hS, Finsupp.mem_support_iff, p2H_ind_apply]
    split_ifs with h <;> simp [h]
  rw [p2S_edgePoly_eq v i j hij, coeff_sum, Finset.sum_eq_single m.support]
  · rw [p2H_prod_X, ← hind, coeff_C_mul, coeff_monomial]
    have hi := hm1 i
    have hj := hm1 j
    simp only [↓reduceIte, mul_one, Finsupp.mem_support_iff]
    interval_cases m i <;> interval_cases m j <;> simp
  · intro S _ hS
    rw [p2H_prod_X, coeff_C_mul, coeff_monomial]
    have h : ¬(∑ k ∈ S, Finsupp.single k 1 : σ →₀ ℕ) = m := fun h ↦ hS (hinj S h)
    simp only [h, ↓reduceIte, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **`05`, lines 55-57**: for `0 < v ≤ 1` the Schur-Hadamard product with
`(1 + v t_i + v t_j + t_i t_j) ∏_{k ∉ {i, j}} (1 + t_k)` preserves the multiaffine polynomials
without zeros in the open unit polydisk. This is Lemma `lem:disk` in the language of the product. -/
theorem p2S_hadamard_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℂ)
    (hP : p2H_Multiaffine P) (hne : ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → eval z P ≠ 0) (i j : σ)
    (hij : i ≠ j) (v : ℝ) (hv0 : 0 < v) (hv1 : v ≤ 1) (z : σ → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    eval z (p2S_hadamard P (p2S_edgePoly (v : ℂ) i j)) ≠ 0 := by
  rw [← p2S_edge_hadamard (v : ℂ) i j hij P hP]
  exact ((p2H_lem_disk P hP hne i j hij).2 v hv0 hv1).2 z hz

end

end Ising3D
