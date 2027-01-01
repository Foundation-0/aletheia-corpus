import Ising.PaperII.MagneticField.Response.Disk
import Ising.PaperII.Arithmetic.CyclotomicNorms.Log
import Ising.PaperII.Pressure.LeeYang.Zeros
import Ising.PaperII.Moments.Tori.FoldProduct

/-!
# Stage P2H, part 3: the magnetization at complex fugacity and the Poisson kernels of the zeros

Section 5.2 (`sections/05-zero-field.tex`, lines 124-197) and section 7.1
(`sections/07-yang-lee.tex`, lines 52-100) of Paper II; audit entries S5.10, S5.11, S5.13, S5.15,
S7.06, S7.07, S7.10.

Throughout `y = e^{-4K} = exAE_y K` and `0 < y ≤ 1` is `0 ≤ K`; `V = L³`; every side `L ≥ 1` is
allowed.

* `p2H_QC L K ∈ ℂ[t]`: the polynomial `Q_V(·, y)` with complex coefficients.
* `p2H_resp L K t = 1 - 2 t Q_V'(t, y)/(V Q_V(t, y))`, the magnetization per spin continued to
  complex fugacity (at `t = e^{-2h}` it is `∂_h ψ_V`, stage E's `p2E_hasDerivAt_psi_logDeriv`).
* `p2H_prho L K ρ θ = Re (p2H_resp L K (ρ e^{iθ}))`, the paper's density `p_ρ(θ)`;
  `p2H_rhoMeasure L K ρ` the measure `p_ρ(θ) dθ/(2π)` on `(0, 2π]`.
* `p2H_HR L K m = H_m[Q_V](y)`, the coefficient of `t^m` of `t Q_V'/Q_V` at `y = e^{-4K}`
  (`p2H_HR_eq`: the value at `y` of the polynomial `H_m[Q_V] ∈ ℤ[y]`, and `-V` times the library's
  `exAH_qL L m`).
* `p2H_poisson ρ φ θ = (1 - ρ²)/(1 - 2ρ cos(θ - φ) + ρ²)`, the Poisson kernel.
* The zeros `r_j(y)` are the multiset `exAH_zeros L K`, `r_j = e^{iθ_j}` with `θ_j = arg r_j`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Definitions -/

/-- The polynomial `Q_V(·, y) ∈ ℂ[t]` at `y = e^{-4K}`. -/
def p2H_QC (L : ℕ) [NeZero L] (K : ℝ) : ℂ[X] := (exAH_QR L K).map (algebraMap ℝ ℂ)

/-- The magnetization per spin at complex fugacity, `1 - 2 t Q_V'(t, y)/(V Q_V(t, y))`, the
expression in (eq:response-positive). -/
def p2H_resp (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) : ℂ :=
  1 - 2 * t * (derivative (p2H_QC L K)).eval t / ((L : ℂ) ^ 3 * (p2H_QC L K).eval t)

/-- The density `p_ρ(θ)`: the real part of `1 - 2 t Q_V'/(V Q_V)` at `t = ρ e^{iθ}`. -/
def p2H_prho (L : ℕ) [NeZero L] (K ρ θ : ℝ) : ℝ :=
  (p2H_resp L K (ρ * Complex.exp (θ * Complex.I))).re

/-- The measure `p_ρ(θ) dθ/(2π)` on `(0, 2π]`. -/
def p2H_rhoMeasure (L : ℕ) [NeZero L] (K ρ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
    fun θ ↦ ENNReal.ofReal (p2H_prho L K ρ θ / (2 * Real.pi))

/-- The coefficient `H_m[Q_V](y) = [t^m] t ∂_t Q_V/Q_V` of (eq:Hdef) at `y = e^{-4K}`. -/
def p2H_HR (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℝ := p2B_H (exAH_QR L K) m

/-- The Poisson kernel `(1 - ρ²)/(1 - 2ρ cos(θ - φ) + ρ²)` of (eq:poisson-zeros). -/
def p2H_poisson (ρ φ θ : ℝ) : ℝ :=
  (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos (θ - φ) + ρ ^ 2)

/-- `H_m[Q_V](y)` is the value at `y = e^{-4K}` of `H_m[Q_V] ∈ ℤ[y]`, and it is `-V` times the
normalised power sum `exAH_qL L m` of the library. -/
theorem p2H_HR_eq (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) :
    p2H_HR L K m = aeval (exAE_y K) (p2B_H (exAH_Q L) m) ∧
      p2H_HR L K m = -((L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L m)) := by
  have h1 : p2H_HR L K m = aeval (exAE_y K) (p2B_H (exAH_Q L) m) := by
    rw [p2H_HR, exAH_QR, p2B_H_map _ _ (exAH_Q_coeff_zero L)]
    rfl
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h2 : exAH_qL L m =
      -(((L : ℚ) ^ 3)⁻¹ • (p2B_H (exAH_Q L) m).map (Int.castRingHom ℚ)) := rfl
  refine ⟨h1, ?_⟩
  rw [h1, h2, map_neg, map_smul, exAH_aeval_map_int, Rat.smul_def]
  push_cast
  rw [mul_neg, neg_neg, mul_inv_cancel_left₀ hL0]

/-- `Q_V(t, y) = Σ_S y^{p(S)} t^{|S|}` at a complex point. -/
theorem p2H_QC_eval (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    (p2H_QC L K).eval t = ∑ S : Finset (InfraSite L),
      (exAE_y K : ℂ) ^ (3 * S.card - (exAH_torusBonds L S).card) * t ^ S.card := by
  rw [p2H_QC, exAH_pt_QR_eq_setPoly, anisoBS_setPoly, Finset.powerset_univ, Polynomial.map_sum,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, eval_monomial, map_pow]
  rfl

/-- `t ∂_t Q_V(t, y) = Σ_S |S| y^{p(S)} t^{|S|}` at a complex point. -/
theorem p2H_QC_deriv_eval (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    t * (derivative (p2H_QC L K)).eval t = ∑ S : Finset (InfraSite L),
      (S.card : ℂ) * ((exAE_y K : ℂ) ^ (3 * S.card - (exAH_torusBonds L S).card) *
        t ^ S.card) := by
  rw [p2H_QC, exAH_pt_QR_eq_setPoly, anisoBS_setPoly, Finset.powerset_univ, Polynomial.map_sum,
    derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, derivative_monomial, eval_monomial, map_pow]
  change _ = (S.card : ℂ) * ((algebraMap ℝ ℂ) (exAE_y K) ^ _ * _)
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- The Euler operator `θ_i` on `∏_{k ∈ S} t_k`. -/
theorem p2H_theta_prod {σ R : Type*} [DecidableEq σ] [CommRing R] (i : σ) (S : Finset σ) :
    p2H_theta R i (∏ k ∈ S, MvPolynomial.X k) =
      (if i ∈ S then (1 : R) else 0) • ∏ k ∈ S, MvPolynomial.X k := by
  rw [p2H_prod_X, p2H_theta_monomial, p2H_ind_apply]
  split_ifs <;> simp

/-- The diagonal `t_i = t` of `Q_V(𝐭, y)` is `Q_V(t, y)`, and the diagonal of `Σ_i θ_i Q_V` is
`t Q_V'(t, y)` (`05`, lines 139-140). -/
theorem p2H_diagonal (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    MvPolynomial.eval (fun _ ↦ t) (p2H_Qy L (exAE_y K : ℂ)) = (p2H_QC L K).eval t ∧
      MvPolynomial.eval (fun _ ↦ t)
        (∑ i : InfraSite L, p2H_theta ℂ i (p2H_Qy L (exAE_y K : ℂ))) =
        t * (derivative (p2H_QC L K)).eval t := by
  constructor
  · rw [p2H_Qy_eq, p2H_QC_eval, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X, Finset.prod_const]
  · rw [p2H_Qy_eq, p2H_QC_deriv_eval]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h : ∀ i : InfraSite L, MvPolynomial.eval (fun _ ↦ t) (p2H_theta ℂ i
        (MvPolynomial.C ((exAE_y K : ℂ) ^ (3 * S.card - (exAH_torusBonds L S).card)) *
          ∏ k ∈ S, MvPolynomial.X k)) = (if i ∈ S then (1 : ℂ) else 0) *
        ((exAE_y K : ℂ) ^ (3 * S.card - (exAH_torusBonds L S).card) * t ^ S.card) := by
      intro i
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, p2H_theta_prod, smul_comm,
        MvPolynomial.smul_eval, MvPolynomial.smul_eval, map_prod]
      simp only [MvPolynomial.eval_X, Finset.prod_const]
    simp only [h]
    rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### Audit S5.10: one vertex -/

/-- A polynomial of degree at most one in `t_i`, as a function of `t_i`: it is `A + B t_i` with
`A = P|_{t_i = 0}` and `B = ∂_{t_i} P|_{t_i = 0}`, and `∂_{t_i} P` does not depend on `t_i`. -/
theorem p2H_vertex_form {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ)
    (hP : p2H_Multiaffine P) (i : σ) (z : σ → ℂ) (s : ℂ) :
    MvPolynomial.eval (Function.update z i s) P =
        MvPolynomial.eval (Function.update z i 0) P +
          MvPolynomial.eval (Function.update z i 0) (MvPolynomial.pderiv i P) * s ∧
      MvPolynomial.eval (Function.update z i s) (MvPolynomial.pderiv i P) =
        MvPolynomial.eval (Function.update z i 0) (MvPolynomial.pderiv i P) := by
  have hM : ∀ (m : σ →₀ ℕ) (a : ℂ), m i = 0 → ∀ s : ℂ,
      MvPolynomial.eval (Function.update z i s) (MvPolynomial.monomial m a) =
        MvPolynomial.eval (Function.update z i 0) (MvPolynomial.monomial m a) := by
    intro m a hm s
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hki : k ≠ i := by
      rintro rfl
      exact Finsupp.mem_support_iff.1 hk hm
    rw [Function.update_of_ne hki, Function.update_of_ne hki]
  have key : ∀ m : σ →₀ ℕ, m i ≤ 1 → ∀ a : ℂ,
      MvPolynomial.eval (Function.update z i s) (MvPolynomial.monomial m a) =
        MvPolynomial.eval (Function.update z i 0) (MvPolynomial.monomial m a) +
          MvPolynomial.eval (Function.update z i 0)
            (MvPolynomial.pderiv i (MvPolynomial.monomial m a)) * s ∧
      MvPolynomial.eval (Function.update z i s)
          (MvPolynomial.pderiv i (MvPolynomial.monomial m a)) =
        MvPolynomial.eval (Function.update z i 0)
          (MvPolynomial.pderiv i (MvPolynomial.monomial m a)) := by
    intro m hm a
    have h0 : (m - Finsupp.single i 1 : σ →₀ ℕ) i = 0 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [MvPolynomial.pderiv_monomial]
    refine ⟨?_, hM _ _ h0 s⟩
    rcases Nat.eq_zero_or_pos (m i) with hi | hi
    · rw [hM m a hi s, hi]
      simp
    · have hi1 : m i = 1 := by omega
      have hm2 : (MvPolynomial.monomial m a : MvPolynomial σ ℂ) =
          MvPolynomial.monomial (m - Finsupp.single i 1) a * MvPolynomial.X i := by
        have hexp : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
          ext k
          rcases eq_or_ne k i with rfl | hk
          · simp [hi1]
          · simp [hk.symm]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hexp]
      rw [hm2, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, Function.update_self,
        Function.update_self, mul_zero, zero_add, hi1, Nat.cast_one, mul_one, hM _ a h0 s]
  rw [← MvPolynomial.support_sum_monomial_coeff P]
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_congr rfl fun m hm ↦ (key m (hP m hm i) _).1,
    Finset.sum_congr rfl fun m hm ↦ (key m (hP m hm i) _).2⟩

/-- `Q_V(𝐭, y)` is multiaffine. -/
theorem p2H_Qy_multiaffine {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (y : R) :
    p2H_Multiaffine (p2H_Qy L y) := by
  classical
  intro m hm i
  rw [p2H_Qy_eq] at hm
  obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  rw [p2H_prod_X, MvPolynomial.C_mul_monomial] at hS
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hS), p2H_ind_apply]
  split_ifs <;> simp

/-- `Re((α - w)/(α + w)) = (|α|² - |w|²)/|α + w|²`. -/
theorem p2H_re_cayley (α w : ℂ) :
    ((α - w) / (α + w)).re = (‖α‖ ^ 2 - ‖w‖ ^ 2) / ‖α + w‖ ^ 2 := by
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq (α + w), ← add_div]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- **Audit S5.10** (`05`, lines 131-138). Let `0 < y ≤ 1`, let `i` be a vertex and let all
`|t_k| < 1`. As a function of `t_i`, the other fugacities fixed, `Q_V(𝐭, y) = A + B t_i` with
`A = Q_V|_{t_i = 0}`, `B = ∂_{t_i} Q_V|_{t_i = 0}`; here `A ≠ 0`, `|B| ≤ |A|`, and
`Re(1 - 2 θ_i Q_V/Q_V) = Re((A - B t_i)/(A + B t_i)) = (|A|² - |B t_i|²)/|A + B t_i|² > 0`. -/
theorem p2H_one_vertex (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (i : InfraSite L)
    (z : InfraSite L → ℂ) (hz : ∀ k, ‖z k‖ < 1) (A B : ℂ)
    (hA : A = MvPolynomial.eval (Function.update z i 0) (p2H_Qy L (y : ℂ)))
    (hB : B = MvPolynomial.eval (Function.update z i 0)
      (MvPolynomial.pderiv i (p2H_Qy L (y : ℂ)))) :
    (∀ s : ℂ, MvPolynomial.eval (Function.update z i s) (p2H_Qy L (y : ℂ)) = A + B * s) ∧
      A ≠ 0 ∧ ‖B‖ ≤ ‖A‖ ∧
      1 - 2 * (MvPolynomial.eval z (p2H_theta ℂ i (p2H_Qy L (y : ℂ))) /
        MvPolynomial.eval z (p2H_Qy L (y : ℂ))) = (A - B * z i) / (A + B * z i) ∧
      ((A - B * z i) / (A + B * z i)).re =
        (‖A‖ ^ 2 - ‖B * z i‖ ^ 2) / ‖A + B * z i‖ ^ 2 ∧
      0 < (‖A‖ ^ 2 - ‖B * z i‖ ^ 2) / ‖A + B * z i‖ ^ 2 := by
  have hform := p2H_vertex_form _ (p2H_Qy_multiaffine L (y : ℂ)) i z
  have h1 : ∀ s : ℂ, MvPolynomial.eval (Function.update z i s) (p2H_Qy L (y : ℂ)) = A + B * s :=
    fun s ↦ by rw [hA, hB]; exact (hform s).1
  have hAB : ∀ s : ℂ, ‖s‖ < 1 → A + B * s ≠ 0 := by
    intro s hs
    rw [← h1 s]
    refine p2H_polydisk L y hy0 hy1 _ fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hk]
      exact hz k
  have hA0 : A ≠ 0 := by simpa using hAB 0 (by simp)
  have hBA : ‖B‖ ≤ ‖A‖ := p2H_linear_bound hAB
  have hz0 : A + B * z i ≠ 0 := hAB _ (hz i)
  have hzz : Function.update z i (z i) = z := Function.update_eq_self i z
  have h2 : MvPolynomial.eval z (p2H_Qy L (y : ℂ)) = A + B * z i := by
    have h := h1 (z i)
    rwa [hzz] at h
  have h3 : MvPolynomial.eval z (p2H_theta ℂ i (p2H_Qy L (y : ℂ))) = z i * B := by
    have h := (hform (z i)).2
    rw [hzz, ← hB] at h
    rw [p2H_theta_apply, map_mul, MvPolynomial.eval_X, h]
  refine ⟨h1, hA0, hBA, ?_, p2H_re_cayley _ _, ?_⟩
  · rw [h2, h3, eq_div_iff hz0, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hz0]
    ring
  · refine div_pos ?_ (pow_pos (norm_pos_iff.2 hz0) 2)
    have h4 : ‖B * z i‖ < ‖A‖ := by
      rw [norm_mul]
      rcases eq_or_lt_of_le (norm_nonneg B) with hB0 | hB0
      · rw [← hB0, zero_mul]
        exact norm_pos_iff.2 hA0
      · exact (mul_lt_of_lt_one_right hB0 (hz i)).trans_le hBA
    exact sub_pos.2 (pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero)

/-! ### Audit S5.11: (eq:response-positive) -/

/-- For `K ≥ 0` the variable `y = e^{-4K}` lies in `(0, 1]`. -/
theorem p2H_y_mem (K : ℝ) (hK : 0 ≤ K) : 0 < exAE_y K ∧ exAE_y K ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [exAE_y, Real.exp_le_one_iff]
  linarith

/-- `Q_V(t, y) ≠ 0` for complex `|t| < 1` and `0 < y ≤ 1` (the diagonal of the polydisk). -/
theorem p2H_QC_ne_zero (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℂ) (ht : ‖t‖ < 1) :
    (p2H_QC L K).eval t ≠ 0 := by
  obtain ⟨h0, h1⟩ := p2H_y_mem K hK
  rw [← (p2H_diagonal L K t).1]
  exact p2H_polydisk L _ h0 h1 _ fun _ ↦ ht

/-- **Audit S5.11, (eq:response-positive).** For every periodic cube, `0 < y ≤ 1`
(`y = e^{-4K}`, `K ≥ 0`) and complex `|t| < 1`: `Re(1 - 2 t Q_V'(t, y)/(V Q_V(t, y))) > 0`. The
proof is the paper's: average `p2H_one_vertex` over the vertices. -/
theorem p2H_response_positive (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℂ) (ht : ‖t‖ < 1) :
    0 < (p2H_resp L K t).re := by
  obtain ⟨h0, h1⟩ := p2H_y_mem K hK
  have hQ := p2H_QC_ne_zero L K hK t ht
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLpos : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3
  have h2 : p2H_resp L K t = (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ i : InfraSite L,
      (1 - 2 * (MvPolynomial.eval (fun _ ↦ t) (p2H_theta ℂ i (p2H_Qy L (exAE_y K : ℂ))) /
        MvPolynomial.eval (fun _ ↦ t) (p2H_Qy L (exAE_y K : ℂ)))) := by
    have h3 := (p2H_diagonal L K t).2
    rw [map_sum] at h3
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, h3, (p2H_diagonal L K t).1,
      Finset.sum_const, Finset.card_univ, exAH_pt_card_site, nsmul_eq_mul, mul_one, p2H_resp]
    push_cast
    field_simp
  rw [h2, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_pos (inv_pos.2 hLpos) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  obtain ⟨-, -, -, h4, h5, h6⟩ := p2H_one_vertex L (exAE_y K) h0 h1 i (fun _ ↦ t)
    (fun _ ↦ ht) _ _ rfl rfl
  rw [h4, h5]
  exact h6

/-- **(eq:response-positive) in the variable `y`**: for `0 < y ≤ 1` and complex `|t| < 1`,
`Q_V(t, y) ≠ 0` and `Re(1 - 2 t Q_V'(t, y)/(V Q_V(t, y))) > 0`. -/
theorem p2H_response_positive_y (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (t : ℂ)
    (ht : ‖t‖ < 1) :
    (p2E_QF L (y : ℂ)).eval t ≠ 0 ∧
      0 < (1 - 2 * t * (derivative (p2E_QF L (y : ℂ))).eval t /
        ((L : ℂ) ^ 3 * (p2E_QF L (y : ℂ)).eval t)).re := by
  have hK : 0 ≤ -Real.log y / 4 := by
    have := Real.log_nonpos hy0.le hy1
    linarith
  have hy : exAE_y (-Real.log y / 4) = y := by
    rw [exAE_y, show -4 * (-Real.log y / 4) = Real.log y by ring, Real.exp_log hy0]
  have hQ : p2E_QF L (y : ℂ) = p2H_QC L (-Real.log y / 4) := by
    rw [p2E_QF, p2H_QC, exAH_QR, Polynomial.map_map, hy]
    congr 1
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp
    · simp
  rw [hQ]
  exact ⟨p2H_QC_ne_zero L _ hK t ht, p2H_response_positive L _ hK t ht⟩

/-! ### Audit S7.06, S7.07: (eq:poisson-zeros) -/

/-- The logarithmic derivative of a product of linear factors: for `P = ∏_r (X - r)` and `t` not
among the `r`, `P(t) ≠ 0` and `t P'(t) = P(t) Σ_r t/(t - r)`. -/
theorem p2H_logDeriv_roots (s : Multiset ℂ) (t : ℂ) (ht : ∀ r ∈ s, t ≠ r) :
    ((s.map fun r ↦ (X - C r : ℂ[X])).prod).eval t ≠ 0 ∧
      t * (derivative (s.map fun r ↦ (X - C r : ℂ[X])).prod).eval t =
        ((s.map fun r ↦ (X - C r : ℂ[X])).prod).eval t * (s.map fun r ↦ t / (t - r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr ↦ ht r (Multiset.mem_cons_of_mem hr)
    have ha : t - a ≠ 0 := sub_ne_zero.2 (ht a (Multiset.mem_cons_self a s))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    refine ⟨mul_ne_zero ha h1, ?_⟩
    rw [mul_add, mul_left_comm t (t - a), h2]
    field_simp

/-- `Q_V(·, y)` as the product of the factors `X - r_j` over its zeros. -/
theorem p2H_QC_prod (L : ℕ) [NeZero L] (K : ℝ) :
    p2H_QC L K = ((exAH_zeros L K).map fun r ↦ (X - C r : ℂ[X])).prod := by
  have h := (IsAlgClosed.splits (p2H_QC L K)).eq_prod_roots_of_monic
    ((exAH_QR_monic L K).map (algebraMap ℝ ℂ))
  rw [exAH_zeros, aroots_def]
  exact h

/-- **Audit S7.06, (eq:poisson-zeros), first line.** If `t` is not a zero of `Q_V(·, y)`, then
`1 - 2 t Q_V'(t, y)/(V Q_V(t, y)) = V⁻¹ Σ_j (r_j + t)/(r_j - t)`. The paper has `|t| < 1`, where
the hypothesis holds for `0 < y ≤ 1` (`p2H_QC_ne_zero`). -/
theorem p2H_poisson_zeros (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) (ht : (p2H_QC L K).eval t ≠ 0) :
    p2H_resp L K t = ((exAH_zeros L K).map fun r ↦ (r + t) / (r - t)).sum / (L : ℂ) ^ 3 := by
  have hr : ∀ r ∈ exAH_zeros L K, t ≠ r := by
    rintro r hr rfl
    rw [exAH_zeros, aroots_def] at hr
    exact ht (isRoot_of_mem_roots hr)
  obtain ⟨h1, h2⟩ := p2H_logDeriv_roots (exAH_zeros L K) t hr
  rw [← p2H_QC_prod] at h1 h2
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h3 : ((exAH_zeros L K).map fun r ↦ (r + t) / (r - t)).sum =
      (L : ℂ) ^ 3 - 2 * ((exAH_zeros L K).map fun r ↦ t / (t - r)).sum := by
    have h4 : ((exAH_zeros L K).map fun _ ↦ (1 : ℂ)).sum = (L : ℂ) ^ 3 := by
      rw [Multiset.map_const', Multiset.sum_replicate, exAH_zeros_card, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    rw [← h4, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hrm ↦ ?_)
    have h5 : t - r ≠ 0 := sub_ne_zero.2 (hr r hrm)
    have h6 : r - t ≠ 0 := sub_ne_zero.2 (hr r hrm).symm
    rw [div_eq_iff h6, sub_mul, one_mul, show 2 * (t / (t - r)) * (r - t) =
      -(2 * (t / (t - r) * (t - r))) by ring, div_mul_cancel₀ _ h5]
    ring
  rw [p2H_resp, mul_assoc, h2, h3]
  field_simp

/-- **(eq:poisson-zeros), first line, in the paper's range**: for `0 < y ≤ 1` (`K ≥ 0`) and
complex `|t| < 1`, `1 - 2 t Q_V'(t, y)/(V Q_V(t, y)) = V⁻¹ Σ_j (r_j + t)/(r_j - t)`. -/
theorem p2H_poisson_zeros_disk (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℂ) (ht : ‖t‖ < 1) :
    p2H_resp L K t = ((exAH_zeros L K).map fun r ↦ (r + t) / (r - t)).sum / (L : ℂ) ^ 3 :=
  p2H_poisson_zeros L K t (p2H_QC_ne_zero L K hK t ht)

/-- The Poisson kernel is positive for `0 ≤ ρ < 1`. -/
theorem p2H_poisson_pos (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (φ θ : ℝ) : 0 < p2H_poisson ρ φ θ := by
  have h2 : -1 ≤ Real.cos (θ - φ) := Real.neg_one_le_cos _
  have h3 : Real.cos (θ - φ) ≤ 1 := Real.cos_le_one _
  refine div_pos (by nlinarith) ?_
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), pow_pos (sub_pos.2 h1) 2]

/-- `|e^{iφ} - ρ e^{iθ}|² = 1 - 2ρ cos(θ - φ) + ρ²`. -/
theorem p2H_dist_sq (ρ φ θ : ℝ) :
    ‖Complex.exp (φ * Complex.I) - ρ * Complex.exp (θ * Complex.I)‖ ^ 2 =
      1 - 2 * ρ * Real.cos (θ - φ) + ρ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq φ + ρ ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The Poisson kernel is the real part of `(r + t)/(r - t)` at `r = e^{iφ}`, `t = ρ e^{iθ}`. -/
theorem p2H_poisson_re (ρ : ℝ) (φ θ : ℝ) :
    ((Complex.exp (φ * Complex.I) + ρ * Complex.exp (θ * Complex.I)) /
      (Complex.exp (φ * Complex.I) - ρ * Complex.exp (θ * Complex.I))).re =
      p2H_poisson ρ φ θ := by
  have h := p2H_re_cayley (Complex.exp (φ * Complex.I)) (-(ρ * Complex.exp (θ * Complex.I)))
  rw [sub_neg_eq_add, ← sub_eq_add_neg, norm_neg, p2H_dist_sq, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, one_pow] at h
  exact h

/-- A point of modulus one is `e^{iθ}` with `θ` its argument. -/
theorem p2H_exp_arg (z : ℂ) (hz : ‖z‖ = 1) : Complex.exp (z.arg * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

/-- `|ρ e^{iθ}| < 1` for `0 ≤ ρ < 1`. -/
theorem p2H_norm_point (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h0]

/-- The real part of a sum over a multiset. -/
theorem p2H_re_ms_sum {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ((s.map f).sum).re = (s.map fun a ↦ (f a).re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- A nonempty sum of positive terms over a multiset is positive. -/
theorem p2H_ms_sum_pos {α : Type*} (s : Multiset α) (f : α → ℝ) (hs : 0 < Multiset.card s)
    (hf : ∀ a, 0 < f a) : 0 < (s.map f).sum := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons]
  refine add_pos_of_pos_of_nonneg (hf a) (Multiset.sum_nonneg fun x hx ↦ ?_)
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
  exact (hf b).le

/-- **Audit S7.07, (eq:poisson-zeros), second line.** For `0 < y ≤ 1`, `0 ≤ ρ < 1` and every real
`θ`, with `r_j = e^{iθ_j}`, `θ_j = arg r_j`, and `t = ρ e^{iθ}`:
`Re(1 - 2 t Q_V'/(V Q_V)) = V⁻¹ Σ_j (1 - ρ²)/(1 - 2ρ cos(θ - θ_j) + ρ²)`, an average of positive
kernels; hence it is positive, which is (eq:response-positive) again. -/
theorem p2H_poisson_zeros_re (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (θ : ℝ) :
    (∀ r ∈ exAH_zeros L K, Complex.exp (r.arg * Complex.I) = r) ∧
      p2H_prho L K ρ θ =
        ((exAH_zeros L K).map fun r ↦ p2H_poisson ρ r.arg θ).sum / (L : ℝ) ^ 3 ∧
      0 < ((exAH_zeros L K).map fun r ↦ p2H_poisson ρ r.arg θ).sum / (L : ℝ) ^ 3 := by
  have hexp : ∀ r ∈ exAH_zeros L K, Complex.exp (r.arg * Complex.I) = r :=
    fun r hr ↦ p2H_exp_arg r (exAH_zeros_norm L K hK r hr)
  have hp := p2H_norm_point ρ h0 h1 θ
  have h2 : p2H_prho L K ρ θ =
      ((exAH_zeros L K).map fun r ↦ p2H_poisson ρ r.arg θ).sum / (L : ℝ) ^ 3 := by
    rw [p2H_prho, p2H_poisson_zeros L K _ (p2H_QC_ne_zero L K hK _ hp),
      show ((L : ℂ) ^ 3) = (((L : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      p2H_re_ms_sum]
    congr 2
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    rw [← p2H_poisson_re, hexp r hr]
  refine ⟨hexp, h2, ?_⟩
  have hLpos : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3
  refine div_pos (p2H_ms_sum_pos _ _ ?_ fun r ↦ p2H_poisson_pos ρ h0 h1 _ _) hLpos
  rw [exAH_zeros_card]
  exact pow_pos (NeZero.pos L) 3

/-! ### Audit S7.10: the moments of one Poisson kernel -/

/-- `1 - 2ρ cos(θ - φ) + ρ² > 0` for `0 ≤ ρ < 1`. -/
theorem p2H_poisson_den_pos (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (φ θ : ℝ) :
    0 < 1 - 2 * ρ * Real.cos (θ - φ) + ρ ^ 2 := by
  have h3 : Real.cos (θ - φ) ≤ 1 := Real.cos_le_one _
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), pow_pos (sub_pos.2 h1) 2]

/-- The Poisson kernel is continuous in `θ`, for `0 ≤ ρ < 1`. -/
theorem p2H_poisson_continuous (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (φ : ℝ) :
    Continuous (p2H_poisson ρ φ) := by
  have h2 : Continuous fun θ : ℝ ↦ 1 - 2 * ρ * Real.cos (θ - φ) + ρ ^ 2 := by fun_prop
  exact (continuous_const (y := 1 - ρ ^ 2)).div h2
    fun θ ↦ (p2H_poisson_den_pos ρ h0 h1 φ θ).ne'

/-- The `m`-th cosine moment of the Poisson kernel:
`∫_0^{2π} cos(mθ) P_ρ(θ - φ) dθ/(2π) = ρ^m cos(mφ)` (`07`, lines 68-70). -/
theorem p2H_poisson_cos (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (φ : ℝ) (m : ℕ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (m * θ) * p2H_poisson ρ φ θ) / (2 * Real.pi) =
      ρ ^ m * Real.cos (m * φ) := by
  have hw : (ρ : ℂ) * Complex.exp (φ * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using p2H_norm_point ρ h0 h1 φ
  have hd : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ m) (Metric.ball 0 1) :=
    (differentiable_pow m).diffContOnCl
  have h := hd.circleAverage_poissonKernel_smul' hw
  rw [Real.circleAverage_def] at h
  have hint : ∀ θ : ℝ, ((‖circleMap 0 1 θ - 0‖ ^ 2 -
      ‖(ρ : ℂ) * Complex.exp (φ * Complex.I) - 0‖ ^ 2) /
      ‖circleMap 0 1 θ - 0 - ((ρ : ℂ) * Complex.exp (φ * Complex.I) - 0)‖ ^ 2) •
        circleMap 0 1 θ ^ m =
      ((p2H_poisson ρ φ θ : ℝ) : ℂ) * Complex.exp ((m * θ : ℝ) * Complex.I) := by
    intro θ
    have hc : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by
      rw [circleMap, Complex.ofReal_one, one_mul, zero_add]
    have hcos : Real.cos (φ - θ) = Real.cos (θ - φ) := by
      rw [← Real.cos_neg, neg_sub]
    rw [hc, sub_zero, sub_zero, p2H_dist_sq ρ θ φ, hcos, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_pow, Complex.real_smul, ← Complex.exp_natCast_mul, p2H_poisson]
    congr 2
    push_cast
    ring
  simp only [hint] at h
  have hcont : Continuous fun θ : ℝ ↦
      ((p2H_poisson ρ φ θ : ℝ) : ℂ) * Complex.exp ((m * θ : ℝ) * Complex.I) := by
    have := p2H_poisson_continuous ρ h0 h1 φ
    fun_prop
  have h2 := congrArg Complex.re h
  rw [Complex.smul_re, ← Complex.reCLM_apply (∫ θ in (0 : ℝ)..2 * Real.pi, _),
    ← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)] at h2
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
  rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    show (m : ℂ) * (φ * Complex.I) = ((m * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, smul_eq_mul] at h2
  rw [← h2, div_eq_inv_mul]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _

/-- `cos^{2n}(θ/2) = 4^{-n} [binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) cos(mθ)]`
(`05`, lines 171-176). -/
theorem p2H_cos_pow (n : ℕ) (θ : ℝ) :
    Real.cos (θ / 2) ^ (2 * n) = 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) * Real.cos (m * θ)) := by
  have h := exAA_circle_identity (Circle.exp θ) n
  have h2 : ∀ m : ℕ, ((Circle.exp θ : ℂ) ^ m).re = Real.cos (m * θ) := by
    intro m
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul,
      show (m : ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp only [h2] at h
  have h3 : (1 + ((Circle.exp θ : Circle) : ℂ).re) / 2 = Real.cos (θ / 2) ^ 2 := by
    rw [Circle.coe_exp]
    exact exAH_fold_exp θ
  rw [pow_mul, ← h3, h, inv_pow, one_div]

/-- Integration of `cos^{2n}(θ/2)` against a continuous function through its cosine moments. -/
theorem p2H_cos_pow_integral (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (θ / 2) ^ (2 * n) * g θ) / (2 * Real.pi) =
      1 / 4 ^ n * ((Nat.centralBinom n : ℝ) *
          ((∫ θ in (0 : ℝ)..2 * Real.pi, g θ) / (2 * Real.pi)) +
        2 * ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) *
          ((∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (m * θ) * g θ) / (2 * Real.pi))) := by
  have h1 : ∀ θ : ℝ, Real.cos (θ / 2) ^ (2 * n) * g θ =
      1 / 4 ^ n * ((Nat.centralBinom n : ℝ) * g θ +
        2 * ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) * (Real.cos (m * θ) * g θ)) := by
    intro θ
    rw [p2H_cos_pow, mul_assoc, add_mul, mul_assoc 2, Finset.sum_mul]
    simp only [mul_assoc]
  have h2 : ∀ m : ℕ, IntervalIntegrable (fun θ ↦ ((2 * n).choose (n + m) : ℝ) *
      (Real.cos (m * θ) * g θ)) volume 0 (2 * Real.pi) := fun m ↦
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun m _ ↦ h2 m]
  simp only [intervalIntegral.integral_const_mul]
  rw [mul_div_assoc, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
  simp only [mul_div_assoc]

/-- **Audit S7.10** (`07`, lines 86-93). The Poisson kernel of the zero `e^{iφ}` integrates
`cos^{2n}(θ/2)` against `dθ/(2π)` to
`4^{-n} [binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) ρ^m cos(mφ)]`, for `0 ≤ ρ < 1`, and this tends
to `λ^n = cos^{2n}(φ/2)` as `ρ ↑ 1`. -/
theorem p2H_poisson_moment (φ : ℝ) (n : ℕ) :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (θ / 2) ^ (2 * n) * p2H_poisson ρ φ θ) /
          (2 * Real.pi) =
        1 / 4 ^ n * ((Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
          ((2 * n).choose (n + m) : ℝ) * ρ ^ m * Real.cos (m * φ))) ∧
      Tendsto (fun ρ : ℝ ↦ (∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.cos (θ / 2) ^ (2 * n) * p2H_poisson ρ φ θ) / (2 * Real.pi))
        (𝓝[<] 1) (𝓝 ((Real.cos (φ / 2) ^ 2) ^ n)) := by
  have h1 : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (θ / 2) ^ (2 * n) * p2H_poisson ρ φ θ) /
          (2 * Real.pi) =
        1 / 4 ^ n * ((Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
          ((2 * n).choose (n + m) : ℝ) * ρ ^ m * Real.cos (m * φ)) := by
    intro ρ h0 h1
    have h2 := p2H_poisson_cos ρ h0 h1 φ 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, pow_zero] at h2
    rw [p2H_cos_pow_integral n _ (p2H_poisson_continuous ρ h0 h1 φ), h2, mul_one]
    simp only [p2H_poisson_cos ρ h0 h1 φ, mul_assoc]
  refine ⟨h1, ?_⟩
  have hcont : Continuous fun ρ : ℝ ↦ 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) * ρ ^ m * Real.cos (m * φ)) := by
    fun_prop
  have h2 := hcont.tendsto 1
  simp only [one_pow, mul_one] at h2
  rw [← p2H_cos_pow, pow_mul] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  exact (h1 ρ hρ.1.le hρ.2).symm

/-- **Audit S7.10 for the zeros of `Q_V`.** For `0 < y ≤ 1` and every zero `r_j = e^{iθ_j}`, the
integral of `cos^{2n}(θ/2)` against the `j`-th kernel tends to `λ_j(y)^n` as `ρ ↑ 1`,
`λ_j = cos²(θ_j/2)` the folded zero. -/
theorem p2H_poisson_moment_zeros (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∀ r ∈ exAH_zeros L K, Real.cos (r.arg / 2) ^ 2 = exAH_fold r ∧
      Tendsto (fun ρ : ℝ ↦ (∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.cos (θ / 2) ^ (2 * n) * p2H_poisson ρ r.arg θ) / (2 * Real.pi))
        (𝓝[<] 1) (𝓝 (exAH_fold r ^ n)) := by
  intro r hr
  have h := (p2E_fold_circle r (exAH_zeros_norm L K hK r hr)).1
  refine ⟨h.symm, ?_⟩
  rw [h]
  exact (p2H_poisson_moment r.arg n).2

/-! ### Audit S5.13: the Fourier series of `p_ρ` -/

/-- The power sums of the inverse zeros: `Σ_j r_j^{-m} = -H_m[Q_V](y)` for `m ≥ 1`, `K ≥ 0`. -/
theorem p2H_inv_power_sum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (m : ℕ) (hm : 1 ≤ m) :
    ((exAH_zeros L K).map fun r ↦ r⁻¹ ^ m).sum = (-p2H_HR L K m : ℝ) := by
  rw [exAH_power_sums L K hK m hm, (p2H_HR_eq L K m).2, neg_neg]

/-- `|H_m[Q_V](y)| ≤ V` for `0 < y ≤ 1` (the zeros lie on the unit circle). -/
theorem p2H_HR_abs_le (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (m : ℕ) :
    |p2H_HR L K m| ≤ (L : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [p2H_HR, p2B_H_zero, abs_zero]
    positivity
  · have h1 := p2H_inv_power_sum L K hK m hm
    have h2 := p2E_ms_norm_sum_le (exAH_zeros L K) (fun r ↦ r⁻¹ ^ m) 1 fun r hr ↦ by
      rw [norm_pow, norm_inv, exAH_zeros_norm L K hK r hr, inv_one, one_pow]
    rw [h1, exAH_zeros_card, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h2
    exact_mod_cast h2

/-- **"The magnetization is analytic in the disk and equals one at the origin"**
(`05`, lines 154-155), for `0 < y ≤ 1`; its Taylor series is `1 - (2/V) Σ_{m ≥ 1} H_m[Q_V](y) t^m`
for `|t| < 1`. -/
theorem p2H_resp_analytic (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    AnalyticOnNhd ℂ (p2H_resp L K) (Metric.ball 0 1) ∧ p2H_resp L K 0 = 1 ∧
      ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun m : ℕ ↦ (p2H_HR L K (m + 1) : ℂ) * t ^ (m + 1))
        ((L : ℂ) ^ 3 / 2 * (1 - p2H_resp L K t)) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  refine ⟨?_, by simp [p2H_resp], fun t ht ↦ ?_⟩
  · refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) Metric.isOpen_ball
    have ht1 : ‖t‖ < 1 := by simpa using ht
    have hne : (L : ℂ) ^ 3 * (p2H_QC L K).eval t ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hL0) (p2H_QC_ne_zero L K hK t ht1)
    have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ 2 * t * (derivative (p2H_QC L K)).eval t) t := by
      fun_prop
    have h2 : DifferentiableAt ℂ (fun t : ℂ ↦ (L : ℂ) ^ 3 * (p2H_QC L K).eval t) t := by
      fun_prop
    exact ((differentiableAt_const 1).sub (h1.div h2 hne)).differentiableWithinAt
  · have hQ := p2H_QC_ne_zero L K hK t ht
    have hterm : ∀ r ∈ exAH_zeros L K,
        HasSum (fun m : ℕ ↦ -(r⁻¹ ^ (m + 1) * t ^ (m + 1))) (-(t / (r - t))) := by
      intro r hr
      have hr1 := exAH_zeros_norm L K hK r hr
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hr1
        exact zero_ne_one hr1
      have hlt : ‖r⁻¹ * t‖ < 1 := by
        rw [norm_mul, norm_inv, hr1, inv_one, one_mul]
        exact ht
      have h1 := ((hasSum_geometric_of_norm_lt_one hlt).mul_left (r⁻¹ * t)).neg
      have hrt : r - t ≠ 0 := by
        intro h0
        rw [← sub_eq_zero.1 h0, hr1] at ht
        exact lt_irrefl _ ht
      have hrt2 : 1 - r⁻¹ * t ≠ 0 := by
        intro h0
        apply hrt
        have h2 : r * (1 - r⁻¹ * t) = r - t := by
          rw [mul_sub, mul_one, mul_inv_cancel_left₀ hr0]
        rw [← h2, h0, mul_zero]
      convert h1 using 1
      · funext m
        rw [← mul_pow, pow_succ']
      · rw [neg_inj, div_eq_iff hrt, ← div_eq_mul_inv, div_mul_eq_mul_div, eq_div_iff hrt2]
        field_simp
    have h2 := p2E_ms_hasSum (exAH_zeros L K) _ _ hterm
    have h3 : ∀ m : ℕ, ((exAH_zeros L K).map fun r ↦ -(r⁻¹ ^ (m + 1) * t ^ (m + 1))).sum =
        (p2H_HR L K (m + 1) : ℂ) * t ^ (m + 1) := by
      intro m
      rw [Multiset.sum_map_neg, Multiset.sum_map_mul_right,
        p2H_inv_power_sum L K hK (m + 1) (Nat.succ_pos m)]
      push_cast
      ring
    simp only [h3] at h2
    convert h2 using 1
    have h4 := p2H_poisson_zeros L K t hQ
    have h5 : ((exAH_zeros L K).map fun r ↦ (r + t) / (r - t)).sum =
        (L : ℂ) ^ 3 + 2 * ((exAH_zeros L K).map fun r ↦ t / (r - t)).sum := by
      have h6 : ((exAH_zeros L K).map fun _ ↦ (1 : ℂ)).sum = (L : ℂ) ^ 3 := by
        rw [Multiset.map_const', Multiset.sum_replicate, exAH_zeros_card, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      rw [← h6, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr ↦ ?_)
      have hrt : r - t ≠ 0 := by
        intro h0
        rw [← sub_eq_zero.1 h0, exAH_zeros_norm L K hK r hr] at ht
        exact lt_irrefl _ ht
      field_simp
      ring
    rw [h4, h5, Multiset.sum_map_neg]
    field_simp
    ring

/-- For `K ≥ 0`, `0 ≤ ρ < 1` and every `θ`:
`p_ρ(θ) = 1 - (2/V) Σ_m H_m[Q_V](y) ρ^m cos(mθ)` as a convergent series (the term `m = 0` is
zero). -/
theorem p2H_prho_tsum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (θ : ℝ) :
    p2H_prho L K ρ θ =
      1 - 2 / (L : ℝ) ^ 3 * ∑' m : ℕ, p2H_HR L K m * ρ ^ m * Real.cos (m * θ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h := (p2H_resp_analytic L K hK).2.2 _ (p2H_norm_point ρ h0 h1 θ)
  have h2 := Complex.hasSum_re h
  have h3 : ∀ m : ℕ, ((p2H_HR L K m : ℂ) * ((ρ : ℂ) * Complex.exp (θ * Complex.I)) ^ m).re =
      p2H_HR L K m * ρ ^ m * Real.cos (m * θ) := by
    intro m
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow, ← mul_assoc,
      ← Complex.ofReal_mul,
      show (m : ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [h3] at h2
  have h4 : ((L : ℂ) ^ 3 / 2 * (1 - p2H_resp L K (ρ * Complex.exp (θ * Complex.I)))).re =
      (L : ℝ) ^ 3 / 2 * (1 - p2H_prho L K ρ θ) := by
    rw [show (L : ℂ) ^ 3 / 2 = (((L : ℝ) ^ 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, p2H_prho]
  rw [h4] at h2
  have h5 : p2H_HR L K 0 * ρ ^ 0 * Real.cos ((0 : ℕ) * θ) = 0 := by
    rw [p2H_HR, p2B_H_zero, zero_mul, zero_mul]
  have h6 := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ p2H_HR L K m * ρ ^ m * Real.cos (m * θ))
    1).1 (by simpa only [Finset.sum_range_one, h5, sub_zero] using h2)
  rw [h6.tsum_eq]
  field_simp
  ring

/-- The terms of the Fourier series are dominated by `V ρ^m`. -/
theorem p2H_HR_summable (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) : Summable fun m : ℕ ↦ |p2H_HR L K m * ρ ^ m| := by
  refine Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one h0 h1).mul_left ((L : ℝ) ^ 3))
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 m)]
  exact mul_le_mul_of_nonneg_right (p2H_HR_abs_le L K hK m) (pow_nonneg h0 m)

/-- The integral of a sum over a multiset of continuous functions. -/
theorem p2H_ms_integral {α : Type*} (s : Multiset α) (f : α → ℝ → ℝ) (hf : ∀ a, Continuous (f a))
    (a b : ℝ) : (Continuous fun θ ↦ (s.map fun r ↦ f r θ).sum) ∧
      ∫ θ in a..b, (s.map fun r ↦ f r θ).sum = (s.map fun r ↦ ∫ θ in a..b, f r θ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [continuous_const]
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨(hf r).add ih.1, ?_⟩
    rw [intervalIntegral.integral_add ((hf r).intervalIntegrable _ _)
      (ih.1.intervalIntegrable _ _), ih.2]

/-- The density `p_ρ` is continuous. -/
theorem p2H_prho_continuous (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) : Continuous (p2H_prho L K ρ) := by
  have h : p2H_prho L K ρ = fun θ ↦
      ((exAH_zeros L K).map fun r ↦ p2H_poisson ρ r.arg θ).sum / (L : ℝ) ^ 3 :=
    funext fun θ ↦ (p2H_poisson_zeros_re L K hK ρ h0 h1 θ).2.1
  rw [h]
  exact (p2H_ms_integral _ _ (fun r : ℂ ↦ p2H_poisson_continuous ρ h0 h1 r.arg) 0 1).1.div_const _

/-- Integration against `p_ρ dθ/(2π)` is the average over the zeros of the integrals against
their Poisson kernels. -/
theorem p2H_prho_integral (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, g θ * p2H_prho L K ρ θ) / (2 * Real.pi) =
      ((exAH_zeros L K).map fun r ↦
        (∫ θ in (0 : ℝ)..2 * Real.pi, g θ * p2H_poisson ρ r.arg θ) / (2 * Real.pi)).sum /
        (L : ℝ) ^ 3 := by
  have h2 : ∀ θ : ℝ, g θ * p2H_prho L K ρ θ =
      ((exAH_zeros L K).map fun r ↦ g θ * p2H_poisson ρ r.arg θ).sum / (L : ℝ) ^ 3 := by
    intro θ
    rw [(p2H_poisson_zeros_re L K hK ρ h0 h1 θ).2.1, Multiset.sum_map_mul_left, mul_div_assoc]
  simp only [h2]
  rw [intervalIntegral.integral_div, (p2H_ms_integral (exAH_zeros L K)
    (fun (r : ℂ) θ ↦ g θ * p2H_poisson ρ r.arg θ) (fun r : ℂ ↦
    hg.mul (p2H_poisson_continuous ρ h0 h1 r.arg)) 0 (2 * Real.pi)).2, Multiset.sum_map_div,
    div_right_comm]

/-- **Audit S5.13, the Fourier series** (`05`, lines 153-163). For `0 < y ≤ 1` and `0 ≤ ρ < 1`,
`p_ρ(θ) = 1 - (2/V) Σ_{m ≥ 1} H_m[Q_V](y) ρ^m cos(mθ)`, uniformly (and absolutely) convergent in
`θ`, and `∫_0^{2π} p_ρ(θ) dθ/(2π) = 1`. -/
theorem p2H_fourier_series (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) :
    TendstoUniformly (fun (N : ℕ) (θ : ℝ) ↦ 1 - 2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 N,
        p2H_HR L K m * ρ ^ m * Real.cos (m * θ)) (p2H_prho L K ρ) atTop ∧
      (Summable fun m : ℕ ↦ |p2H_HR L K m * ρ ^ m|) ∧
      (∫ θ in (0 : ℝ)..2 * Real.pi, p2H_prho L K ρ θ) / (2 * Real.pi) = 1 := by
  have hs := p2H_HR_summable L K hK ρ h0 h1
  refine ⟨?_, hs, ?_⟩
  · have h2 := tendstoUniformly_tsum_nat
      (f := fun (m : ℕ) (θ : ℝ) ↦ p2H_HR L K m * ρ ^ m * Real.cos (m * θ)) hs fun m θ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hu : UniformContinuous fun x : ℝ ↦ 1 - 2 / (L : ℝ) ^ 3 * x :=
      uniformContinuous_const.sub
        (ContinuousLinearMap.mul ℝ ℝ (2 / (L : ℝ) ^ 3)).uniformContinuous
    have h3 := hu.comp_tendstoUniformly h2
    have h4 : (fun x : ℝ ↦ 1 - 2 / (L : ℝ) ^ 3 * x) ∘
        (fun θ : ℝ ↦ ∑' m : ℕ, p2H_HR L K m * ρ ^ m * Real.cos (m * θ)) = p2H_prho L K ρ :=
      funext fun θ ↦ (p2H_prho_tsum L K hK ρ h0 h1 θ).symm
    rw [h4] at h3
    intro u hu
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h3 u hu)] with N hN θ
    have h5 : ∑ m ∈ Finset.Icc 1 N, p2H_HR L K m * ρ ^ m * Real.cos (m * θ) =
        ∑ m ∈ Finset.range (N + 1), p2H_HR L K m * ρ ^ m * Real.cos (m * θ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), p2H_HR,
        p2B_H_zero, zero_mul, zero_mul, zero_add]
      rfl
    rw [h5]
    exact hN θ
  · have h2 := p2H_prho_integral L K hK ρ h0 h1 (fun _ ↦ 1) continuous_const
    simp only [one_mul] at h2
    have h3 : ∀ r : ℂ, (∫ θ in (0 : ℝ)..2 * Real.pi, p2H_poisson ρ r.arg θ) / (2 * Real.pi) =
        1 := by
      intro r
      have h := p2H_poisson_cos ρ h0 h1 r.arg 0
      simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, pow_zero] using h
    rw [h2]
    simp only [h3]
    rw [Multiset.map_const', Multiset.sum_replicate, exAH_zeros_card, nsmul_eq_mul, mul_one]
    push_cast
    exact div_self (pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L)))

/-- **Audit S5.13, the probability measure** (`05`, line 163): for `0 < y ≤ 1` and `0 ≤ ρ < 1`
the density `p_ρ` is positive and continuous and `p_ρ(θ) dθ/(2π)` is a probability measure on the
circle of angles; integrals against it are the integrals `∫_0^{2π} f(θ) p_ρ(θ) dθ/(2π)`. -/
theorem p2H_rho_probability (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) :
    (∀ θ : ℝ, 0 < p2H_prho L K ρ θ) ∧ Continuous (p2H_prho L K ρ) ∧
      IsProbabilityMeasure (p2H_rhoMeasure L K ρ) ∧
      ∀ f : ℝ → ℝ, ∫ θ, f θ ∂(p2H_rhoMeasure L K ρ) =
        (∫ θ in (0 : ℝ)..2 * Real.pi, f θ * p2H_prho L K ρ θ) / (2 * Real.pi) := by
  have hpos : ∀ θ : ℝ, 0 < p2H_prho L K ρ θ := fun θ ↦ by
    obtain ⟨-, h2, h3⟩ := p2H_poisson_zeros_re L K hK ρ h0 h1 θ
    rw [h2]
    exact h3
  have hcont := p2H_prho_continuous L K hK ρ h0 h1
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmeas : Measurable fun θ ↦ ENNReal.ofReal (p2H_prho L K ρ θ / (2 * Real.pi)) :=
    (hcont.div_const _).measurable.ennreal_ofReal
  refine ⟨hpos, hcont, ⟨?_⟩, fun f ↦ ?_⟩
  · rw [p2H_rhoMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_div,
        (p2H_fourier_series L K hK ρ h0 h1).2.2, ENNReal.ofReal_one]
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1
        ((hcont.div_const _).intervalIntegrable _ _)
    · exact Filter.Eventually.of_forall fun θ ↦ (div_pos (hpos θ) hpi).le
  · rw [p2H_rhoMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← intervalIntegral.integral_of_le hpi.le, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change (ENNReal.ofReal (p2H_prho L K ρ θ / (2 * Real.pi))).toReal • f θ = _
    rw [ENNReal.toReal_ofReal (div_pos (hpos θ) hpi).le, smul_eq_mul]
    ring

/-! ### Audit S5.15: (eq:fourier-moment) -/

/-- The `m`-th cosine moment of `p_ρ`: for `m ≥ 1`, `∫ cos(mθ) p_ρ dθ/(2π)` is
`ρ^m V⁻¹ Σ_j cos(mθ_j) = -ρ^m H_m[Q_V](y)/V` (`07`, lines 68-75). -/
theorem p2H_prho_cos (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (m * θ) * p2H_prho L K ρ θ) / (2 * Real.pi) =
        ρ ^ m * (((exAH_zeros L K).map fun r ↦ Real.cos (m * r.arg)).sum / (L : ℝ) ^ 3) ∧
      ((exAH_zeros L K).map fun r ↦ Real.cos (m * r.arg)).sum = -p2H_HR L K m := by
  constructor
  · rw [p2H_prho_integral L K hK ρ h0 h1 (fun θ ↦ Real.cos (m * θ)) (by fun_prop)]
    simp only [p2H_poisson_cos ρ h0 h1]
    rw [Multiset.sum_map_mul_left, mul_div_assoc]
  · have h := congrArg Complex.re (p2H_inv_power_sum L K hK m hm)
    rw [p2H_re_ms_sum, Complex.ofReal_re] at h
    rw [← h]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr ↦ ?_)
    have hr1 := exAH_zeros_norm L K hK r hr
    conv_rhs => rw [← p2H_exp_arg r hr1]
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul,
      show (m : ℂ) * -(r.arg * Complex.I) = ((-(m * r.arg) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- **Audit S5.15, (eq:fourier-moment).** For `0 < y ≤ 1`, `0 ≤ ρ < 1` and every `n ≥ 0`,
`∫_0^{2π} cos^{2n}(θ/2) p_ρ(θ) dθ/(2π)
  = 4^{-n} [binom(2n, n) - (2/V) Σ_{m=1}^n binom(2n, n+m) ρ^m H_m[Q_V](y)]`. -/
theorem p2H_fourier_moment (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (n : ℕ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (θ / 2) ^ (2 * n) * p2H_prho L K ρ θ) /
        (2 * Real.pi) =
      1 / 4 ^ n * ((Nat.centralBinom n : ℝ) - 2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [p2H_cos_pow_integral n _ (p2H_prho_continuous L K hK ρ h0 h1),
    (p2H_fourier_series L K hK ρ h0 h1).2.2, mul_one]
  have h2 : ∀ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) *
      ((∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (m * θ) * p2H_prho L K ρ θ) / (2 * Real.pi)) =
      -(1 / (L : ℝ) ^ 3) * (((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m) := by
    intro m hm
    obtain ⟨h3, h4⟩ := p2H_prho_cos L K hK ρ h0 h1 m (Finset.mem_Icc.1 hm).1
    rw [h3, h4]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- **The limit `ρ ↑ 1` of (eq:fourier-moment)** (`05`, lines 187-189) is the finite-volume moment
`m_{V,n}(y) = V⁻¹ Σ_j λ_j(y)^n`, stage E's `p2E_mom L K n`. -/
theorem p2H_fourier_moment_limit (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    Tendsto (fun ρ : ℝ ↦ (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.cos (θ / 2) ^ (2 * n) * p2H_prho L K ρ θ) / (2 * Real.pi))
      (𝓝[<] 1) (𝓝 (p2E_mom L K n)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hcont : Continuous fun ρ : ℝ ↦ 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) -
      2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m) := by
    fun_prop
  have h2 := hcont.tendsto 1
  have h3 : 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) - 2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
      ((2 * n).choose (n + m) : ℝ) * 1 ^ m * p2H_HR L K m) = p2E_mom L K n := by
    rw [p2E_mom_bracket L K hK n]
    congr 1
    rw [sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(p2H_HR_eq L K m).2, one_pow]
    field_simp
  rw [h3] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  exact (p2H_fourier_moment L K hK ρ hρ.1.le hρ.2 n).symm

end

end Ising3D
