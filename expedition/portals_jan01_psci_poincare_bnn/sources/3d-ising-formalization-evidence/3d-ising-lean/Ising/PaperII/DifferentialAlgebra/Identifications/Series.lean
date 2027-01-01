import Ising.PaperII.Arithmetic.Kernels.Dict
import Ising.PaperII.Supplements.Appendices.Traces
import Ising.PaperII.Supplements.Sections.ClausesH
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.DifferentialAlgebra.Closure.Log
import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.PaperII.DifferentialAlgebra.Layers.Field
import Ising.PaperII.Pressure.TreeExpansion.ZeroFree
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Height
import Ising.PaperII.Pressure.Analyticity.SecondDifference
import Ising.PaperII.Arithmetic.LowOrders.Moment
import Ising.PaperII.DifferentialAlgebra.Identifications.Models

set_option autoImplicit false

/-!
# Paper II: one letter, one object (series, moments, occupation ratios, expansions)

The paper uses one letter for one object, while the library has several definitions of it: over
different rings, for different models, as a formal series and as a function. The theorems below
prove that they agree. Statements and proofs by the independent symbol audit of 2026-12-17 (49
symbols, 171 pairs of definitions; table in the evidence folder `symbol_audit/SYMBOLS.md`).
-/

open Filter Topology Polynomial MeasureTheory Metric
open scoped TensorProduct PowerSeries ENNReal

namespace Ising3D

universe u v

/-- Shift of a sum over `1 ≤ n ≤ N`. -/
theorem p2I_aux_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N 1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- The library's `B_0`, `C_0` are `0`; the paper has `B_n`, `C_n` only for `n ≥ 1`. -/
theorem p2I_aux_B_zero : exAE_B 0 = 0 ∧ exAE_C 0 = 0 ∧ ∀ d : ℕ, p2N_C d 0 = 0 := by
  have h : exAE_C 0 = 0 := by simp [exAE_C]
  exact ⟨by simp [exAE_B, h], h, fun d ↦ by simp [p2N_C, p2D_fwd]⟩

/-- (Appendix G, l.163-173 and Section 5, l.368-372, Section 6, l.87-92, S5.35, S6.09) the truncated
pressure `ψ_{3D,N}(K,h)` of (eq:directional-pressure) on the isotropic diagonal is
`ψ^{[N]}(y,h)` of (eq:truncated-pressure), (eq:field-error), and so is the complex truncation of
appendix C. -/
theorem p2I_truncated_pressure (N : ℕ) (K h : ℝ) :
    p2N_psiN N (fun _ : Fin 3 ↦ K) h = p2F_psiN N (exAE_y K) h ∧
    p2N_psiN N (fun _ : Fin 3 ↦ K) h = exAP_psiSeries N K h ∧
    p2K_psiTrunc N ((K : ℂ), (h : ℂ)) = ((p2F_psiN N (exAE_y K) h : ℝ) : ℂ) := by
  have hy : p2N_y (fun _ : Fin 3 ↦ K) = fun _ ↦ exAE_y K := rfl
  have h1 : p2N_psiN N (fun _ : Fin 3 ↦ K) h = p2F_psiN N (exAE_y K) h := by
    rw [p2N_psiN, p2F_psiN, hy, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.log_pow, p2I_aux_sum_Icc]
    congr 1
    · push_cast
      ring
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [p2N_C_diagonal_real _ (n + 1) (by omega), p2N_eta, div_pow, div_pow, one_pow]
      push_cast
      ring
  refine ⟨h1, by rw [h1, p2F_psiN_eq], ?_⟩
  rw [p2K_psiTrunc, p2F_psiN]
  have h2 : p2K_y (K : ℂ) = ((exAE_y K : ℝ) : ℂ) := by
    rw [p2K_y, exAE_y]
    push_cast
    rfl
  have h3 : Complex.log (2 * Complex.cosh (h : ℂ)) = ((Real.log (2 * Real.cosh h) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by have := Real.cosh_pos h; positivity)]
    push_cast
    rfl
  have h4 : Real.log (exAE_y K) = -4 * K := by rw [exAE_y, Real.log_exp]
  simp only [p2K_xi, h2, p2W_B_ofReal]
  rw [h3, h4]
  push_cast
  ring

/-- (Appendix G, l.134-145, G.16; Appendix H, l.189-198, H.19; Section 3, l.475-481, Section 4,
l.434-445, Section 5, l.33-40; Appendix G, l.81-87) the polynomials `Q_V(𝐭, y)` in independent
vertex fugacities used by appendices G and H for the directional and for the four-dimensional
model, and the sum `Q_{V,o}` over `S ∋ o`, are on the isotropic diagonal those of sections 3-5.
-/
theorem p2I_multifugacity_forms :
    (∀ (L : ℕ) [NeZero L] {R : Type u} [CommRing R] (y : R),
      p2N_Qmv (fun _ : Fin 3 ↦ L) (fun _ ↦ y) = p2H_Qy L y) ∧
    (∀ {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type u} [CommRing R] (y : R),
      p2N_Qmv N (fun _ ↦ y) = MvPolynomial.aeval (fun o : Option (p2A_TorusSite N) ↦
        o.elim (MvPolynomial.C y) MvPolynomial.X) (p2O_Qmv N)) ∧
    (∀ (L : ℕ) [NeZero L], p2O_Qmv (fun _ : Fin 3 ↦ L) = p2C_Qmv L) ∧
    ∀ (L : ℕ) [NeZero L] (o : InfraSite L), (p2N_QTo (fun _ : Fin 3 ↦ L) o).map
      (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = p2G_QVo L o := by
  have hp : ∀ (L : ℕ) [NeZero L] (S : Finset (InfraSite L)),
      ∑ i, p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i = 3 * S.card - (exAH_torusBonds L S).card := by
    intro L _ S
    have h1 : ∑ i, p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i = (exAH_torusBonds L S).card := by
      rw [exAH_torusBonds, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [p2N_ei, Finset.card_filter]
      rfl
    have h3 : ∑ i, (p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i +
        p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i) = 3 * S.card := by
      rw [Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ S i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, h1] at h3
    omega
  have h2 : ∀ {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type u} [CommRing R] (y : R),
      p2N_Qmv N (fun _ ↦ y) = MvPolynomial.aeval (fun o : Option (p2A_TorusSite N) ↦
        o.elim (MvPolynomial.C y) MvPolynomial.X) (p2O_Qmv N) := by
    intro d N _ R _ y
    rw [p2N_Qmv, p2O_Qmv, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, map_pow, map_mul, map_pow, map_prod, p2O_ptot]
    simp only [MvPolynomial.aeval_X, Option.elim]
  have h3 : ∀ (L : ℕ) [NeZero L], p2O_Qmv (fun _ : Fin 3 ↦ L) = p2C_Qmv L := by
    intro L _
    rw [p2O_Qmv, p2C_Qmv]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [p2O_ptot, hp L S]
  refine ⟨fun L _ R _ y ↦ ?_, h2, h3, fun L _ o ↦ ?_⟩
  · rw [h2, h3, p2H_Qy]
  · rw [p2N_QTo, p2G_QVo, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
    simp only [Polynomial.map_pow, Polynomial.map_C]
    have h4 : ∀ i : Fin 3, (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom
        (MvPolynomial.X i) = X := fun i ↦ MvPolynomial.aeval_X _ _
    simp only [h4]
    rw [Finset.prod_pow_eq_pow_sum, hp L S, ← map_pow, mul_comm, C_mul_X_pow_eq_monomial]

/-- (Section 3, l.158-163, 230-235, S3.20; Appendix G, l.47-55, G.05) the Laurent polynomial `Φ_G`
of (eq:incidence-product) for the nearest-neighbour graph `G = (Λ_L, E_G)` is the product over
the bonds `(x, e_i)` of the torus used for `Q_V`, and at `y₁ = y₂ = y₃ = y` the product
`Φ_G^{(3)}` of appendix G is the same element, on the torus and on boxes. -/
theorem p2I_incidence_product {k : Type u} [Field k] (t y : k) :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      p2A_PhiGraph (p2G_torusGraph L) (fun _ ↦ t * y ^ 3) (fun _ ↦ y⁻¹) = p2A_PhiTorus L t y) ∧
    (∀ (L : ℕ) [NeZero L], p2A_PhiDir (p2A_torusdSrc fun _ : Fin 3 ↦ L)
      (p2A_torusdDst fun _ : Fin 3 ↦ L) (p2A_torusdDir fun _ : Fin 3 ↦ L) t (fun _ ↦ y) =
        p2A_PhiTorus L t y) ∧
    ∀ V : Finset Site, p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t (fun _ ↦ y) =
      p2A_PhiSite V t y := by
  have hdir : ∀ {Λ B : Type} (dir : B → Fin 3), p2A_dirW dir (fun _ ↦ y) = fun _ ↦ y⁻¹ :=
    fun dir ↦ rfl
  have hA : ∀ {Λ : Type}, (p2A_dirA t (fun _ : Fin 3 ↦ y) : Λ → k) = fun _ ↦ t * y ^ 3 := by
    intro Λ
    funext v
    simp [p2A_dirA]
  refine ⟨fun L _ hL ↦ ?_, fun L _ ↦ ?_, fun V ↦ ?_⟩
  · rw [p2A_PhiGraph, p2A_PhiTorus, ← p2Y_aux_edges L hL, infraEdges,
      Finset.prod_image fun a _ b _ h ↦ infra_bond_injective L hL h]
    congr 1
    exact Finset.prod_congr rfl fun x _ ↦ by rw [p2G_torus_degree L hL x]
  · rw [p2A_PhiDir, hA, p2A_PhiTorus_eq]
    rfl
  · rw [p2A_PhiDir, hA, p2A_PhiSite]
    rfl

/-- (Section 5, l.351-358, S5.33; Section 6, l.404-407, S6.55; Appendix G, l.157) the moment `m_n(y)
= 2ξ₀^n B_n(y)` used in the kernel of appendix I (`p2Q_mom`, any ring) is the moment `m_n(y)` of
sections 5-7 for `n ≥ 1`; at `n = 0` the first is `0`, the second is `m_0 = 1`; and at `y₁ = y₂
= y₃ = y` the `m_n` of appendix G is the same number for every `n`. -/
theorem p2I_moments (K : ℝ) :
    (∀ n : ℕ, 1 ≤ n → p2Q_mom ℝ (exAE_y K) n = exAE_M n K) ∧
    (p2Q_mom ℝ (exAE_y K) 0 = 0 ∧ exAE_M 0 K = 1) ∧
    ∀ n : ℕ, p2N_mlim (fun _ : Fin 3 ↦ K) n = exAE_M n K := by
  refine ⟨fun n hn ↦ ?_, ⟨?_, by simp [exAE_M]⟩, fun n ↦ ?_⟩
  · rw [p2Q_mom, exAE_M, ite_eq_right (by omega), exAE_d]
    congr 3
    simp
    ring
  · rw [p2Q_mom, p2I_aux_B_zero.1, map_zero, mul_zero]
  · rw [p2N_mlim, exAE_M]
    split_ifs with h
    · rfl
    · have h1 : p2N_y (fun _ : Fin 3 ↦ K) = fun _ ↦ exAE_y K := rfl
      rw [h1, p2N_C_diagonal_real _ n (by omega), exAE_d, div_pow]
      ring

/-- (Appendix G, l.159-160, 176-180, 270-273, G.22) the analytic functions `𝓕_3(η,y,y,y)`,
`𝓑_3(η,y,y,y)` of appendix G are `𝓕((1-y)η,y)`, `𝓑((1-y)η,y)` of appendices B and C at every
complex `η`. -/
theorem p2I_analytic_diagonal (y : ℝ) (η : ℂ) :
    p2N_Fan (fun _ : Fin 3 ↦ y) η = p2K_calF ((1 - (y : ℂ)) * η) (y : ℂ) ∧
    p2N_Ban (fun _ : Fin 3 ↦ y) η = p2K_calB ((1 - (y : ℂ)) * η) (y : ℂ) := by
  have h0 : p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 0) = 0 := by
    rw [p2I_aux_B_zero.2.2]
    exact map_zero (MvPolynomial.aeval fun _ : Fin 3 ↦ y)
  constructor
  · rw [p2N_Fan, p2W_tsum_succ _ (by simp), p2K_calF]
    refine tsum_congr fun n ↦ ?_
    rw [p2N_C_diagonal_real y (n + 1) (by omega), p2W_B_ofReal, mul_pow]
    push_cast
    ring
  · rw [p2N_Ban, p2W_tsum_succ _ (by rw [h0]; simp), p2K_calB]
    refine tsum_congr fun n ↦ ?_
    rw [p2N_C_diagonal_real y (n + 1) (by omega), p2W_B_ofReal, mul_pow]
    push_cast
    ring

/-- The part of `Q_V(t, y)` with the vertex `o` unoccupied. -/
noncomputable def p2I_aux_free (L : ℕ) [NeZero L] (o : InfraSite L) : (ℤ[X])[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset (InfraSite L))).filter (fun S ↦ o ∉ S),
    monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))

/-- The unoccupied part has constant term one. -/
theorem p2I_aux_free_zero (L : ℕ) [NeZero L]
    (o : InfraSite L) : (p2I_aux_free L o).coeff 0 = 1 := by
  rw [p2I_aux_free, finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
    exact Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)
  · intro h
    simp at h

/-- The coefficients of the formal occupation ratio on the torus are integer polynomials in `y`,
those of `Q_{V,o}/(Q_V - Q_{V,o})`. -/
theorem p2I_aux_torusR (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    p2G_torusR L o = PowerSeries.map p2B_iota
      (((p2G_QVo L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
        PowerSeries.invOfUnit ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1) := by
  have h0 : PowerSeries.constantCoeff ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, p2I_aux_free_zero]
  have h1 : p2G_P (p2G_torusGraph L) (fun _ ↦ p2G_q) (Finset.univ.erase o) (fun _ ↦ p2G_lam) =
      PowerSeries.map p2B_iota ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [← Polynomial.polynomial_map_coe, p2G_P, p2I_aux_free, p2G_coe_map_sum]
    refine Finset.sum_congr ?_ fun S _ ↦ by
      rw [p2G_wt_series _ _ (p2G_torus_edgesIn_le L hL S), p2G_torus_edgesIn L hL]
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h ho
      exact absurd (h ho) (Finset.notMem_erase o _)
    · intro h x hx
      exact Finset.mem_erase.2 ⟨fun hxo ↦ h (hxo ▸ hx), Finset.mem_univ _⟩
  rw [p2G_torusR, p2G_ratio, p2G_torus_occ L hL, h1, map_mul, p2N_map_invOfUnit _ _ h0,
    Polynomial.polynomial_map_coe]

/-- The value of a lattice-gas sum over a family of vertex sets of the torus at `λ = t y³`. -/
theorem p2I_aux_gas_eval (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y t : ℂ) (hy : y ≠ 0)
    (T : Finset (Finset (InfraSite L))) :
    ((∑ S ∈ T, monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))).map
      (eval₂RingHom (Int.castRingHom ℂ) y)).eval t =
    ∑ S ∈ T, exAF_gasW (infraEdges L) y (fun _ ↦ t * y ^ 3) S := by
  rw [Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hle : (exAH_torusBonds L S).card ≤ 3 * S.card := by
    have := p2G_torus_edgesIn_le L hL S
    rwa [p2G_torus_edgesIn L hL] at this
  rw [exAF_gasW, p2K_torus_edgesIn L hL, Finset.prod_const, Polynomial.map_monomial, eval_monomial]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, mul_pow, ← pow_mul, hk, pow_add]
  simp
  field_simp

/-- (Section 3, l.503-543, Section 3, l.545-555, S3.49, S3.52; Appendix B, l.127-151, B.17; Appendix
B, l.153-157) the occupation ratio `𝓡_o` on the torus, "regular on this disk" for `|y| = 3/2`,
`|t| < 1/108`, is the sum of the formal series `𝓡_o ∈ E[[t]]` of (eq:vertex-split), with its
coefficients evaluated at `y`. -/
theorem p2I_occupation_ratio_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) (y : ℂ)
    (hy : ‖y‖ = 3 / 2) (t : ℂ)
    (ht : ‖t‖ < 1 / 108) :
    HasSum (fun m : ℕ ↦ RatFunc.eval (algebraMap ℚ ℂ) y
        (PowerSeries.coeff m (p2G_torusR L o)) * t ^ m)
      (exAF_gasOcc (infraEdges L) y (fun _ ↦ t * y ^ 3) o /
        exAF_gasFree (infraEdges L) y (fun _ ↦ t * y ^ 3) o) := by
  have hy0 : y ≠ 0 := fun h ↦ by norm_num [h] at hy
  set e : ℤ[X] →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) y with he
  set N : ℂ[X] := (p2G_QVo L o).map e with hN
  set D : ℂ[X] := (p2I_aux_free L o).map e with hD
  set G : (ℤ[X])⟦X⟧ := ((p2G_QVo L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
    PowerSeries.invOfUnit ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1 with hG
  have hocc : ∀ s : ℂ, exAF_gasOcc (infraEdges L) y (fun _ ↦ s * y ^ 3) o = N.eval s := fun s ↦ by
    rw [hN, p2G_QVo, p2I_aux_gas_eval L hL y s hy0, exAF_gasOcc]
  have hfree : ∀ s : ℂ, exAF_gasFree (infraEdges L) y (fun _ ↦ s * y ^ 3) o = D.eval s := fun s ↦ by
    rw [hD, p2I_aux_free, p2I_aux_gas_eval L hL y s hy0, exAF_gasFree]
  have hne : ∀ s ∈ ball (0 : ℂ) (1 / 108), D.eval s ≠ 0 := fun s hs ↦ by
    have hs' : ‖s‖ ≤ 1 / 108 := (mem_ball_zero_iff.1 hs).le
    have h := (p2K_zero_free_six (infraEdges L) (p2K_torus_loopless L hL) (p2K_torus_deg L) y hy
      (fun _ ↦ s * y ^ 3) fun _ ↦ by simpa using (p2K_shifted_activity y s hy hs' 0).2.2).2 o
    rw [← hfree]
    exact h.2.1
  have hdiff : DifferentiableOn ℂ (fun s ↦ N.eval s / D.eval s) (ball 0 (1 / 108)) := fun s hs ↦
    ((N.differentiableAt).div D.differentiableAt (hne s hs)).differentiableWithinAt
  have hball : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 108) := mem_ball_self (by norm_num)
  have han : AnalyticAt ℂ (fun s ↦ N.eval s / D.eval s) 0 :=
    (hdiff.analyticOnNhd isOpen_ball) 0 hball
  have hpoly : ∀ p : ℂ[X], AnalyticAt ℂ (fun s ↦ p.eval s) 0 ∧
      p2R_taylor 0 (fun s ↦ p.eval s) = (p : ℂ⟦X⟧) := fun p ↦ by
    have h1 : AnalyticAt ℂ (fun s ↦ p.eval s) 0 := p.differentiable.analyticAt 0
    refine ⟨h1, p2R_taylor_unique h1 (Eventually.of_forall fun z ↦ ?_)⟩
    simp only [Polynomial.coeff_coe, zero_add]
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
  have hT : p2R_taylor 0 (fun s ↦ N.eval s / D.eval s) = PowerSeries.map e G := by
    have h1 : p2R_taylor 0 (fun s ↦ N.eval s / D.eval s) * (D : ℂ⟦X⟧) = (N : ℂ⟦X⟧) := by
      rw [← (hpoly D).2, ← (hpoly N).2]
      have h2 := map_mul (p2R_taylorHom 0) ⟨_, han⟩ ⟨_, (hpoly D).1⟩
      refine h2.symm.trans ?_
      refine p2R_taylor_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hball] with s hs
      exact div_mul_cancel₀ _ (hne s hs)
    have h0 : PowerSeries.constantCoeff ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) =
        ((1 : (ℤ[X])ˣ) : ℤ[X]) := by
      rw [Polynomial.constantCoeff_coe, p2I_aux_free_zero, Units.val_one]
    have h3 : PowerSeries.map e G * (D : ℂ⟦X⟧) = (N : ℂ⟦X⟧) := by
      rw [hD, hN, Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, hG,
        mul_assoc, PowerSeries.invOfUnit_mul _ _ h0, mul_one]
    have hD0 : (D : ℂ⟦X⟧) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      rw [Polynomial.constantCoeff_coe, hD, coeff_map, p2I_aux_free_zero, map_one, map_zero] at this
      exact one_ne_zero this
    exact mul_right_cancel₀ hD0 (h1.trans h3.symm)
  have hsum := Complex.hasSum_taylorSeries_on_ball hdiff (mem_ball_zero_iff.2 ht)
  rw [hocc, hfree]
  refine hsum.congr_fun fun m ↦ ?_
  have h5 := congrArg (PowerSeries.coeff m) hT
  rw [p2R_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_map] at h5
  have h6 : RatFunc.eval (algebraMap ℚ ℂ) y (PowerSeries.coeff m (p2G_torusR L o)) =
      e (PowerSeries.coeff m G) := by
    rw [p2I_aux_torusR L hL, PowerSeries.coeff_map, p2B_iota, RingHom.comp_apply,
      RatFunc.eval_algebraMap, he, coe_eval₂RingHom, coe_mapRingHom,
      Algebra.algebraMap_self, RingHom.id_apply, eval₂_map]
    congr 1
  rw [h6, ← h5, smul_eq_mul, smul_eq_mul, sub_zero]
  ring

/-- (Section 2, l.86-101, S2.10; Section 5, l.433; Section 8, l.9-11) "the free energy per spin in
the thermodynamic limit is -k_BTψ_3D(y,h) = -k_BT lim L⁻³ log Z_{L³}(K,h)" with K = J/(k_BT), h
= H/(k_BT), y = e^{-4K}; the function of T used for the specific heat is its value at H = 0. -/
theorem p2I_free_energy (J H kB T : ℝ) :
    Tendsto (fun L : ℕ ↦ -(kB * T) * (Real.log (exAH_Z (L + 1) (J / (kB * T)) (H / (kB * T))) /
        ((L + 1 : ℕ) : ℝ) ^ 3)) atTop
      (𝓝 (-(kB * T) * p2F_psi3D (exAE_y (J / (kB * T))) (H / (kB * T)))) ∧
    p2M_freeEnergy J kB T = -(kB * T) * p2F_psi3D (exAE_y (J / (kB * T))) (0 / (kB * T)) := by
  refine ⟨?_, by rw [p2M_freeEnergy, zero_div]⟩
  rw [p2F_psi3D_eq]
  exact (exAH_torus_field_pressure _ _).const_mul _

/-- (Appendix H, l.118-131, H.11; Appendix B, l.172-177, B.20) the Mayer function of the anisotropic
lattice gas of appendix H, at equal couplings on the cubic torus, is `F_q` of (eq:occ) with `q =
y⁻¹`. -/
theorem p2I_mayer_function (L : ℕ) [NeZero L] (hL : 3 ≤ L) {F : Type u} [Field F] (y : F)
    (e : Sym2 (InfraSite L)) :
    p2O_mayer (fun _ : Fin 3 ↦ L) (fun _ ↦ y) e = p2K_Fq (infraEdges L) y⁻¹ e := by
  obtain ⟨h1, h2⟩ := p2G_torus_steps (fun _ : Fin 3 ↦ L) fun _ ↦ hL
  have h3 : e ∈ (p2G_stepGraph (p2N_tu fun _ : Fin 3 ↦ L)).edgeSet ↔ e ∈ infraEdges L := by
    rw [p2Y_aux_edges L hL, SimpleGraph.mem_edgeFinset]
    rfl
  rw [p2O_mayer, p2K_Fq]
  by_cases hd : e.IsDiag
  · simp [hd]
  · by_cases he : e ∈ infraEdges L
    · have h4 := p2G_stepW_const (p2N_tu fun _ : Fin 3 ↦ L) h1 h2 y⁻¹ e (h3.2 he)
      simp only [hd, h3.2 he, he, ↓reduceIte, h4]
    · simp only [hd, mt h3.1 he, he, ↓reduceIte]

/-- (Section 4, l.140-146, S4.14; Section 4, l.203-210, S4.22, S4.23; Section 4, l.375-379) "To
expand it at ξ = 0 we choose the branch with u(0) = 1, which corresponds to t = 0": the
expansions at `t = 0` of the elements `u`, `s`, `ξ`, `R_V` of `E(t)` (section 4.1) are the power
series `u`, `s(t)`, `ξ(t)`, `Q_V(t,y)(1+t)^{-V}` substituted in (eq:fold-log) and
(eq:ftransform). -/
theorem p2I_expansions_at_zero (L : ℕ) [NeZero L] :
    (∃ U : (RatFunc ℚ)⟦X⟧, PowerSeries.constantCoeff U = 1 ∧ U * (1 + PowerSeries.X) =
        1 - PowerSeries.X ∧ p2S_expand (p2B_u (RatFunc ℚ)) = HahnSeries.ofPowerSeries ℤ _ U) ∧
    p2S_expand (p2B_s (RatFunc ℚ)) = HahnSeries.ofPowerSeries ℤ _ (p2C_sSer (RatFunc ℚ)) ∧
    p2S_expand (p2B_xi p2B_yc) = HahnSeries.ofPowerSeries ℤ _ p2C_xiE ∧
    p2S_expand (p2B_RV L) = HahnSeries.ofPowerSeries ℤ _
      (((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) *
        PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ (L ^ 3)) 1) := by
  have hX : p2S_expand RatFunc.X = HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) PowerSeries.X := by
    rw [← RatFunc.algebraMap_X, p2S_expand_coe, Polynomial.coe_X]
  have h1X : p2S_expand (1 + RatFunc.X) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (1 + PowerSeries.X) := by
    rw [map_add, map_one, hX, map_add, map_one]
  have hne : (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0 := p2B_one_add_X_ne_zero _
  have hinv : ∀ n : ℕ, (1 + PowerSeries.X : (RatFunc ℚ)⟦X⟧) ^ n *
      PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ n) 1 = 1 := fun n ↦
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have hdiv : ∀ (n : ℕ) (a : RatFunc (RatFunc ℚ)) (A : (RatFunc ℚ)⟦X⟧),
      p2S_expand a = HahnSeries.ofPowerSeries ℤ _ A →
      p2S_expand (a / (1 + RatFunc.X) ^ n) = HahnSeries.ofPowerSeries ℤ _
        (A * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ n) 1) := by
    intro n a A h
    have h2 : p2S_expand ((1 + RatFunc.X) ^ n) ≠ 0 := (_root_.map_ne_zero _).2 (pow_ne_zero n hne)
    rw [map_div₀, div_eq_iff h2, map_pow, h1X, ← map_pow, ← map_mul, h, mul_assoc,
      mul_comm (PowerSeries.invOfUnit _ _), hinv, mul_one]
  have hs : p2S_expand (p2B_s (RatFunc ℚ)) =
      HahnSeries.ofPowerSeries ℤ _ (p2C_sSer (RatFunc ℚ)) := hdiv 2 _ _ hX
  refine ⟨⟨(1 - PowerSeries.X) * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 1) 1, ?_, ?_, ?_⟩,
    hs, ?_, hdiv _ _ _ (p2S_expand_coe _)⟩
  · simp
  · have := hinv 1
    rw [pow_one] at this ⊢
    rw [mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), this, mul_one]
  · have := hdiv 1 (1 - RatFunc.X) (1 - PowerSeries.X) (by
      rw [map_sub, map_one, hX, map_sub, map_one])
    rw [pow_one, pow_one] at this
    rw [pow_one]
    exact this
  · have hC : p2S_expand (RatFunc.C p2B_yc) =
        HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (1 - RatFunc.X : RatFunc ℚ)) := by
      rw [← RatFunc.algebraMap_C, p2S_expand_coe, Polynomial.coe_C]
      rfl
    rw [p2B_xi, p2C_xiE, map_mul, hs, hC, map_mul]

/-- (Appendix I, l.239-242, Section 4, l.203, Section 4, l.144-146, Appendix I, l.225-230) the field
`E(ξ)` of rational functions is embedded in `E((ξ))` in one way: the expansion at `ξ = 0` of
stage S, the expansion at the point `ρ = 0` used for the residues, and the embedding used for
differential algebraicity agree. -/
theorem p2I_embedding_rational (r : RatFunc (RatFunc ℚ)) :
    p2S_expand r = p2R_expandAt (0 : RatFunc ℚ) r ∧ p2S_expand r = p2Q_toLaurent (RatFunc ℚ) r := by
  have h1 : ∀ p : (RatFunc ℚ)[X], p2R_expandAt (0 : RatFunc ℚ)
      (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) p) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (p : (RatFunc ℚ)⟦X⟧) := fun p ↦
    p2R_expandAt_zero (RatFunc ℚ) p
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := (RatFunc ℚ)[X]) r
  constructor
  · rw [map_div₀, map_div₀, p2S_expand_coe, p2S_expand_coe, h1, h1]
    rfl
  · rw [map_div₀, map_div₀, p2S_expand_coe, p2S_expand_coe, p2Q_toLaurent_algebraMap,
      p2Q_toLaurent_algebraMap]

end Ising3D
