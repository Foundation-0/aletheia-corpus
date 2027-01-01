import Ising.PaperII.DifferentialAlgebra.Identifications.Range
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Isotropic

set_option autoImplicit false

/-!
# Paper II: one letter, one object (identifications that follow by unfolding)

The two symbol audits of 2026-12-17 also listed pairs of definitions that agree by unfolding or by a
short rewriting. They are stated here, so that no identification rests on reading alone.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-- The boxes `{0, …, L_i - 1}^d` of appendices A, G and C are one definition. -/
theorem p2I_boxes :
    (∀ {d : ℕ} (L : Fin d → ℕ), p2J_box (fun i ↦ (L i : ℤ)) = p2N_box L) ∧
      (∀ L : Fin 3 → ℕ, p2N_box L = box L) ∧ ∀ L : ℕ, lowT_cube L = box fun _ ↦ L :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `θ_i = t_i ∂_{t_i}`, the steps `e_i` of the torus, and "degree at most one in each `t_i`" in the
stages that use them. In `p2C_Multiaffine` one variable is `y`, and only the fugacities count. -/
theorem p2I_operators_unfold :
    (∀ {σ : Type*} (i : σ), p2C_theta i = p2H_theta ℤ i) ∧
      (∀ {d : ℕ} (N : Fin d → ℕ), p2N_tu N = fun i ↦ Pi.single i 1) ∧
      (∀ {σ R : Type*} [CommRing R] (P : MvPolynomial σ R),
        p2H_Multiaffine P ↔ p2N_Multiaffine P) ∧
      ∀ {σ : Type*} (P : MvPolynomial (Option σ) ℤ), p2H_Multiaffine P → p2C_Multiaffine P :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ h m hm i ↦ h m hm (some i)⟩

/-- The objects of appendix H in `d` dimensions with one coupling are, for `d = 3` and equal sides,
those of sections 2 to 4: `Q_V`, the operator `A`, the polynomial `W_V`, and the number
`Σ_i p_i(S) = 3|S| - e(S)`. -/
theorem p2I_three_dimensions (L : ℕ) [NeZero L] :
    p2O_Qiso (fun _ : Fin 3 ↦ L) = exAH_Q L ∧ p2O_opA (fun _ : Fin 3 ↦ L) = p2C_opA L ∧
      p2O_Wpoly (fun _ : Fin 3 ↦ L) = exAH_W L ∧
      ∀ S : Finset (InfraSite L),
        p2O_ptot (fun _ : Fin 3 ↦ L) S + (exAH_torusBonds L S).card = 3 * S.card := by
  have hQ : p2O_Qiso (fun _ : Fin 3 ↦ L) = exAH_Q L := p2N_QT_diagonal L
  refine ⟨hQ, rfl, ?_, fun S ↦ ?_⟩
  · rw [p2O_Wpoly, exAH_W, hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have h1 : ∑ i, p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i = (exAH_torusBonds L S).card := by
      rw [exAH_torusBonds, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.card_filter]
      rfl
    rw [← h1, p2O_ptot, ← Finset.sum_add_distrib]
    calc ∑ i, (p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i + p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i) =
          ∑ _i : Fin 3, S.card := Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ S i
      _ = 3 * S.card := by simp

/-- The directional `W_V` of appendix G at `y_1 = y_2 = y_3 = y` is `W_V`. -/
theorem p2I_W_diagonal (L : ℕ) [NeZero L] :
    (p2N_W fun _ : Fin 3 ↦ L).map
      (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = exAH_W L := by
  have h : (p2N_QTX fun _ : Fin 3 ↦ L).map
      (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = exAH_Q L := by
    rw [← p2N_QT_diagonal, p2N_QTX, p2N_QT, p2N_Q, p2N_QT, p2N_Q, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [Polynomial.map_prod]
  rw [p2N_W, ← exAH_recW_map, h, exAH_W, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Boltzmann weight and the Gibbs average of section 5: the weight of appendix G at equal
couplings, and the average over the spin configurations `σ : Λ → {±1}`. -/
theorem p2I_gibbs (L : ℕ) [NeZero L] (K h : ℝ) :
    (∀ S : Finset (InfraSite L),
      p2N_wT (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h S = p2E_weight L K h S) ∧
    ∀ g : (InfraSite L → ℝ) → ℝ, p2E_gibbs L K h (fun S ↦ g (spin S)) =
      (∑ σ : InfraSite L → ℤˣ, g (fun x ↦ ((σ x : ℤ) : ℝ)) *
        Real.exp (K * ∑ b : InfraSite L × Fin 3,
          ((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + infraUnit L b.2) : ℤ) : ℝ) +
            h * ∑ x, ((σ x : ℤ) : ℝ))) / exAH_Z L K h := by
  refine ⟨fun S ↦ ?_, fun g ↦ ?_⟩
  · simp only [p2N_wT, p2E_weight, Finset.mul_sum]
    rfl
  · rw [p2E_gibbs]
    congr 1
    exact p2I_aux_univ fun s : InfraSite L → ℝ ↦ g s *
      Real.exp (K * ∑ b : InfraSite L × Fin 3, s b.1 * s (b.1 + infraUnit L b.2) + h * ∑ x, s x)

/-- The complex objects at real couplings: `y = e^{-4K}`, `ξ = ξ₀/cosh² h`, `B_n(y)` and
`Q_V(t, y)`. -/
theorem p2I_complex_casts (K h : ℝ) :
    p2K_y (K : ℂ) = (exAE_y K : ℂ) ∧
      p2K_xi (K : ℂ) (h : ℂ) = ((exAE_d K / Real.cosh h ^ 2 : ℝ) : ℂ) ∧
      (∀ n : ℕ, (p2K_Bpoly n).eval (exAE_y K : ℂ) = ((aeval (exAE_y K) (exAE_B n) : ℝ) : ℂ)) ∧
      ∀ (L : ℕ) [NeZero L], p2H_QC L K = p2E_QF L (exAE_y K : ℂ) := by
  have hy : p2K_y (K : ℂ) = (exAE_y K : ℂ) := by
    rw [p2K_y, exAE_y]
    push_cast
    rfl
  refine ⟨hy, ?_, fun n ↦ ?_, fun L _ ↦ ?_⟩
  · rw [p2K_xi, hy, exAE_d]
    push_cast
    rw [div_div]
  · rw [p2K_Bpoly, Polynomial.eval_map]
    have h1 := Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B n)
    rw [Polynomial.aeval_def] at h1
    exact h1
  · rw [p2H_QC, exAH_QR, p2E_QF, Polynomial.map_map]
    congr 1
    ext <;> simp

/-- The Taylor series at `0` of sections 6 and I, the bound `φ(s) = (s/3)^{3/2}` of the two parts of
appendix I, and `ξ₀ = (1 - y)/4`. -/
theorem p2I_small_links :
    (∀ F : ℂ → ℂ, p2D_taylor F = p2R_taylor 0 F) ∧ (∀ s : ℕ, isoFld_phi s = p2Q_phi s) ∧
      ∀ K : ℝ, p2Q_xi0 ℝ (exAE_y K) = exAE_d K := by
  refine ⟨fun F ↦ ?_, fun s ↦ ?_, fun K ↦ ?_⟩
  · ext n
    simp [p2D_taylor, p2R_taylor, div_eq_inv_mul]
  · obtain ⟨h, h0⟩ := p2Q_phi_sq (s := s) (Nat.cast_nonneg s)
    rw [isoFld_phi, ← Real.sqrt_sq h0, h]
    congr 1
    ring
  · simp [p2Q_xi0, exAE_d]
    ring

/-- (Appendix I, l.561; Section 5, l.430) the zero-field series `S(y) = 𝓕((1 - y)/4, y)` whose
transcendence appendix I studies is the series of the closed formula, and
`ψ_{3D}(y, 0) = log 2 + 3K - S(y)` for every `K ≥ 0`. -/
theorem p2I_zero_field_sum :
    (∀ y : ℝ, p2Q_S y = ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
      ((1 - y) / 4) ^ (n + 1)) ∧
    ∀ K : ℝ, 0 ≤ K → pressure (fun _ ↦ K) 0 = Real.log 2 + 3 * K - p2Q_S (exAE_y K) := by
  have key : ∀ y : ℝ, p2Q_S y = ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
      ((1 - y) / 4) ^ (n + 1) := by
    intro y
    have h := p2W_dict_calF.2.1 y ((1 - y) / 4)
    have h5 : p2K_calF (((1 - y) / 4 : ℝ) : ℂ) (y : ℂ) =
        ((∑' n : ℕ, aeval y (exAE_B (n + 1)) /
          ((n : ℝ) + 1) * ((1 - y) / 4) ^ (n + 1) : ℝ) : ℂ) := by
      rw [p2K_calF, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have h4 : aeval (y : ℂ) (exAE_B (n + 1)) = ((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) :=
        Polynomial.aeval_algebraMap_apply ℂ y (exAE_B (n + 1))
      rw [h4]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]
    rw [h5] at h
    exact Complex.ofReal_injective h
  refine ⟨key, fun K hK ↦ ?_⟩
  have h := (exAP_main_J53.2.1 K hK 0).tsum_eq
  rw [Real.cosh_zero, one_pow, div_one, mul_one, exAE_d] at h
  rw [key]
  linarith

end Ising3D
