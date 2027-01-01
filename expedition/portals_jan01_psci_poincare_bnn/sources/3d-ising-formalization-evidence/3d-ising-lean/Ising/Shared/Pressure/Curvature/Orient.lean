import Ising.Shared.Pressure.Curvature.Lattice

/-!
# θ-curvature: the variance floor of the even-subgraph ensemble

On a lattice region `Λ` (unit steps `e d`, parity character `χ`), let `I` be a set of lower
corners whose unit cubes lie in `Λ`. In the even-subgraph ensemble with activities
`q_d = e^{θ_d}` (`θ < 0`) and the statistic `a · n` (`n_d` = half the number of bonds of
direction `d`):

* `curvTheta_class_var`: for a parity class `J ⊆ I` the plaquettes `p_x(i, j)`, `x ∈ J`, are
  disjoint cycles, and conditional variance with the plaquette bound gives
  `Var(a · n) ≥ |J| κ Q² / 8`;
* `curvTheta_orient`: adding the two parity classes, `Var(a · n) ≥ |I| Q³ (a_i + a_j)² / 64`;
* `curvTheta_lattice_var`: averaging over the three orientations and using
  `Σ_{i<j} (a_i + a_j)² = |a|² + (Σ a)² ≥ |a|²`, `Var(a · n) ≥ |I| Q³ |a|² / 192`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {e : Fin 3 → G}
  (he0 : ∀ a, e a ≠ 0) (he2 : ∀ a b, a ≠ b → e a + e b ≠ 0) (heinj : Function.Injective e)
  (χ : G →+ ZMod 2) (hχ : ∀ d, χ (e d) = 1)

include he0 he2 heinj hχ in
/-- **One parity class.** If the corners `J` have their unit cubes in `Λ` and the same parity,
then `Var(a · n) ≥ |J| κ Q² / 8`, `κ = (a_i + a_j)² q_i q_j / (1 + q_i q_j)²`. -/
theorem curvTheta_class_var {Λ J : Finset G}
    (hJ : ∀ x ∈ J, ∀ S : Finset (Fin 3), x + ∑ d ∈ S, e d ∈ Λ)
    (hcol : ∀ x ∈ J, ∀ y ∈ J, χ x = χ y) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (θ a : Fin 3 → ℝ) (hθ : ∀ d, θ d < 0) :
    J.card * ((a i + a j) ^ 2 * Real.exp (θ i + θ j) / (1 + Real.exp (θ i + θ j)) ^ 2 *
        curvTheta_Q θ ^ 2 / 8) ≤
      curvTheta_var (curvTheta_even e Λ) (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2) := by
  have hcv := curvTheta_condVar (curvTheta_even_closed Λ) ⟨∅, curvTheta_empty_mem Λ⟩ J
    (fun x ↦ curvTheta_plaq e x i j)
    (fun x hx ↦ by
      obtain ⟨c0, c1, c2, -⟩ := curvTheta_corners (hJ x hx)
      exact curvTheta_plaq_mem he0 hij c0 (c1 i) (c1 j) (c2 i j hij))
    (fun x hx y hy hxy ↦ curvTheta_plaq_disjoint χ hχ hxy (hcol x hx y hy) hij)
    (fun x ↦ (x, i)) (fun x _ ↦ by simp [curvTheta_plaq])
    (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2)
  rw [curvTheta_avg_sum] at hcv
  have hsum := Finset.sum_le_sum fun x (hx : x ∈ J) ↦
    curvTheta_plaq_avg he0 he2 heinj (hJ x hx) hij hik hjk θ a hθ
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

include he0 he2 heinj hχ in
/-- **One orientation.** If the corners `I` have their unit cubes in `Λ`, then
`Var(a · n) ≥ |I| Q³ (a_i + a_j)² / 64`. -/
theorem curvTheta_orient {Λ I : Finset G}
    (hI : ∀ x ∈ I, ∀ S : Finset (Fin 3), x + ∑ d ∈ S, e d ∈ Λ) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (θ a : Fin 3 → ℝ) (hθ : ∀ d, θ d < 0) :
    I.card * (curvTheta_Q θ ^ 3 * (a i + a j) ^ 2) / 64 ≤
      curvTheta_var (curvTheta_even e Λ) (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2) := by
  set κ := (a i + a j) ^ 2 * Real.exp (θ i + θ j) / (1 + Real.exp (θ i + θ j)) ^ 2 with hκ
  have h0 := curvTheta_class_var he0 he2 heinj χ hχ (J := I.filter (fun x ↦ χ x = 0))
    (fun x hx ↦ hI x (Finset.mem_filter.1 hx).1)
    (fun x hx y hy ↦ by rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2])
    hij hik hjk θ a hθ
  have h1 := curvTheta_class_var he0 he2 heinj χ hχ (J := I.filter (fun x ↦ ¬χ x = 0))
    (fun x hx ↦ hI x (Finset.mem_filter.1 hx).1)
    (fun x hx y hy ↦ curvTheta_zmod_two_eq (Finset.mem_filter.1 hx).2
      (Finset.mem_filter.1 hy).2)
    hij hik hjk θ a hθ
  have hcard : ((I.filter (fun x ↦ χ x = 0)).card : ℝ) +
      ((I.filter (fun x ↦ ¬χ x = 0)).card : ℝ) = I.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun x ↦ χ x = 0)
  have hk := curvTheta_kappa_ge hij hik hjk θ a hθ
  have hQ : 0 < curvTheta_Q θ := Finset.prod_pos fun d _ ↦ Real.exp_pos _
  have hK : (a i + a j) ^ 2 * curvTheta_Q θ ^ 3 / 32 ≤ κ * curvTheta_Q θ ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_right hk (sq_nonneg (curvTheta_Q θ))
    have e1 : (a i + a j) ^ 2 * curvTheta_Q θ ^ 3 / 32 =
        (a i + a j) ^ 2 * curvTheta_Q θ / 4 * curvTheta_Q θ ^ 2 / 8 := by ring
    rw [e1]
    linarith
  have hn : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hK hn
  have e2 : (I.card : ℝ) * (curvTheta_Q θ ^ 3 * (a i + a j) ^ 2) / 64 =
      (I.card : ℝ) * ((a i + a j) ^ 2 * curvTheta_Q θ ^ 3 / 32) / 2 := by ring
  rw [e2]
  rw [← hcard] at h2 ⊢
  nlinarith

include he0 he2 heinj hχ in
/-- **Variance floor.** If the corners `I` have their unit cubes in `Λ`, then
`Var(a · n) ≥ |I| Q³ |a|² / 192` in the even-subgraph ensemble of `Λ` at `θ < 0`. -/
theorem curvTheta_lattice_var {Λ I : Finset G}
    (hI : ∀ x ∈ I, ∀ S : Finset (Fin 3), x + ∑ d ∈ S, e d ∈ Λ) (θ a : Fin 3 → ℝ)
    (hθ : ∀ d, θ d < 0) :
    I.card * (curvTheta_Q θ ^ 3 * ∑ d, a d ^ 2) / 192 ≤
      curvTheta_var (curvTheta_even e Λ) (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2) := by
  have h01 := curvTheta_orient he0 he2 heinj χ hχ hI (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide) θ a hθ
  have h02 := curvTheta_orient he0 he2 heinj χ hχ hI (i := 0) (j := 2) (k := 1) (by decide)
    (by decide) (by decide) θ a hθ
  have h12 := curvTheta_orient he0 he2 heinj χ hχ hI (i := 1) (j := 2) (k := 0) (by decide)
    (by decide) (by decide) θ a hθ
  rw [Fin.sum_univ_three]
  have hQ : 0 ≤ curvTheta_Q θ ^ 3 := pow_nonneg (Finset.prod_nonneg fun d _ ↦
    (Real.exp_pos _).le) 3
  have hn : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have key : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≤
      (a 0 + a 1) ^ 2 + (a 0 + a 2) ^ 2 + (a 1 + a 2) ^ 2 := by
    nlinarith [sq_nonneg (a 0 + a 1 + a 2)]
  have h := mul_le_mul_of_nonneg_left key (mul_nonneg hn hQ)
  nlinarith

end

end Ising3D
