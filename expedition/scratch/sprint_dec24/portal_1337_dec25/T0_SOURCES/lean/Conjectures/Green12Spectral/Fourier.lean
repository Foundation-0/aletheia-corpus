import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Operator norm of a convolution-type kernel from Fourier coefficients

For a finite abelian group `G` of order `N` and `g : G → ℝ`, the bilinear form
`∑ₓ ∑ᵧ φ(x) g(x+y) ψ(y)` is bounded by `N · max_χ |ĝ(χ)| · ‖φ‖ ‖ψ‖`, where
`ĝ(χ) = N⁻¹ ∑ₜ g(t) conj χ(t)`.
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Fourier coefficient with the uniform probability measure. -/
noncomputable def fhat (g : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  (1 / (Fintype.card G : ℂ)) * ∑ t, (g t : ℂ) * (starRingEnd ℂ) (χ t)

theorem char_orth (x x' : G) :
    ∑ χ : AddChar G ℂ, χ x * (starRingEnd ℂ) (χ x') =
      if x = x' then (Fintype.card G : ℂ) else 0 := by
  have : ∀ χ : AddChar G ℂ, χ x * (starRingEnd ℂ) (χ x') = χ (x + -x') := by
    intro χ
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [this]
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : x = x'
  · simp [h]
  · have : x + -x' ≠ 0 := fun h' => h (add_neg_eq_zero.mp h')
    simp [this, h]

theorem inversion (g : G → ℝ) (t : G) : (g t : ℂ) = ∑ χ : AddChar G ℂ, fhat g χ * χ t := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    have : Nonempty G := ⟨t⟩
    exact_mod_cast Fintype.card_ne_zero
  unfold fhat
  have h1 : ∀ χ : AddChar G ℂ, (1 / (Fintype.card G : ℂ)) * (∑ u, (g u : ℂ) * (starRingEnd ℂ) (χ u)) * χ t
      = (1 / (Fintype.card G : ℂ)) * ∑ u, (g u : ℂ) * (χ t * (starRingEnd ℂ) (χ u)) := by
    intro χ
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun u _ => by ring)
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ u, ∑ χ : AddChar G ℂ, (g u : ℂ) * (χ t * (starRingEnd ℂ) (χ u)) =
      (g u : ℂ) * (if t = u then (Fintype.card G : ℂ) else 0) := by
    intro u
    rw [← Finset.mul_sum, char_orth]
  simp_rw [h2]
  rw [Finset.sum_eq_single t]
  · simp; field_simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

theorem parseval (φ : G → ℝ) :
    ∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ ^ 2 = Fintype.card G * ∑ x, φ x ^ 2 := by
  have h1 : ∀ χ : AddChar G ℂ, (((‖∑ x, (φ x : ℂ) * χ x‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x, ∑ x', (φ x : ℂ) * φ x' * (χ x * (starRingEnd ℂ) (χ x')) := by
    intro χ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have h2 : (((∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ ^ 2 : ℝ)) : ℂ) =
      ((Fintype.card G * ∑ x, φ x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [h1]
    have h3 : ∀ x x' : G, ∑ χ : AddChar G ℂ, (φ x : ℂ) * φ x' * (χ x * (starRingEnd ℂ) (χ x')) =
        (φ x : ℂ) * φ x' * (if x = x' then (Fintype.card G : ℂ) else 0) := by
      intro x x'
      rw [← Finset.mul_sum, char_orth]
    calc ∑ χ : AddChar G ℂ, ∑ x, ∑ x', (φ x : ℂ) * φ x' * (χ x * (starRingEnd ℂ) (χ x'))
        = ∑ x, ∑ χ : AddChar G ℂ, ∑ x', (φ x : ℂ) * φ x' * (χ x * (starRingEnd ℂ) (χ x')) :=
          Finset.sum_comm
      _ = ∑ x, ∑ x', ∑ χ : AddChar G ℂ, (φ x : ℂ) * φ x' * (χ x * (starRingEnd ℂ) (χ x')) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ x, ∑ x', (φ x : ℂ) * φ x' * (if x = x' then (Fintype.card G : ℂ) else 0) := by
          simp_rw [h3]
      _ = _ := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single x]
          · simp; ring
          · intro x' _ hx'; simp [Ne.symm hx']
          · simp
  exact_mod_cast h2

theorem bilin_identity (g : G → ℝ) (φ ψ : G → ℝ) :
    ((∑ x, ∑ y, φ x * g (x + y) * ψ y : ℝ) : ℂ) =
      ∑ χ : AddChar G ℂ, fhat g χ * (∑ x, (φ x : ℂ) * χ x) * (∑ y, (ψ y : ℂ) * χ y) := by
  push_cast
  have h1 : ∀ x y, (φ x : ℂ) * (g (x + y) : ℂ) * (ψ y : ℂ) =
      ∑ χ : AddChar G ℂ, fhat g χ * ((φ x : ℂ) * χ x) * ((ψ y : ℂ) * χ y) := by
    intro x y
    rw [inversion g (x + y), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [AddChar.map_add_eq_mul]; ring
  simp_rw [h1]
  have h2 : ∀ χ : AddChar G ℂ, fhat g χ * (∑ x, (φ x : ℂ) * χ x) * (∑ y, (ψ y : ℂ) * χ y) =
      ∑ x, ∑ y, fhat g χ * ((φ x : ℂ) * χ x) * ((ψ y : ℂ) * χ y) := by
    intro χ
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  simp_rw [h2]
  calc ∑ x, ∑ y, ∑ χ : AddChar G ℂ, fhat g χ * ((φ x : ℂ) * χ x) * ((ψ y : ℂ) * χ y)
      = ∑ x, ∑ χ : AddChar G ℂ, ∑ y, fhat g χ * ((φ x : ℂ) * χ x) * ((ψ y : ℂ) * χ y) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

omit [DecidableEq G] in
theorem fhat_zero (g : G → ℝ) (h0 : ∑ t, g t = 0) : fhat g 0 = 0 := by
  unfold fhat
  have : ∑ t, (g t : ℂ) * (starRingEnd ℂ) ((0 : AddChar G ℂ) t) = 0 := by
    simp only [AddChar.zero_apply, map_one, mul_one]
    exact_mod_cast h0
  rw [this, mul_zero]

theorem fourier_bilin (g : G → ℝ) (s : ℝ) (hs : 0 ≤ s) (h0 : ∑ t, g t = 0)
    (hχ : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖fhat g χ‖ ≤ s) (φ ψ : G → ℝ) :
    (∑ x, ∑ y, φ x * g (x + y) * ψ y) ^ 2 ≤
      (s * Fintype.card G) ^ 2 * ((∑ x, φ x ^ 2) * ∑ y, ψ y ^ 2) := by
  have hall : ∀ χ : AddChar G ℂ, ‖fhat g χ‖ ≤ s := by
    intro χ
    by_cases h : χ = 0
    · rw [h, fhat_zero g h0]; simpa using hs
    · exact hχ χ h
  set B := ∑ x, ∑ y, φ x * g (x + y) * ψ y with hB
  have h1 : |B| ≤ s * ∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖ := by
    have := bilin_identity g φ ψ
    have h2 : ‖((B : ℝ) : ℂ)‖ = |B| := by simp
    rw [← h2, this]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun χ _ => ?_)
    rw [norm_mul, norm_mul]
    calc ‖fhat g χ‖ * ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖
        ≤ s * ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖ := by
          gcongr
          exact hall χ
      _ = _ := by ring
  have h3 : (∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖) ^ 2 ≤
      (∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ ^ 2) *
        ∑ χ : AddChar G ℂ, ‖∑ y, (ψ y : ℂ) * χ y‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [parseval φ, parseval ψ] at h3
  have h4 : B ^ 2 = |B| ^ 2 := (sq_abs B).symm
  have h5 : 0 ≤ ∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖ :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc B ^ 2 = |B| ^ 2 := h4
    _ ≤ (s * ∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = s ^ 2 * (∑ χ : AddChar G ℂ, ‖∑ x, (φ x : ℂ) * χ x‖ * ‖∑ y, (ψ y : ℂ) * χ y‖) ^ 2 := by
        ring
    _ ≤ s ^ 2 * ((Fintype.card G * ∑ x, φ x ^ 2) * (Fintype.card G * ∑ y, ψ y ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring

end Green12Spectral
