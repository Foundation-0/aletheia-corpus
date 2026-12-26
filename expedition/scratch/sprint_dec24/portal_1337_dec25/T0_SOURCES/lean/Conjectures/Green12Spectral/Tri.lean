import Conjectures.Green12Spectral.Eig

/-!
# Operator-norm bookkeeping for the two-factor term

Matrices are plain functions; an operator-norm bound is stated through squared vector norms.
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

section op

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Vector form `‖Gψ‖ ≤ s‖ψ‖`. -/
def OpV (G : X → Y → ℝ) (s : ℝ) : Prop :=
  ∀ ψ : Y → ℝ, ∑ x, (∑ y, G x y * ψ y) ^ 2 ≤ s ^ 2 * ∑ y, ψ y ^ 2

/-- Transposed vector form `‖Gᵀφ‖ ≤ s‖φ‖`. -/
def OpT (G : X → Y → ℝ) (s : ℝ) : Prop :=
  ∀ φ : X → ℝ, ∑ y, (∑ x, G x y * φ x) ^ 2 ≤ s ^ 2 * ∑ x, φ x ^ 2

/-- The bilinear form of an operator-norm bound. -/
def OpB (G : X → Y → ℝ) (s : ℝ) : Prop :=
  ∀ (φ : X → ℝ) (ψ : Y → ℝ),
    (∑ x, ∑ y, φ x * G x y * ψ y) ^ 2 ≤ s ^ 2 * ((∑ x, φ x ^ 2) * ∑ y, ψ y ^ 2)

theorem OpB.opV {G : X → Y → ℝ} {s : ℝ} (h : OpB G s) : OpV G s := by
  intro ψ
  set u : X → ℝ := fun x => ∑ y, G x y * ψ y with hu
  have h1 := h u ψ
  have h2 : ∑ x, ∑ y, u x * G x y * ψ y = ∑ x, u x ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ∀ y, u x * G x y * ψ y = u x * (G x y * ψ y) := fun y => by ring
    simp_rw [this]
    rw [← Finset.mul_sum]; simp only [hu]; ring
  rw [h2] at h1
  set N := ∑ x, u x ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : N * N ≤ N * (s ^ 2 * ∑ y, ψ y ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

theorem OpB.opT {G : X → Y → ℝ} {s : ℝ} (h : OpB G s) : OpT G s := by
  intro φ
  set u : Y → ℝ := fun y => ∑ x, G x y * φ x with hu
  have h1 := h φ u
  have h2 : ∑ x, ∑ y, φ x * G x y * u y = ∑ y, u y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have : ∀ x, φ x * G x y * u y = u y * (G x y * φ x) := fun x => by ring
    simp_rw [this]
    rw [← Finset.mul_sum]; simp only [hu]; ring
  rw [h2] at h1
  set N := ∑ y, u y ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : N * N ≤ N * (s ^ 2 * ∑ x, φ x ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- Trilinear bound: `|∑ m(a,b) m(c,d) H(a,d) G(c,b)| ≤ h s ∑ m²`. -/
theorem tri_bound (m : X → Y → ℝ) (Hm : X → Y → ℝ) (G : X → Y → ℝ) (h s : ℝ) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hH : OpV Hm h) (hG : OpT G s) :
    |∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d * Hm a d * G c b| ≤
      h * s * ∑ a, ∑ b, m a b ^ 2 := by
  set P : Y → Y → ℝ := fun d b => ∑ c, m c d * G c b with hP
  set N : X → Y → ℝ := fun a b => ∑ d, Hm a d * P d b with hN
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d * Hm a d * G c b = ∑ a, ∑ b, m a b * N a b := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [hN, hP]
    rw [Finset.mul_sum]
    calc ∑ c, ∑ d, m a b * m c d * Hm a d * G c b
        = ∑ d, ∑ c, m a b * m c d * Hm a d * G c b := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        ring
  -- bounds on P and N
  have hPb : ∑ d, ∑ b, P d b ^ 2 ≤ s ^ 2 * ∑ c, ∑ d, m c d ^ 2 := by
    calc ∑ d, ∑ b, P d b ^ 2
        ≤ ∑ d, s ^ 2 * ∑ c, m c d ^ 2 := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have := hG (fun c => m c d)
          simpa [hP, mul_comm] using this
      _ = s ^ 2 * ∑ c, ∑ d, m c d ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hNb : ∑ a, ∑ b, N a b ^ 2 ≤ h ^ 2 * ∑ d, ∑ b, P d b ^ 2 := by
    calc ∑ a, ∑ b, N a b ^ 2 = ∑ b, ∑ a, N a b ^ 2 := Finset.sum_comm
      _ ≤ ∑ b, h ^ 2 * ∑ d, P d b ^ 2 := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          have := hH (fun d => P d b)
          simpa [hN] using this
      _ = h ^ 2 * ∑ d, ∑ b, P d b ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hCS : (∑ a, ∑ b, m a b * N a b) ^ 2 ≤
      (∑ a, ∑ b, m a b ^ 2) * ∑ a, ∑ b, N a b ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X × Y))
      (fun p => m p.1 p.2) (fun p => N p.1 p.2)
    simpa [Fintype.sum_prod_type] using this
  rw [e1]
  set Sm := ∑ a, ∑ b, m a b ^ 2 with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have h3 : (∑ a, ∑ b, m a b * N a b) ^ 2 ≤ (h * s * Sm) ^ 2 := by
    calc _ ≤ Sm * ∑ a, ∑ b, N a b ^ 2 := hCS
      _ ≤ Sm * (h ^ 2 * (s ^ 2 * Sm)) := by
          refine mul_le_mul_of_nonneg_left (hNb.trans ?_) hSm0
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
          exact hPb
      _ = (h * s * Sm) ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 (mul_nonneg (mul_nonneg hh hs) hSm0))

end op

end Green12Spectral
