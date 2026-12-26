import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real spectral decompositions in elementary form

We extract from Mathlib's spectral theorem for real symmetric matrices an elementary statement:
an orthonormal family of eigenvectors given as plain functions, with all identities written as
finite sums.  We also prove Bessel-type inequalities and the Jensen-type bound
`∑ⱼ f(Q(vⱼ)) ≤ ∑ₖ f(γₖ nₖ)` for the convex function `f(t) = max(t,0)^5`.
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

section eig

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A real symmetric matrix has an orthonormal basis of eigenvectors, as plain functions. -/
theorem exists_eig (M : Ω → Ω → ℝ) (hM : ∀ a b, M a b = M b a) :
    ∃ (lam : Ω → ℝ) (w : Ω → Ω → ℝ),
      (∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0) ∧
      (∀ j a, ∑ b, M a b * w j b = lam j * w j a) := by
  let A : Matrix Ω Ω ℝ := Matrix.of M
  have hA : A.IsHermitian := by
    ext a b
    simp [A, Matrix.conjTranspose_apply, hM]
  refine ⟨fun j => hA.eigenvalues j, fun j a => hA.eigenvectorBasis j a, ?_, ?_⟩
  · intro j k
    have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [mul_comm]
  · intro j a
    have h := congrFun (hA.mulVec_eigenvectorBasis j) a
    simpa [A, Matrix.mulVec, dotProduct] using h

variable (w : Ω → Ω → ℝ) (horth : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
include horth

/-- Completeness of an orthonormal basis. -/
theorem eig_complete (a b : Ω) : ∑ j, w j a * w j b = if a = b then 1 else 0 := by
  let U : Matrix Ω Ω ℝ := Matrix.of w
  have h1 : U * U.transpose = 1 := by
    ext j k
    simp [U, Matrix.mul_apply, Matrix.one_apply, horth j k]
  have h2 : U.transpose * U = 1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 a) b
  simpa [U, Matrix.mul_apply, Matrix.one_apply] using this

/-- Parseval. -/
theorem eig_parseval (φ ψ : Ω → ℝ) :
    ∑ a, φ a * ψ a = ∑ j, (∑ a, w j a * φ a) * (∑ a, w j a * ψ a) := by
  have h1 : ∀ j, (∑ a, w j a * φ a) * (∑ a, w j a * ψ a) =
      ∑ a, ∑ b, φ a * ψ b * (w j a * w j b) := by
    intro j
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ j, ∑ b, φ a * ψ b * (w j a * w j b) = φ a * ψ a := by
    intro a
    rw [Finset.sum_comm]
    have : ∀ b, ∑ j, φ a * ψ b * (w j a * w j b) =
        φ a * ψ b * (if a = b then 1 else 0) := by
      intro b
      rw [← Finset.mul_sum, eig_complete w horth a b]
    simp_rw [this]
    simp
  simp_rw [h2]

end eig

section spec

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable (M : Ω → Ω → ℝ) (lam : Ω → ℝ) (w : Ω → Ω → ℝ)
  (horth : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
  (heig : ∀ j a, ∑ b, M a b * w j b = lam j * w j a)
include horth heig

/-- The spectral representation of the matrix. -/
theorem eig_rep (a b : Ω) : M a b = ∑ j, lam j * w j a * w j b := by
  have h1 : ∀ j, lam j * w j a * w j b = ∑ c, M a c * (w j c * w j b) := by
    intro j
    rw [show lam j * w j a = ∑ c, M a c * w j c from (heig j a).symm, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c, ∑ j, M a c * (w j c * w j b) = M a c * (if c = b then 1 else 0) := by
    intro c
    rw [← Finset.mul_sum, eig_complete w horth c b]
  simp_rw [h2]
  simp

/-- Quadratic forms in the eigenbasis. -/
theorem eig_quad (φ : Ω → ℝ) :
    ∑ a, ∑ b, φ a * M a b * φ b = ∑ j, lam j * (∑ a, w j a * φ a) ^ 2 := by
  have h1 : ∀ a b, φ a * M a b * φ b =
      ∑ j, lam j * (w j a * φ a) * (w j b * φ b) := by
    intro a b
    rw [eig_rep M lam w horth heig a b, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [h1]
  calc ∑ a, ∑ b, ∑ j, lam j * (w j a * φ a) * (w j b * φ b)
      = ∑ a, ∑ j, ∑ b, lam j * (w j a * φ a) * (w j b * φ b) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ j, ∑ a, ∑ b, lam j * (w j a * φ a) * (w j b * φ b) := Finset.sum_comm
    _ = ∑ j, lam j * (∑ a, w j a * φ a) ^ 2 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)

/-- Powers of the matrix. -/
theorem eig_pow (hM : ∀ a b, M a b = M b a) (k : ℕ) (a b : Ω) :
    ((Matrix.of M) ^ k) a b = ∑ j, lam j ^ k * w j a * w j b := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, one_mul]
    rw [eig_complete w horth a b]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have h1 : ∀ c, (∑ j, lam j ^ k * w j a * w j c) * (Matrix.of M) c b =
        ∑ j, lam j ^ k * w j a * (w j c * M b c) := by
      intro c
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by simp [Matrix.of_apply, hM c b]; ring)
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    calc ∑ c, lam j ^ k * w j a * (w j c * M b c)
        = lam j ^ k * w j a * (∑ c, M b c * w j c) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by ring)
      _ = lam j ^ (k + 1) * w j a * w j b := by rw [heig j b]; ring

end spec

section bessel

variable {Ω κ : Type*} [Fintype Ω]

/-- Bessel's inequality for pairwise orthogonal vectors with prescribed squared norms. -/
theorem bessel_orth (s : Finset κ) (u : κ → Ω → ℝ) (n : κ → ℝ) (hn : ∀ k ∈ s, 0 < n k)
    (horth : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ∑ a, u k a * u l a = 0)
    (hnorm : ∀ k ∈ s, ∑ a, u k a * u k a = n k) (φ : Ω → ℝ) :
    ∑ k ∈ s, (∑ a, u k a * φ a) ^ 2 / n k ≤ ∑ a, φ a * φ a := by
  classical
  set c : κ → ℝ := fun k => (∑ a, u k a * φ a) / n k with hc
  have hnn : ∀ k ∈ s, n k ≠ 0 := fun k hk => (hn k hk).ne'
  have h0 : 0 ≤ ∑ a, (φ a - ∑ k ∈ s, c k * u k a) ^ 2 :=
    Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have e1 : ∑ a, (φ a - ∑ k ∈ s, c k * u k a) ^ 2 =
      ∑ a, φ a * φ a - 2 * ∑ k ∈ s, c k * (∑ a, u k a * φ a)
        + ∑ k ∈ s, ∑ l ∈ s, c k * c l * ∑ a, u k a * u l a := by
    have : ∀ a, (φ a - ∑ k ∈ s, c k * u k a) ^ 2 =
        φ a * φ a - 2 * ∑ k ∈ s, c k * (u k a * φ a)
          + ∑ k ∈ s, ∑ l ∈ s, c k * c l * (u k a * u l a) := by
      intro a
      have hU : (∑ k ∈ s, c k * u k a) ^ 2 =
          ∑ k ∈ s, ∑ l ∈ s, c k * c l * (u k a * u l a) := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
      have h2 : φ a * ∑ k ∈ s, c k * u k a = ∑ k ∈ s, c k * (u k a * φ a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      calc (φ a - ∑ k ∈ s, c k * u k a) ^ 2
          = φ a * φ a - 2 * (φ a * ∑ k ∈ s, c k * u k a) + (∑ k ∈ s, c k * u k a) ^ 2 := by
            ring
        _ = _ := by rw [h2, hU]
    have eA : ∑ a, ∑ k ∈ s, c k * (u k a * φ a) = ∑ k ∈ s, c k * (∑ a, u k a * φ a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
    have eB : ∑ a, ∑ k ∈ s, ∑ l ∈ s, c k * c l * (u k a * u l a) =
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * ∑ a, u k a * u l a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun l _ => by rw [Finset.mul_sum])
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eA, eB]
  have e2 : ∑ k ∈ s, ∑ l ∈ s, c k * c l * ∑ a, u k a * u l a =
      ∑ k ∈ s, c k ^ 2 * n k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.sum_eq_single k]
    · rw [hnorm k hk]; ring
    · intro l hl hlk
      rw [horth k hk l hl (Ne.symm hlk)]; ring
    · intro h; exact absurd hk h
  have e3 : ∀ k ∈ s, c k * (∑ a, u k a * φ a) = (∑ a, u k a * φ a) ^ 2 / n k := by
    intro k _; simp only [hc]; ring
  have e4 : ∀ k ∈ s, c k ^ 2 * n k = (∑ a, u k a * φ a) ^ 2 / n k := by
    intro k hk
    simp only [hc]
    field_simp [hnn k hk]
  rw [e1, e2, Finset.sum_congr rfl e3, Finset.sum_congr rfl e4] at h0
  linarith

/-- Jensen-type bound for the convex function `t ↦ max(t,0)^5` against a sub-probability. -/
theorem pow5_jensen (s : Finset κ) (θ α : κ → ℝ) (hθ : ∀ k ∈ s, 0 ≤ θ k)
    (hsum : ∑ k ∈ s, θ k ≤ 1) :
    (max (∑ k ∈ s, θ k * α k) 0) ^ 5 ≤ ∑ k ∈ s, θ k * (max (α k) 0) ^ 5 := by
  set β : κ → ℝ := fun k => max (α k) 0 with hβ
  have hβ0 : ∀ k, 0 ≤ β k := fun k => le_max_right _ _
  set m := ∑ k ∈ s, θ k * β k with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun k hk => mul_nonneg (hθ k hk) (hβ0 k))
  have h1 : max (∑ k ∈ s, θ k * α k) 0 ≤ m := by
    refine max_le ?_ hm0
    exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (le_max_left _ _) (hθ k hk))
  have h2 : (max (∑ k ∈ s, θ k * α k) 0) ^ 5 ≤ m ^ 5 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 5
  refine h2.trans ?_
  set Θ := ∑ k ∈ s, θ k with hΘ
  have hΘ0 : 0 ≤ Θ := Finset.sum_nonneg hθ
  have hR : 0 ≤ ∑ k ∈ s, θ k * β k ^ 5 :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (hθ k hk) (pow_nonneg (hβ0 k) 5))
  rcases hΘ0.eq_or_lt with h0 | hpos
  · have hz : ∀ k ∈ s, θ k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hθ).mp h0.symm
    have : m = 0 := Finset.sum_eq_zero (fun k hk => by rw [hz k hk]; ring)
    rw [this]; simpa using hR
  · have hw : ∀ k ∈ s, 0 ≤ θ k / Θ := fun k hk => div_nonneg (hθ k hk) hΘ0
    have hw1 : ∑ k ∈ s, θ k / Θ = 1 := by
      rw [← Finset.sum_div]; exact div_self hpos.ne'
    have := Real.pow_arith_mean_le_arith_mean_pow s (fun k => θ k / Θ) β hw hw1
      (fun k _ => hβ0 k) 5
    have hmΘ : m = Θ * ∑ k ∈ s, θ k / Θ * β k := by
      rw [hm, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by field_simp)
    have hRΘ : Θ * ∑ k ∈ s, θ k / Θ * β k ^ 5 = ∑ k ∈ s, θ k * β k ^ 5 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by field_simp)
    have h3 : m ^ 5 ≤ Θ ^ 5 * ∑ k ∈ s, θ k / Θ * β k ^ 5 := by
      rw [hmΘ, mul_pow]
      exact mul_le_mul_of_nonneg_left this (pow_nonneg hΘ0 5)
    have h4 : Θ ^ 5 * ∑ k ∈ s, θ k / Θ * β k ^ 5 = Θ ^ 4 * ∑ k ∈ s, θ k * β k ^ 5 := by
      rw [← hRΘ]; ring
    have h5 : Θ ^ 4 ≤ 1 := pow_le_one₀ hΘ0 hsum
    calc m ^ 5 ≤ Θ ^ 4 * ∑ k ∈ s, θ k * β k ^ 5 := h4 ▸ h3
      _ ≤ 1 * ∑ k ∈ s, θ k * β k ^ 5 := mul_le_mul_of_nonneg_right h5 hR
      _ = _ := one_mul _

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Key trace-type inequality: for a quadratic form `Q = ∑ₖ γₖ ⟨uₖ,·⟩²` built on orthogonal
vectors of squared norm `nₖ`, and any orthonormal family `vⱼ`,
`∑ⱼ max(Q vⱼ,0)^5 ≤ ∑ₖ max(γₖ nₖ,0)^5`. -/
theorem sum_f_le (s : Finset κ) (u : κ → Ω → ℝ) (n γ : κ → ℝ) (hn : ∀ k ∈ s, 0 < n k)
    (horth : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ∑ a, u k a * u l a = 0)
    (hnorm : ∀ k ∈ s, ∑ a, u k a * u k a = n k)
    (v : J → Ω → ℝ) (hv : ∀ j l, ∑ a, v j a * v l a = if j = l then 1 else 0)
    (Q : (Ω → ℝ) → ℝ) (hQ : ∀ φ, Q φ = ∑ k ∈ s, γ k * (∑ a, u k a * φ a) ^ 2) :
    ∑ j, (max (Q (v j)) 0) ^ 5 ≤ ∑ k ∈ s, (max (γ k * n k) 0) ^ 5 := by
  classical
  set θ : J → κ → ℝ := fun j k => (∑ a, u k a * v j a) ^ 2 / n k with hθ
  have hθ0 : ∀ j, ∀ k ∈ s, 0 ≤ θ j k := fun j k hk =>
    div_nonneg (sq_nonneg _) (hn k hk).le
  have hθsum : ∀ j, ∑ k ∈ s, θ j k ≤ 1 := by
    intro j
    have := bessel_orth s u n hn horth hnorm (v j)
    have h1 : ∑ a, v j a * v j a = 1 := by rw [hv j j]; simp
    linarith
  have hQv : ∀ j, Q (v j) = ∑ k ∈ s, θ j k * (γ k * n k) := by
    intro j
    rw [hQ]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [hθ]
    field_simp [(hn k hk).ne']
  have h1 : ∀ j, (max (Q (v j)) 0) ^ 5 ≤ ∑ k ∈ s, θ j k * (max (γ k * n k) 0) ^ 5 := by
    intro j
    rw [hQv j]
    exact pow5_jensen s (θ j) (fun k => γ k * n k) (hθ0 j) (hθsum j)
  calc ∑ j, (max (Q (v j)) 0) ^ 5 ≤ ∑ j, ∑ k ∈ s, θ j k * (max (γ k * n k) 0) ^ 5 :=
        Finset.sum_le_sum (fun j _ => h1 j)
    _ = ∑ k ∈ s, (∑ j, θ j k) * (max (γ k * n k) 0) ^ 5 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])
    _ ≤ ∑ k ∈ s, 1 * (max (γ k * n k) 0) ^ 5 := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_max_right _ _) 5)
        have := bessel_orth (Finset.univ : Finset J) v (fun _ => 1) (fun _ _ => one_pos)
          (fun j _ l _ hjl => by rw [hv j l]; simp [hjl])
          (fun j _ => by rw [hv j j]; simp) (u k)
        have h2 : ∑ j, (∑ a, v j a * u k a) ^ 2 / 1 = n k * ∑ j, θ j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [hθ]
          have : ∑ a, u k a * v j a = ∑ a, v j a * u k a :=
            Finset.sum_congr rfl (fun a _ => mul_comm _ _)
          rw [this]
          field_simp [(hn k hk).ne']
        rw [h2, hnorm k hk] at this
        have hnk := hn k hk
        have : ∑ j, θ j k ≤ 1 := by
          by_contra hcon
          rw [not_le] at hcon
          have := mul_lt_mul_of_pos_left hcon hnk
          linarith
        exact this
    _ = _ := by simp

end bessel

end Green12Spectral
