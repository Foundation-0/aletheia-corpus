import Ising.Shared.Foundations.Prelude

/-!
# Infrared bound, stage IR-A: the exponential kernel is positive semidefinite

Elementary proof that `(p, q) ↦ exp (β ⟨a_p, a_q⟩)` is a positive semidefinite kernel for
`β ≥ 0` (Hadamard powers of a Gram matrix by induction, then the exponential series), and the
resulting Cauchy–Schwarz inequality between two families of points. No matrices and no Schur
product theorem are used.

* `infra_gram_pow_psd`: `Σ_{p,q} c_p c_q ⟨a_p, a_q⟩^n ≥ 0`.
* `infra_exp_gram_psd`: `Σ_{p,q} c_p c_q exp (β ⟨a_p, a_q⟩) ≥ 0`.
* `infra_exp_kernel_cs`:
  `(Σ F_p G_q e^{β⟨a_p, b_q⟩})² ≤ (Σ F_p F_q e^{β⟨a_p, a_q⟩}) (Σ G_p G_q e^{β⟨b_p, b_q⟩})`.
-/

namespace Ising3D

/-- Hadamard powers of a Gram matrix are positive semidefinite:
`Σ_{p,q} c_p c_q ⟨a_p, a_q⟩^n ≥ 0` (induction on `n`, generalising the coefficients). -/
theorem infra_gram_pow_psd {ι κ : Type*} (s : Finset ι) (C : Finset κ) (a : ι → κ → ℝ)
    (n : ℕ) :
    ∀ c : ι → ℝ, 0 ≤ ∑ p ∈ s, ∑ q ∈ s, c p * c q * (∑ x ∈ C, a p x * a q x) ^ n := by
  induction n with
  | zero =>
    intro c
    have : ∑ p ∈ s, ∑ q ∈ s, c p * c q * (∑ x ∈ C, a p x * a q x) ^ 0 = (∑ p ∈ s, c p) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      simp
    rw [this]
    positivity
  | succ n ih =>
    intro c
    have : ∑ p ∈ s, ∑ q ∈ s, c p * c q * (∑ x ∈ C, a p x * a q x) ^ (n + 1) =
        ∑ x ∈ C, ∑ p ∈ s, ∑ q ∈ s, (c p * a p x) * (c q * a q x) *
          (∑ y ∈ C, a p y * a q y) ^ n := by
      calc _ = ∑ p ∈ s, ∑ q ∈ s, ∑ x ∈ C, (c p * a p x) * (c q * a q x) *
              (∑ y ∈ C, a p y * a q y) ^ n := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [pow_succ, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ p ∈ s, ∑ x ∈ C, ∑ q ∈ s, (c p * a p x) * (c q * a q x) *
              (∑ y ∈ C, a p y * a q y) ^ n :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [this]
    exact Finset.sum_nonneg fun x _ ↦ ih fun p ↦ c p * a p x

/-- The exponential kernel `exp (β ⟨a_p, a_q⟩)`, `β ≥ 0`, is positive semidefinite. -/
theorem infra_exp_gram_psd {ι κ : Type*} (s : Finset ι) (C : Finset κ) (a : ι → κ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (c : ι → ℝ) :
    0 ≤ ∑ p ∈ s, ∑ q ∈ s, c p * c q * Real.exp (β * ∑ x ∈ C, a p x * a q x) := by
  have hs : ∀ p q, HasSum
      (fun n : ℕ ↦ c p * c q * ((β * ∑ x ∈ C, a p x * a q x) ^ n / n.factorial))
      (c p * c q * Real.exp (β * ∑ x ∈ C, a p x * a q x)) := by
    intro p q
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β * ∑ x ∈ C, a p x * a q x)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  have htot := hasSum_sum fun p (_ : p ∈ s) ↦ hasSum_sum fun q (_ : q ∈ s) ↦ hs p q
  refine htot.nonneg fun n ↦ ?_
  have := infra_gram_pow_psd s C a n c
  calc (0 : ℝ) ≤ β ^ n / n.factorial *
        ∑ p ∈ s, ∑ q ∈ s, c p * c q * (∑ x ∈ C, a p x * a q x) ^ n :=
        mul_nonneg (by positivity) this
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_pow]
      ring

/-- **Cauchy–Schwarz for the exponential kernel** between two families of points `a`, `b`:
`(Σ_{p,q} F_p G_q e^{β⟨a_p, b_q⟩})² ≤ (Σ F_p F_q e^{β⟨a_p, a_q⟩}) (Σ G_p G_q e^{β⟨b_p, b_q⟩})`
for `β ≥ 0`. -/
theorem infra_exp_kernel_cs {ι κ : Type*} (s : Finset ι) (C : Finset κ) (a b : ι → κ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (F G : ι → ℝ) :
    (∑ p ∈ s, ∑ q ∈ s, F p * G q * Real.exp (β * ∑ x ∈ C, a p x * b q x)) ^ 2 ≤
      (∑ p ∈ s, ∑ q ∈ s, F p * F q * Real.exp (β * ∑ x ∈ C, a p x * a q x)) *
      (∑ p ∈ s, ∑ q ∈ s, G p * G q * Real.exp (β * ∑ x ∈ C, b p x * b q x)) := by
  set K : ι ⊕ ι → ι ⊕ ι → ℝ := fun p q ↦
    Real.exp (β * ∑ x ∈ C, Sum.elim a b p x * Sum.elim a b q x) with hK
  have hpsd : ∀ c : ι ⊕ ι → ℝ,
      0 ≤ ∑ p ∈ s.disjSum s, ∑ q ∈ s.disjSum s, c p * c q * K p q :=
    fun c ↦ infra_exp_gram_psd _ C (Sum.elim a b) hβ c
  have hsym : ∀ p q, K p q = K q p := fun p q ↦ by
    simp only [hK]
    congr 2
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hq : ∀ r : ℝ, 0 ≤ (∑ p ∈ s, ∑ q ∈ s, G p * G q * K (.inr p) (.inr q)) * (r * r) +
      (-2 * ∑ p ∈ s, ∑ q ∈ s, F p * G q * K (.inl p) (.inr q)) * r +
      ∑ p ∈ s, ∑ q ∈ s, F p * F q * K (.inl p) (.inl q) := by
    intro r
    have h := hpsd (Sum.elim F fun q ↦ -r * G q)
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h
    have e2 : ∑ p ∈ s, ∑ q ∈ s, F p * (-r * G q) * K (.inl p) (.inr q) =
        -r * ∑ p ∈ s, ∑ q ∈ s, F p * G q * K (.inl p) (.inr q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have e3 : ∑ p ∈ s, ∑ q ∈ s, -r * G p * F q * K (.inr p) (.inl q) =
        -r * ∑ p ∈ s, ∑ q ∈ s, F p * G q * K (.inl p) (.inr q) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hsym]; ring
    have e4 : ∑ p ∈ s, ∑ q ∈ s, -r * G p * (-r * G q) * K (.inr p) (.inr q) =
        r * r * ∑ p ∈ s, ∑ q ∈ s, G p * G q * K (.inr p) (.inr q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e2, e3, e4] at h
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  simp only [hK, Sum.elim_inl, Sum.elim_inr] at this
  nlinarith [this]

end Ising3D
