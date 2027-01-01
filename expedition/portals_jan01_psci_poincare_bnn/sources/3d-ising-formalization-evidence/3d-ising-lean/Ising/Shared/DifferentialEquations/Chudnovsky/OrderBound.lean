import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: bounded orders on a finite-dimensional space

The nonzero elements `Σ_i λ_i f_i` with `natDegree λ_i ≤ d` have bounded order of vanishing.
-/

open Polynomial

namespace Ising3D

/-- The `ℚ`-subspace of power series divisible by `X^c`. -/
noncomputable def chudDvdSubmodule (c : ℕ) : Submodule ℚ (PowerSeries ℚ) where
  carrier := {g | (PowerSeries.X : PowerSeries ℚ) ^ c ∣ g}
  add_mem' := fun ha hb ↦ dvd_add ha hb
  zero_mem' := dvd_zero _
  smul_mem' := fun r g hg ↦ by
    rw [Set.mem_ofPred_eq] at hg ⊢
    rw [PowerSeries.smul_eq_C_mul]
    exact Dvd.dvd.mul_left hg _

/-- **Bounded orders (A9.6).** For `f : Fin n → ℚ⟦X⟧` and `d` there is `c1` such that no nonzero
combination `g = Σ_i λ_i f_i` with `natDegree λ_i ≤ d` is divisible by `X^(c1+1)`.
Proof: the set `V_d` of such `g` is a finite-dimensional `ℚ`-subspace of `ℚ⟦X⟧` (the image of
`(degreeLT ℚ (d+1))^n` under a linear map); `K_c := V_d ⊓ {g | X^c ∣ g}` is a decreasing chain
of subspaces with intersection `0`, hence `K_c = 0` for some `c` (ranks decrease), and
`c1 := c` works. -/
theorem chud_order_bound {n : ℕ} (f : Fin n → PowerSeries ℚ) (d : ℕ) :
    ∃ c1 : ℕ, ∀ l : Fin n → ℚ[X], (∀ i, (l i).natDegree ≤ d) → ∑ i, l i • f i ≠ 0 →
      ¬ (PowerSeries.X : PowerSeries ℚ) ^ (c1 + 1) ∣ ∑ i, l i • f i := by
  classical
  -- the linear map from coefficient vectors
  let Φ : (Fin n → Fin (d + 1) → ℚ) →ₗ[ℚ] PowerSeries ℚ :=
    ∑ i : Fin n, ∑ j : Fin (d + 1),
      ((LinearMap.proj j : (Fin (d + 1) → ℚ) →ₗ[ℚ] ℚ) ∘ₗ
        (LinearMap.proj i : (Fin n → Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin (d + 1) → ℚ))).smulRight
        ((X ^ (j : ℕ) : ℚ[X]) • f i)
  have hΦ : ∀ v, Φ v = ∑ i : Fin n, ∑ j : Fin (d + 1), v i j • ((X ^ (j : ℕ) : ℚ[X]) • f i) := by
    intro v
    simp [Φ, LinearMap.sum_apply]
  -- the antitone chain of subspaces
  let K : ℕ →o (Submodule ℚ (Fin n → Fin (d + 1) → ℚ))ᵒᵈ :=
    ⟨fun c ↦ OrderDual.toDual ((chudDvdSubmodule c).comap Φ), fun c c' hcc' ↦ by
      rw [OrderDual.toDual_le_toDual]
      intro v hv
      exact (pow_dvd_pow _ hcc').trans hv⟩
  obtain ⟨c, hc⟩ := IsArtinian.monotone_stabilizes K
  refine ⟨c, fun l hl hg hdvd ↦ hg ?_⟩
  -- the coefficient vector of `l`
  obtain ⟨v, hv⟩ : ∃ v : Fin n → Fin (d + 1) → ℚ,
      v = fun (i : Fin n) (j : Fin (d + 1)) ↦ (l i).coeff (j : ℕ) := ⟨_, rfl⟩
  have hlv : ∑ i, l i • f i = Φ v := by
    rw [hΦ, hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [(l i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hl i)), Finset.sum_smul]
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ (l i).coeff j • ((X ^ j : ℚ[X]) • f i)) (d + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_assoc]
  rw [hlv] at hdvd ⊢
  -- membership in every member of the chain
  have hmem : ∀ m, c ≤ m → (PowerSeries.X : PowerSeries ℚ) ^ m ∣ Φ v := by
    intro m hm
    have h1 : v ∈ (chudDvdSubmodule c).comap Φ :=
      (pow_dvd_pow _ (Nat.le_succ c)).trans hdvd
    have h3 : (chudDvdSubmodule c).comap Φ = (chudDvdSubmodule m).comap Φ := hc m hm
    rw [h3] at h1
    exact h1
  ext k
  have := hmem (max c (k + 1)) (le_max_left _ _)
  rw [PowerSeries.X_pow_dvd_iff] at this
  rw [this k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)), map_zero]

end Ising3D
