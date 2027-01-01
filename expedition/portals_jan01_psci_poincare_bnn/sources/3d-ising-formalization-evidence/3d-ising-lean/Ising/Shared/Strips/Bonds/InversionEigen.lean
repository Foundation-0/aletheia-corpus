import Ising.Shared.Strips.Bonds.InversionConv

/-!
# The inversion relation for the eigenvalue of a per-bond strip

Let `σ` be the inversion `q ↦ 1/q`, `w ↦ -w` (`bondInvHom`), `Ω` a cross-section and `𝔅` a set
of bonds of `Ω`. The kernel is `T = A(w) D_q` with `A(w)` the convolution by `τ` and
`D_q = diag(q^{|S|/2})`. Applying `σ` to the eigen-equation `λ ξ = A(w) D_q ξ` gives
`σλ · σξ = A(-w) ζ` with `ζ_S = q^{-|S|/2} σ(ξ_S)` (`bondInvXi`), and applying `A(w)`, the
convolution inverse `A(w) A(-w) = ∏_b (1 - w_b²)` gives `∏_b (1 - w_b²) ζ = σλ · T ζ`. So
`(∏_b (1 - w_b²) / σλ, ζ)` is a formal eigenpair on the branch of the empty state, and by
uniqueness

`λ · σ(λ) = ∏_{b ∈ 𝔅} (1 - w_b²)` (`bondLam_mul_bondInvHom_bondLam`).
-/

open Finset

namespace Ising3D

/-- The transformed eigenvector `ζ_S = q^{-|S|/2} σ(ξ_S)`. -/
noncomputable def bondInvXi (Ω : Finset Site) (𝔅 : Finset Bond) (S : Finset Site) :
    BondSeries :=
  MvPowerSeries.C ((RatFunc.X : RatFunc ℚ)⁻¹ ^ (S.card / 2)) * bondInvHom (bondXi Ω 𝔅 S)

/-- The eigen-equation as a convolution: `λ ξ = A_1 (D_q ξ)` on the even states. -/
theorem bondLam_mul_bondXi_eq_bondInvConv {Ω : Finset Site} {𝔅 : Finset Bond}
    (h𝔅 : 𝔅 ⊆ bonds Ω) {S' : Finset Site} (hS' : S' ∈ evenStates Ω) :
    bondLam Ω 𝔅 * bondXi Ω 𝔅 S' =
      bondInvConv 1 𝔅 (fun S ↦ MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) *
        bondXi Ω 𝔅 S) S' := by
  rw [(isBondEigenpair_bond Ω 𝔅).eigen S' hS', ← sum_bondSource_symmDiff_mul h𝔅 _ hS']
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bondKernel, mul_assoc]

/-- The image of the eigen-equation under the inversion: `A_{-1} ζ = σλ · σξ` on the even
states. -/
theorem bondInvConv_neg_one_bondInvXi {Ω : Finset Site} {𝔅 : Finset Bond}
    (h𝔅 : 𝔅 ⊆ bonds Ω) {S' : Finset Site} (hS' : S' ∈ evenStates Ω) :
    bondInvConv (-1) 𝔅 (bondInvXi Ω 𝔅) S' =
      bondInvHom (bondLam Ω 𝔅) * bondInvHom (bondXi Ω 𝔅 S') := by
  rw [← map_mul, bondLam_mul_bondXi_eq_bondInvConv h𝔅 hS']
  simp only [bondInvConv, map_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [map_mul, map_mul, map_mul, map_pow, map_one, one_pow, one_mul, bondInvHom_bondMonomial,
    bondInvHom_C, map_pow, inversionRat_X, bondInvXi]

/-- `∏_b (1 - w_b²) ζ = σλ · T ζ` on the even states. -/
theorem prod_mul_bondInvXi {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {S' : Finset Site} (hS' : S' ∈ evenStates Ω) :
    (∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) * bondInvXi Ω 𝔅 S' =
      bondInvHom (bondLam Ω 𝔅) * ∑ S ∈ evenStates Ω, bondKernel 𝔅 S' S * bondInvXi Ω 𝔅 S := by
  rw [← bondInvConv_one_bondInvConv_neg_one,
    bondInvConv_congr h𝔅 1 (fun S hS ↦ bondInvConv_neg_one_bondInvXi h𝔅 hS) hS',
    bondInvConv_mul_left, ← sum_bondSource_symmDiff_mul h𝔅 _ hS']
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bondKernel, bondInvXi, mul_assoc, ← mul_assoc (MvPowerSeries.C _) (MvPowerSeries.C _),
    ← map_mul, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow, map_one, one_mul]

/-- `σλ = 1 + O(w)`. -/
theorem constantCoeff_bondInvHom_bondLam (Ω : Finset Site) (𝔅 : Finset Bond) :
    MvPowerSeries.constantCoeff (bondInvHom (bondLam Ω 𝔅)) = 1 := by
  rw [constantCoeff_bondInvHom, constantCoeff_bondLam, map_one]

/-- `∏_b (1 - w_b²) = 1 + O(w)`. -/
theorem constantCoeff_prod_one_sub_X_sq (𝔅 : Finset Bond) :
    MvPowerSeries.constantCoeff
      (∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2 : BondSeries)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun b _ ↦ by simp

/-- The transformed pair `(∏_b (1 - w_b²) / σλ, ζ)` is a formal eigenpair of the strip. -/
theorem isBondEigenpair_bondInvXi {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) :
    IsBondEigenpair Ω 𝔅
      ((∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) * (bondInvHom (bondLam Ω 𝔅))⁻¹)
      (bondInvXi Ω 𝔅) := by
  have hne : MvPowerSeries.constantCoeff (bondInvHom (bondLam Ω 𝔅)) ≠ 0 := by
    rw [constantCoeff_bondInvHom_bondLam]
    exact one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, constantCoeff_prod_one_sub_X_sq, MvPowerSeries.constantCoeff_inv,
      constantCoeff_bondInvHom_bondLam, inv_one, mul_one]
  · rw [bondInvXi, bondXi_empty, map_one, Finset.card_empty, Nat.zero_div, pow_zero, map_one,
      mul_one]
  · intro S _ hS
    rw [bondInvXi, map_mul, constantCoeff_bondInvHom, constantCoeff_bondXi Ω 𝔅 hS, map_zero,
      mul_zero]
  · intro S' hS'
    rw [mul_right_comm, prod_mul_bondInvXi h𝔅 hS', mul_right_comm,
      MvPowerSeries.mul_inv_cancel _ hne, one_mul]

/-- **The inversion relation for the eigenvalue of a per-bond strip.** For a set `𝔅` of bonds
of the cross-section `Ω`, `λ(q, w) · λ(1/q, -w) = ∏_{b ∈ 𝔅} (1 - w_b²)`. -/
theorem bondLam_mul_bondInvHom_bondLam (Ω : Finset Site) {𝔅 : Finset Bond}
    (h𝔅 : 𝔅 ⊆ bonds Ω) :
    bondLam Ω 𝔅 * bondInvHom (bondLam Ω 𝔅) = ∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2) := by
  have hne : MvPowerSeries.constantCoeff (bondInvHom (bondLam Ω 𝔅)) ≠ 0 := by
    rw [constantCoeff_bondInvHom_bondLam]
    exact one_ne_zero
  have h := eq_bondLam_of_isBondEigenpair (isBondEigenpair_bondInvXi h𝔅)
  calc bondLam Ω 𝔅 * bondInvHom (bondLam Ω 𝔅)
      = (∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) * (bondInvHom (bondLam Ω 𝔅))⁻¹ *
          bondInvHom (bondLam Ω 𝔅) := by rw [h]
    _ = ∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2) := by
      rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ hne, mul_one]

end Ising3D
