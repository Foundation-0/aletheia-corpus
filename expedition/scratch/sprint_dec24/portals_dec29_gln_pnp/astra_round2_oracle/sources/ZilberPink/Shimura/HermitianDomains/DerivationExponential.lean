import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.Counting.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix NormedSpace
variable {n : ℕ} {L : LieLat n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuous_exp_smul : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem ode {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem exp_neg_mul_exp₂ : exp (-δ) * exp δ = 1 := by
  simpa using ode δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem exp_neg_mul_map_exp_mul_exp [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using ode δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem exp_cont : Continuous fun t : 𝕂 => exp (t • δ) := continuous_exp_smul 𝕂 δ
theorem exp_inv : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (exp_neg_mul_exp₂ 𝕂 δ)
variable {δ} in
theorem preservesBracket_exp_of_derivation (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : PreservesBracket₂ L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    exp_neg_mul_map_exp_mul_exp (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, ad_add]⟩, fun _ _ => by
      simp only [smul_mulVec, ad_smul, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, exp_inv, one_mul]
end

theorem exp_ad (Z : Fin n → 𝕂) : PreservesBracket₂ L (exp (ad L 𝕂 Z)) := preservesBracket_exp_of_derivation (ad_bracket_eq_commutator Z)

theorem exp_dom {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ dom L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ dom L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (exp_cont _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := pts L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul]
    exact (exp_ad _).pts (exp_inv _) (connectedComponentIn_subset _ _ hy))
  rw [dom, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem exp_holds (D : LieLatticeDatum) (Z : CoordVector D.n ℝ) : N.Aut D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (exp_inv _), exp_ad Z⟩, fun _ => exp_dom Z⟩

end ShimuraZilberPink.L
