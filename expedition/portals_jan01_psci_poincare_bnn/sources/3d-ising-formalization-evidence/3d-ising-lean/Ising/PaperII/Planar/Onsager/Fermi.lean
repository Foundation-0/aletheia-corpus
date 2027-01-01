import Ising.PaperII.Planar.Onsager.FermiStates

set_option autoImplicit false

/-!
# Onsager's formula: the exact factorization over pairs of momenta (stage P2U)

`p2U_amp_prod`: for a row of even length `2q` the vacuum amplitude of the transfer matrix is the
product over the `q` pairs of momenta `(θ_p, -θ_p)` of the `2 × 2` amplitudes `p2U_x`.

The row weight and the link act on the product states `p2U_ferm_W` by one `2 × 2` matrix per pair
(`p2U_ferm_D_W`, `p2U_ferm_T_W`), so `D (T D)^m |∅⟩` is a product state (`p2U_ferm_amp_state`), and
its component on `|∅⟩` is the product of the first coefficients (`p2U_ferm_W_entry`).
-/

open Finset Matrix

namespace Ising3D

/-- `D (T D)^m |∅⟩⟨∅|` is the product state with the coefficients `d_p (τ d_p)^m (1, 0)`. -/
theorem p2U_ferm_amp_state (q m : ℕ) [NeZero (2 * q)] (K₁ K₂ : ℝ) :
    p2U_D (2 * q) K₁ * (p2U_T (2 * q) K₂ * p2U_D (2 * q) K₁) ^ m * p2U_ferm_vac (2 * q) =
      p2U_ferm_W q fun p ↦ (p2U_d K₁ (p2U_mode q p) *
        (p2U_tau K₂ * p2U_d K₁ (p2U_mode q p)) ^ m).map Complex.ofReal *ᵥ ![1, 0] := by
  have hmul : ∀ a b : Matrix (Fin 2) (Fin 2) ℝ,
      (a * b).map Complex.ofReal = a.map Complex.ofReal * b.map Complex.ofReal := fun a b ↦
    Matrix.map_mul (f := Complex.ofRealHom)
  have hshift : ∀ {M : Type} [Monoid M] (d t : M) (m : ℕ),
      d * (t * d) ^ (m + 1) = d * (t * (d * (t * d) ^ m)) := fun d t m ↦ by
    rw [pow_succ', mul_assoc]
  induction m with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← p2U_ferm_W_vac, p2U_ferm_D_W]
  | succ m ih =>
    rw [hshift (p2U_D (2 * q) K₁) (p2U_T (2 * q) K₂) m, mul_assoc (p2U_D (2 * q) K₁),
      mul_assoc (p2U_T (2 * q) K₂), ih, p2U_ferm_T_W]
    refine (p2U_ferm_D_W K₁ _).trans (congrArg _ (funext fun p ↦ ?_))
    rw [hshift (p2U_d K₁ (p2U_mode q p)) (p2U_tau K₂) m,
      hmul (p2U_d K₁ (p2U_mode q p)) (p2U_tau K₂ * _), hmul (p2U_tau K₂) (p2U_d _ _ * _),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **The exact factorization.** `⟨∅| D (T D)^m |∅⟩ = ∏_{p < q} [d_p (τ d_p)^m]_{00}` for
`n = 2q`. -/
theorem p2U_amp_prod (q m : ℕ) [NeZero (2 * q)] (K₁ K₂ : ℝ) :
    p2U_amp (2 * q) m K₁ K₂ = ∏ p : Fin q, (p2U_x K₁ K₂ (p2U_mode q p) m : ℂ) := by
  have h := congrFun (congrFun (p2U_ferm_amp_state q m K₁ K₂) ∅) ∅
  rw [p2U_ferm_W_entry, p2U_ferm_vac, Matrix.mul_single_apply_same, mul_one] at h
  rw [p2U_amp, h]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [p2U_x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Ising3D
