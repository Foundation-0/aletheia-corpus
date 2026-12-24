/- Reading edition
Shows determinants, inverse entries and arithmetic actions vary holomorphically along
complex lines in Siegel space, so composing holomorphic functions with the action stays
holomorphic, and holomorphy is closed under products and powers.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace Siegel2.SiegelHolomorphy
variable {g : ℕ}

private theorem differentiableAt_det4 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem differentiableAt_inv_entry2 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (differentiableAt_det4 hf) hz).mul (differentiableAt_det4 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem differentiableAt_den_entry (γ : MatrixFamily g ℤ) (σ S : CoordinateFamily g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiableAt_den_det (γ : MatrixFamily g ℤ) (σ S : CoordinateFamily g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  differentiableAt_det4 (differentiableAt_den_entry γ σ S z)

private theorem differentiableAt_action_entry (γ : MatrixFamily g ℤ) (σ S : CoordinateFamily g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => act2 γ (σ + w • S) i j) z := by
  have hinv := differentiableAt_inv_entry2 (differentiableAt_den_entry γ σ S z) hz
  simp only [act2, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem differentiableAt_comp_action_line (hL2 : GramDeterminantBounds) (γ : SubFamily g) (σ S : CoordinateFamily g) {u : CoordinateFamily g → ℂ}
    (hu : IsHolomorphicOnSiegel u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ siegelProof g) :
    DifferentiableAt ℂ (fun w : ℂ => u (act2 γ.1 (σ + w • S))) z := by
  obtain ⟨hact, hOpen, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ siegelProof g, act2 γ.1 τ ∈ siegelProof g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (hOpen γ).1).2 τ hτ).1
  have hShiftMem : σ + z • S ∈ siegelProof g := hz.self_of_nhds
  have hDetNeZero : (den γ.1 (σ + z • S)).det ≠ 0 := ((hOpen γ).2 _ hShiftMem).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => act2 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => differentiableAt_action_entry γ.1 σ S hDetNeZero i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => act2 γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ siegelProof g} {τ | Matrix.of τ ∈ siegelProof g} := fun w hw => hmem _ hw
  have hCompDiff := (hu _ (hmaps hShiftMem)).comp z hh.differentiableWithinAt hmaps
  exact hCompDiff.differentiableAt hz

theorem base_property {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hB : Base g M c 𝒯)
    (T : Finset (LayeredIndex g M)) : IsHolomorphicOnSiegel (ratIndicator M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, thetaConstantAtLevel M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.holomorphic a τ hτ).mul ih

theorem holomorphic_mul2 {u v : CoordinateFamily g → ℂ} (hu : IsHolomorphicOnSiegel u) (hWitness : IsHolomorphicOnSiegel v) : IsHolomorphicOnSiegel (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (hWitness τ hτ)

theorem holomorphic_pow3 {u : CoordinateFamily g → ℂ} (hu : IsHolomorphicOnSiegel u) (n : ℕ) : IsHolomorphicOnSiegel (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end Siegel2.SiegelHolomorphy
