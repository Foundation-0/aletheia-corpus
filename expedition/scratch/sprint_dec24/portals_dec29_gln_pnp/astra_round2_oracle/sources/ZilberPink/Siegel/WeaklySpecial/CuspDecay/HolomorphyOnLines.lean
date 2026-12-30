import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace SiegelZilberPink.HolomorphyOnLines
variable {g : ℕ}

private theorem det_diff {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem inv_diff {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (det_diff hf) hz).mul (det_diff fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem den_diff (γ : Mat g ℤ) (σ S : Pt g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiableAt_det_den (γ : Mat g ℤ) (σ S : Pt g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  det_diff (den_diff γ σ S z)

private theorem act_diff (γ : Mat g ℤ) (σ S : Pt g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => act γ (σ + w • S) i j) z := by
  have hinv := inv_diff (den_diff γ σ S z) hz
  simp only [act, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem differentiableAt_comp_act (hL2 : L2) (γ : Sp g) (σ S : Pt g) {u : Pt g → ℂ}
    (hu : HolomorphicOnSiegel u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ siegel g) :
    DifferentiableAt ℂ (fun w : ℂ => u (act γ.1 (σ + w • S))) z := by
  obtain ⟨hact, hsp, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ siegel g, act γ.1 τ ∈ siegel g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (hsp γ).1).2 τ hτ).1
  have hz0 : σ + z • S ∈ siegel g := hz.self_of_nhds
  have hdet : (den γ.1 (σ + z • S)).det ≠ 0 := ((hsp γ).2 _ hz0).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => act γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => act_diff γ.1 σ S hdet i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => act γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ siegel g} {τ | Matrix.of τ ∈ siegel g} := fun w hw => hmem _ hw
  have hwithin := (hu _ (hmaps hz0)).comp z hh.differentiableWithinAt hmaps
  exact hwithin.differentiableAt hz

theorem holomorphicOnSiegel_thetaProduct {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hB : Base g M c 𝒯)
    (T : Finset (LevelCharacteristic g M)) : HolomorphicOnSiegel (chi M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, thetaNull₂ M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.hol a τ hτ).mul ih

theorem holomorphicOnSiegel_mul {u v : Pt g → ℂ} (hu : HolomorphicOnSiegel u) (hv : HolomorphicOnSiegel v) : HolomorphicOnSiegel (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (hv τ hτ)

theorem holomorphicOnSiegel_pow {u : Pt g → ℂ} (hu : HolomorphicOnSiegel u) (n : ℕ) : HolomorphicOnSiegel (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end SiegelZilberPink.HolomorphyOnLines
