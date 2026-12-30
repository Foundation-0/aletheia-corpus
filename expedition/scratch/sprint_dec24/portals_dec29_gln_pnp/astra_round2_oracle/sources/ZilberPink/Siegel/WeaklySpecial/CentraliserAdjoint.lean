import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def CentralisesLieAlgebra (𝔩 : Lie g) (w : Mat g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma CentralisesLieAlgebra.commute_rs_of_centralisesLieAlgebra {𝔩 : Lie g} {w : Mat g ℝ} (hw : CentralisesLieAlgebra 𝔩 w) :
    ∀ Y ∈ rs 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY hZ => rw [mul_add, add_mul, hY, hZ]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma CentralisesLieAlgebra.add {𝔩 : Lie g} {v w : Mat g ℝ} (hv : CentralisesLieAlgebra 𝔩 v) (hw : CentralisesLieAlgebra 𝔩 w) :
    CentralisesLieAlgebra 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, hv A hA, hw A hA]

private lemma CentralisesLieAlgebra.neg {𝔩 : Lie g} {w : Mat g ℝ} (hw : CentralisesLieAlgebra 𝔩 w) : CentralisesLieAlgebra 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma CentralisesLieAlgebra.smul {𝔩 : Lie g} {w : Mat g ℝ} (c : ℝ) (hw : CentralisesLieAlgebra 𝔩 w) : CentralisesLieAlgebra 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma CentralisesLieAlgebra.bracket {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) {w : Mat g ℝ} (hw : CentralisesLieAlgebra 𝔩 w) :
    CentralisesLieAlgebra 𝔩 (cx τ * w - w * cx τ) := by
  intro A hA
  have h := hw.commute_rs_of_centralisesLieAlgebra _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (cx τ * w - w * cx τ) * toR A
      = cx τ * (w * toR A) - w * (cx τ * toR A - toR A * cx τ) - w * toR A * cx τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (cx τ * w - w * cx τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma toR_J : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma J_mul_of_isSymplecticLie {A : Mat g ℚ} (hA : IsSymplecticLie A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : Mat g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have et : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, toR_J, et] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma mul_J_of_isSymplecticLie {A : Mat g ℚ} (hA : IsSymplecticLie A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := J_mul_of_isSymplecticLie hA
  have hJ := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [hJ, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, hJ, mul_one]

private lemma CentralisesLieAlgebra.adj {𝔩 : Lie g} (hsp : InSymplecticLieAlgebra₂ 𝔩) {z : Mat g ℝ} (hz : CentralisesLieAlgebra 𝔩 z) :
    CentralisesLieAlgebra 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := mul_J_of_isSymplecticLie (hsp A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := J_mul_of_isSymplecticLie (hsp A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma qf_inv_mul_transpose_mul_qf {τ : Pt g} (hτ : τ ∈ siegel g) (z : Mat g ℝ) :
    (qf τ)⁻¹ * zᵀ * qf τ = cx τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * cx τ := by
  have hc := ((L1_holds g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (qf τ)⁻¹ = -(cx τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(cx τ * J (Fin g) ℝ) * qf τ = cx τ * (J (Fin g) ℝ * J (Fin g) ℝ) * cx τ := by
          simp only [qf, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [qf, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma two_conj {J u : Mat g ℝ} (hJ : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, hJ, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, hJ, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem qf_adjoint_on_centraliser : S8 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : CentralisesLieAlgebra 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := CentralisesLieAlgebra.adj hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((L1_holds g).1 τ₀ hN.1).1
  have hD : CentralisesLieAlgebra 𝔩 (cx τ₀ * u - u * cx τ₀) := hu.bracket hN
  have hDD := hD.bracket hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [qf_inv_mul_transpose_mul_qf hN.1, two_conj hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add hDD.neg).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨hτs, hL⟩ := hτ
    have hJ := ((L1_holds g).1 τ hτs).1
    have hag : ∀ w, CentralisesLieAlgebra 𝔩 w → cx τ * w - w * cx τ = cx τ₀ * w - w * cx τ₀ := by
      intro w hw
      have := hw.commute_rs_of_centralisesLieAlgebra _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc cx τ * w - w * cx τ - (cx τ₀ * w - w * cx τ₀)
          = -(w * cx τ - w * cx τ₀ - (cx τ * w - cx τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [qf_inv_mul_transpose_mul_qf hτs, qf_inv_mul_transpose_mul_qf hN.1, two_conj hJ, two_conj hJ₀, hag u hu, hag _ hD]

end SiegelZilberPink
