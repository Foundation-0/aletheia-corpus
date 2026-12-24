/- Reading edition
Proves composition and basis change properties for integral maps, weakens a factorial
estimate and combines five hypotheses to derive the first joint condition.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.Siegel.D.DominanceClosurePropertiesOfForms

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.EquivariantBasisChanges
open Matrix
open Siegel2 (LaurentPoly)
open GrowthBounds (ScaleAtLeast65536)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mem_hom_iff_intertwines {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a := Iff.rfl

theorem comp {L₁ : LatticeRepresentationData Γ ι} {L₂ : LatticeRepresentationData Γ κ} {L₃ : LatticeRepresentationData Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [mem_hom_iff_intertwines] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : HasScaledLeftInverse a δ) : HasScaledLeftInverse (u.1 * (a * v.1)) δ := by
  unfold TorsionPoints2.HasScaledLeftInverse at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem relation_of_invertible_hom {L₁ L : LatticeRepresentationData Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : IsometricMatch L₁ L := by
  have hi : HasScaledLeftInverse γ.1 1 := by
    unfold TorsionPoints2.HasScaledLeftInverse
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold TorsionPoints2.IsometricMatch
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem weaken_factorial_parameter {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : LaurentPoly (1 / (card ι + 1).factorial) Q w) : LaurentPoly (1 / (n + 1).factorial) Q w :=
  (Siegel2.dominance_closure_properties ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end TorsionPoints2.P.EquivariantBasisChanges

open TorsionPoints2 TorsionPoints2.P.EquivariantBasisChanges in
theorem TorsionPoints2.P.first_joint_of_inputs (h1 : TorsionPoints2.HomSaturationAndIsometricMatchLaws) (h2 : TorsionPoints2.ReducedPolarizationBasis) (h3 : TorsionPoints2.SmallHomSetStatement) (h4 : TorsionPoints2.BoundedScaledLeftInverse) (h5 : TorsionPoints2.NumericalBounds) : TorsionPoints2.BasisChangeBoundFromSumProjections := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold TorsionPoints2.EquivariantBasisChanges
  rintro ⟨a0, ha0, δ0, hDelta⟩
  obtain ⟨γ, L₁, E, w, hγ, hGammaSpec, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', hLPrime, hESpec, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (relation_of_invertible_hom γ hγ) (relation_of_invertible_hom γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : GrowthBounds.ScaleAtLeast65536 (GrowthBounds.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ GrowthBounds.E 1 R := GrowthBounds.le_E_of_le 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ GrowthBounds.E 1 R :=
    GrowthBounds.le_E_one_of_Le hR (GrowthBounds.Le.factorial3 (GrowthBounds.Le.add (j := 0) (GrowthBounds.Le.pairSub hn) GrowthBounds.Le.discriminant_estimates_le_bound)).mono
  have hMain := h3 Γ ι κ L₁ L₁' (GrowthBounds.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE hESpec (weaken_factorial_parameter (by omega) hw) (weaken_factorial_parameter (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', hBPrimeSpec, hb', -⟩ := h4 ι κ (GrowthBounds.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' hMain
    ⟨_, comp (comp hγ ha0 le_top le_rfl) hLPrime le_rfl le_top, δ0, inj _ _ hDelta⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp hGammaSpec hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold TorsionPoints2.scale2; exact Nat.pow_le_pow_left (by omega) _))
  · unfold TorsionPoints2.HasScaledLeftInverse
    exact ⟨hBPrimeSpec, b', hb'⟩
