/- Reading edition
Treats complex conjugation as a rational algebra automorphism of ℂ and shows conjugating
by it maps the fixing group of a conjugation-stable subfield to itself.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.ComplexSubfield
open Module
open Siegel2.ThetaAndLieBounds (ComplexSubfield)

abbrev complexConjugation : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem conj_apply_eq_star (z : ℂ) : complexConjugation z = star z := rfl

theorem conj_conj2 (z : ℂ) : complexConjugation (complexConjugation z) = z := by simp

theorem diagonal_equalizer_stable (K : ComplexSubfield) : ∀ x ∈ K ⊔ K.map complexConjugation, complexConjugation x ∈ K ⊔ K.map complexConjugation := by
  have h : (K ⊔ K.map complexConjugation).map complexConjugation ≤ K ⊔ K.map complexConjugation := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [conj_conj2]
    exact (le_sup_left : K ≤ K ⊔ K.map complexConjugation) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem mem_fixingSubgroup_iff2 {k : ComplexSubfield} {τ : RingAut ℂ} : τ ∈ FixingAutomorphisms k ↔ ∀ y ∈ k, τ y = y := by
  simp only [FixingAutomorphisms, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def conjugationEndomorphism (k : ComplexSubfield) (hk : ∀ x ∈ k, complexConjugation x ∈ k) : FixingAutomorphisms k →* FixingAutomorphisms k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), mem_fixingSubgroup_iff2.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := mem_fixingSubgroup_iff2.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end TorsionPoints2.P.ComplexSubfield

open TorsionPoints2.P.ComplexSubfield in
theorem TorsionPoints2.P.bounded_common_field_with_conjugation : TorsionPoints2.BoundedCommonFieldWithConjugation := by
  intro k₁ k₂ h₁ h₂
  let K : Siegel2.ThetaAndLieBounds.ComplexSubfield := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map complexConjugation) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K complexConjugation).toLinearEquiv
  have hm : Module.finrank ℚ (K.map complexConjugation) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K complexConjugation).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map complexConjugation, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, conjugationEndomorphism _ (diagonal_equalizer_stable K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map complexConjugation) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map complexConjugation) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
