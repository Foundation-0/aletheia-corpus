/- Reading edition
Restrict a complex automorphism along the embedding e of ℚ̄ into ℂ. If it fixes a subfield containing
e(K), the resulting automorphism of ℚ̄ fixes K. Check compatibility with e and composition.
-/

import P.AdditionalResults.P.ProfiniteGaloisRepresentationData

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IsEmbeddingCompatible
open TorsionPoints2 Polynomial
open Siegel2.ThetaAndLieBounds (ComplexSubfield)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem embed_lift_eq (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem lift_apply_eq_of_embedding {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [embed_lift_eq, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : ComplexSubfield} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := lift_apply_eq_of_embedding e (by rw [embed_lift_eq]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := lift_apply_eq_of_embedding e (by rw [embed_lift_eq]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := lift_apply_eq_of_embedding e (by simp [embed_lift_eq])
  map_add' x y := lift_apply_eq_of_embedding e (by simp [embed_lift_eq])
  commutes' c := lift_apply_eq_of_embedding e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem galoisLift_apply {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : ComplexSubfield} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : ComplexSubfield} (hK : ∀ x : K, e x ∈ k) :
    FixingAutomorphisms k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => lift_apply_eq_of_embedding e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, galoisLift_apply, galoisLift_apply, galoisLift_apply]
    exact lift_apply_eq_of_embedding e (by rw [embed_lift_eq, embed_lift_eq]; rfl)

theorem embed_restrict_apply {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : ComplexSubfield} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := embed_lift_eq e _ _

end TorsionPoints2.P.IsEmbeddingCompatible
