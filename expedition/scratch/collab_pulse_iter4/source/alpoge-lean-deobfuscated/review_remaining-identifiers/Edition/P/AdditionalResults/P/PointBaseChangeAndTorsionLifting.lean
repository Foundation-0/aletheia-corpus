/- Reading edition
Proves injectivity of point maps over field extensions, lifts complex torsion using the
assumed cardinality formula, and identifies Galois invariant algebraic numbers.
-/

import P.AdditionalResults.G.GaloisActionOnAlgebraicIntegers
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements

namespace Hypotheses

open CategoryTheory AlgebraicGeometry NumberField AbelianVarietyArithmetic
variable {K F M : ComplexSubfield}

theorem map_point_morphism {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AbelianVariety3 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : CoordinateFamily A i) :
    (CoordinateFamily.map A ψ h P).schemeHom = specMap2 ψ ≫ P.schemeHom := rfl

theorem map_injective_of_field {K R R' : Type} [Field K] [Field R] [Field R'] (A : AbelianVariety3 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (CoordinateFamily.map A ψ h) := by
  intro P Q e
  have : Flat (specMap2 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap2 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap2 ψ)
  exact CoordinateFamily.ext ((cancel_epi (specMap2 ψ)).mp (congrArg CoordinateFamily.schemeHom e))

theorem exists_geometric_torsion_lift (h : AlgebraicallyClosedTorsionCard) {A : AbelianVariety3 K} {σ : K →+* ℂ} {e : AlgNumbers →+* ℂ}
    (he : e.comp (algebraMap K AlgNumbers) = σ) {n : ℕ} (hn : n ≠ 0) {P : CoordinateFamily A σ} (hP : n • P = 0) :
    ∃ Q : GeometricPoint2 A, CoordinateFamily.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := GeometricPoint2 A) n).ker → (nsmulAddMonoidHom (α := CoordinateFamily A σ) n).ker :=
    fun Q => ⟨CoordinateFamily.map A e he Q.1, by
      show n • CoordinateFamily.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A AlgNumbers (algebraMap K AlgNumbers) n hn
  have : Finite (nsmulAddMonoidHom (α := CoordinateFamily A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (map_injective_of_field A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem nonempty_ringHom_complex : Nonempty (AlgNumbers →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)⟩

theorem mem_base_of_galois_fixed [NumberField K] {z : AlgNumbers} (h : ∀ g : absoluteGaloisGroup K, g.1 z = z) : z ∈ K := by
  have := GaloisActionOnAlgIntegers.twoVarietyResultProof K
  have h1 : z ∈ (⊥ : IntermediateField K AlgNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : AbelianVariety3 K} {B : AbelianVariety3 F} {C : AbelianVariety3 M} {a : CoordinateChart A} {b : CoordinateChart B} {c : CoordinateChart C}
end Hypotheses
