/- Reading edition
Constructs the action of base-field-fixing automorphisms on geometric points by
precomposition and identifies its equality criterion with the underlying scheme morphism
relation.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace AbelianVarietyArithmetic.GeometricPointAction

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : AbelianVariety3 F} {i : F →+* Ω}

noncomputable def specOverHom (ψ : Invariant2 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def act2 (A : AbelianVariety3 F) (ψ : Invariant2 (Set.range i)) : A.PointsOverEmbedding i →* A.PointsOverEmbedding i where
  toFun P := specOverHom ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem point_relation_iff_action_eq (ψ : Invariant2 (Set.range i)) {P Q : A.PointsOverEmbedding i} : HasLabelSymmetry ψ.1 P Q ↔ act2 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end AbelianVarietyArithmetic.GeometricPointAction
