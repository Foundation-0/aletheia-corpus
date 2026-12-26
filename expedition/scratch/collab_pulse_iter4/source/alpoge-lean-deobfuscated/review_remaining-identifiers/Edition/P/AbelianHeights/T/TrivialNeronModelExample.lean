/- Reading edition
Constructs the point abelian variety over a field and its identity smooth model, showing
this model satisfies the Néron mapping property and is proper.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def pointAbelianVariety (L : Type) [Field L] : AbelianVariety2 L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def pointSmoothModel (L R : Type) [Field L] [CommRing R] [Algebra R L] : ImportedSmoothModel (pointAbelianVariety L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  homQuasiCompact := inferInstance
  generic2 := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem point_neron_model_exists : EquivariantFiltrationPair := fun L R _ _ _ => by
  refine ⟨_, pointSmoothModel L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end ArithmeticCore.AbelianHeights2.Neron2
