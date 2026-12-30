module

public import AbcConjecture.Foundations.HadamardValuedLattices.Ultraproduct
public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.LengthUltraproduct
universe u
open FiniteLengthSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteLengthSystem.{u} R} {N N' : FiniteLengthSystem.{u} R}
  (U : IsUltra 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cls_le_of_keepsLg (U' : IsUltra 𝒰 M' N') {φ : ∀ i, (M i).toPP.Hom (M' i).toPP}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesLength (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.cls S ≤ U.cls T) :
    U'.cls (fun i => (φ i).app ι (S i)) ≤ U'.cls fun i => (φ i).app ι (T i) :=
  (U'.toRkLat ι).cls_le_cls.2 <| ((U.toRkLat ι).cls_le_cls.1 l).congr' <|
    h.mono fun i hi => (hi.valRel (S i) (T i)).symm

theorem cls_eq_of_keepsLg (U' : IsUltra 𝒰 M' N') {φ : ∀ i, (M i).toPP.Hom (M' i).toPP}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesLength (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.cls S = U.cls T) :
    U'.cls (fun i => (φ i).app ι (S i)) = U'.cls fun i => (φ i).app ι (T i) :=
  le_antisymm (cls_le_of_keepsLg U U' h e.le) (cls_le_of_keepsLg U U' h e.ge)

end AbcFoundations.LengthUltraproduct
