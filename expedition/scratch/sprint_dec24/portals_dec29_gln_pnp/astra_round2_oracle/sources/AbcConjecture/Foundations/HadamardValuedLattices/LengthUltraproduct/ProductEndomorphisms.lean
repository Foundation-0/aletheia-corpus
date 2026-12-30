module

public import AbcConjecture.Foundations.HadamardValuedLattices.WordNormalForm

@[expose] public section

noncomputable section
namespace AbcFoundations.LengthUltraproduct
universe u
open PP
variable {R : Type} [CommRing R] {I : Type} {M : I → PP.{u} R} {ι : Type} [Fintype ι]

theorem piSub_pow (S : ∀ i, (M i).Sub Unit) : piSub (fun i => (S i).pow ι) = (piSub S).pow ι :=
  Sub.ext fun _ => mem_piSub.trans <| (forall_congr' fun _ => Sub.mem_pow).trans <| forall_comm.trans <|
    (Sub.mem_pow.trans (forall_congr' fun _ => mem_piSub)).symm

end AbcFoundations.LengthUltraproduct
