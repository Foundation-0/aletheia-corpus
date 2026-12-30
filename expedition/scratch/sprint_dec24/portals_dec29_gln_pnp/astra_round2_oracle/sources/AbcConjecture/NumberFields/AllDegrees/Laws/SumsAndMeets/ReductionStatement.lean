import AbcConjecture.NumberFields.AllDegrees.Laws.SumMeetStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def RedSupInf : Prop :=
  ∀ (A : Host) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
    A.Below (fun P => ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U')) (fun ℓ => A.B.supDef ℓ U U') ∧
    A.Below (fun P => ValLat.d1 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U')) (fun ℓ => A.B.supDef ℓ U U')

end AbcNumberFields.DegreeFree.Laws.Box
