import AbcConjecture.NumberFields.AllDegrees.SingleScale.Laws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def BoxLaw : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    LogSum (fun ℓ => A.B.col ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.Below (fun P => dist (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) ^ 2) (fun ℓ => 8 * R * A.B.col ℓ y z) ∧
    A.Below (fun P => ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P z) - ip y z) (fun ℓ => 4 * R * A.B.col ℓ y z)

def SupInfLaw : Prop :=
  ∀ (A : Host) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
    LogSum (fun ℓ => A.B.supDef ℓ U U') (4 - A.deg U - A.deg U') ∧
    A.deg U + A.deg U' - 4 ≤ A.deg (U ⊔ U') ∧ A.deg U + A.deg U' - 4 ≤ A.deg (U ⊓ U') ∧
    A.Below (fun P => ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U')) (fun ℓ => A.B.supDef ℓ U U') ∧
    A.Below (fun P => ValLat.d1 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U')) (fun ℓ => A.B.supDef ℓ U U')

def StepBound : Prop :=
  ∀ (A : Host) (y : A.M.F) (R : ℕ) (l : ℤ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R → -A.deg (y.step l) ≤ A.D y

def ExtensionLaw : Prop :=
  ∀ (A : Host) (y : A.A₀.M.F) (R : ℕ), A.A₀.Fin' y → HarderNarasimhan.IsIntegerLabel y R → A.Obj R (A.d₀.D y) (A.B.extendFiltration y)

end AbcNumberFields.DegreeFree.Laws
