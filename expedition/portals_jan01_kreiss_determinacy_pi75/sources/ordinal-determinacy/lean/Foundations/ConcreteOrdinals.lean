import Foundations.OrderCriterion
import Foundations.ConcreteComparison

/-! Ordinal agreement is now a theorem for the concrete tower.
The only remaining tower input here is hereditary representation. -/
namespace UniversalDet.Foundations.Concrete
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Berkeley Sealing

theorem ordinals : Ordinals :=
  fun _ m cnt u _ sk _ h o => OrderTest.fixed m cnt u sk h o

theorem towers_from_representatives (h : Hereditary) : TowerTheorem :=
  core_towers h ordinals

theorem main_from_representatives (h : Hereditary) (n : NeemanAtExtendibles) : MainStatement :=
  core_main h ordinals n

open Construction UniversalDet.Bound

theorem final_from_representatives (h : Hereditary) (n : NeemanAtExtendibles)
    {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  Two.final (towers_from_representatives h) n v

end
end UniversalDet.Foundations.Concrete
