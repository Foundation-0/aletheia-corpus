import Foundations.ResidualProper
import Foundations.Concrete

/-! Discharge collapse comparison for the specific tower used in
the earlier reduction. The two remaining tower requirements concern
the hereditary representatives and the ordinal parameters. -/
namespace UniversalDet.Foundations.Concrete
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Berkeley Sealing

theorem comparison : CollapseComparison := by
  intro M m cnt u κ s k
  obtain ⟨H,h,W,p,q,_⟩ := Residual.theorem232 m cnt u s k.property
  exact ⟨_,make_full m.1 s.2.1.1 h,_,p,q⟩

theorem core_towers (h : Hereditary) (o : Ordinals) : TowerTheorem :=
  towers h o comparison

theorem core_main (h : Hereditary) (o : Ordinals) (n : NeemanAtExtendibles) : MainStatement :=
  main h o comparison n

end
end UniversalDet.Foundations.Concrete
