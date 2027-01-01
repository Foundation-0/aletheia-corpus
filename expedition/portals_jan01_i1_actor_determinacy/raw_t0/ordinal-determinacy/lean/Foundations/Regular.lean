import Foundations.MagidorBounds
import UniversalDet.OmegaChoice

/-! The internal regularity needed in stationary set arguments follows
from the range clause with the graph itself as parameter. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Limit Iteration
variable {M : Z} {δ : Ord}

theorem regular (m : ModelsZF M) (h : SupercompactIn M δ) : RegularBound M δ := by
  intro β lt F hf u
  obtain ⟨α,ad,l,_,_,η,_,ae,ζ,_,j,e,mov,_,fix,b,hb,rfl⟩ := reflect m h lt hf
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  have hm := m.trans _ h.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad)
  have ax : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr ⟨hm,by rwa [Ordinal.rank_toZFSet]⟩
  refine ⟨α,ad,?_⟩
  intro i hi t hit
  obtain ⟨ξ,hξ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  have xi := hξ.trans l
  have xm := m.trans _ hm (Ordinal.toZFSet_mem_toZFSet_iff.mpr xi)
  have xs := src _ ax (Ordinal.toZFSet_mem_toZFSet_iff.mpr xi)
  have id := fix _ xm ((Ordinal.rank_toZFSet _).trans_lt xi)
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
      ∃ y ∈ v 0, pair (v 1) y ∈ v 2) := by firstOrder
  have hv : InModel (rankIn M η) ![α.toZFSet,ξ.toZFSet,b] := by
    intro i; fin_cases i; exact ax; exact xs; exact hb
  have ex : ∃ y ∈ α.toZFSet, pair ξ.toZFSet y ∈ b := by
    apply (c.transfer e src dst _ hv).mpr
    change ∃ y ∈ j α.toZFSet, pair (j ξ.toZFSet) y ∈ j b
    rw [id,mov]
    exact ⟨_,(pair_mem_prod.mp (u.1 hit)).2,hit⟩
  obtain ⟨y,hy,k⟩ := ex
  have ev := e.entry src dst hb k
  rw [id,fix _ (m.trans _ hm hy) ((rank_lt_of_mem hy).trans_eq (Ordinal.rank_toZFSet _))] at ev
  obtain rfl := isFunc_unique u hit ev
  exact fun _ a => (isOrdinal_toZFSet _).mem_trans a hy

theorem big (m : ModelsZF M) (h : SupercompactIn M δ) : Omega.Big M δ :=
  ⟨h.2.1,h.1,regular m h⟩

end
end UniversalDet.Foundations.Magidor
