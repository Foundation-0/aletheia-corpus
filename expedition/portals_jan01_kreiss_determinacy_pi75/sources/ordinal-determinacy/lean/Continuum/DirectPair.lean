import Continuum.ClosedIndex
namespace CanonicalContinuum.Canonical
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Foundations UniversalDet.Foundations.Sealing UniversalDet.Foundations.Persist
open UniversalDet.Foundations.Berkeley UniversalDet.Successor
open CanonicalContinuum.Collapse CanonicalContinuum.Definition CanonicalContinuum.Geology
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q H D E S J : Z}
variable {α β κ ι δ η : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H

open CanonicalContinuum.Recovery CanonicalContinuum.Width CanonicalContinuum.Matrix
open UniversalDet.Companion

theorem common_threshold (u : StageOne B ι δ G) (l : UnboundedExtendibles B) :
    ∃ β, Ordinal.omega0 ≤ β ∧ Threshold B β ∧ Threshold A₁ β := by
  have b := first_ground u
  have a := u.first.shared.model
  obtain ⟨α,y⟩ := threshold u.ground l
  obtain ⟨η,z⟩ := threshold a (High.unbounded u.first.base u.generic l)
  have t := max_mem (max_mem y.1 (b.ordinal z.1)) u.ground.1.omega_mem
  exact ⟨_,le_max_right _ _,y.lift t ((le_max_left _ _).trans (le_max_left _ _)),
    z.lift (b.sub t) ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem direct_pair (u : Pairing B ι δ G β κ H) (i : Ordinal.omega0 ≤ β)
    (q : Threshold B β) (p : Threshold A₁ β) : Compared B C₁ := by
  have b := first_ground u.toStageOne
  have h := second_ground u
  have m := h.zfc.1
  have old := u.base.old (dc_zfc u.first.shared.model) u.setting.countably_closed u.second
    (eval_extension _ _)
  have y : Def C₁ ZFSet.IsOrdinal β.toZFSet := parameter (h.sub p.1) (isOrdinal_toZFSet _)
  have e : Def C₁ ZFSet.IsOrdinal (space A₁ β.toZFSet) := u.unchanged ▸ y.power m
  have f := threshold_class m (fun _ t => t) (class_self C₁ _) h old p e
  have d := oldPower u.setting u.second f
    (parameter (h.sub u.regular.card.1) (isOrdinal_toZFSet _)) y u.transfer.shared.ground u.recovered
  have z := threshold_class m h.sub f b u.first.shared.plays q d
  exact ⟨⟨ι,δ,G,β,κ,H,u,i,rfl,f,od_iff.mpr d⟩,u.end_ch,u.final_large,u.transfer,z⟩

theorem direct (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Compared B C := by
  obtain ⟨ι,δ,G,u⟩ := choose_first m n
  obtain ⟨β,i,q,p⟩ := common_threshold u l
  obtain ⟨κ,H,r⟩ := u.finish l q.1
  exact ⟨_,direct_pair r i q p⟩

end
end CanonicalContinuum.Canonical
