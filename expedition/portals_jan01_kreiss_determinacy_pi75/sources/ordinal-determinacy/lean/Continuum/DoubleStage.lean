import Continuum.Unbounded
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀

open CanonicalContinuum.Coding
variable {β : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H
local notation "I₁" => Tag.vertices B β
local notation "R₁" => Tag.relation B β
local notation "P₁" => poset A₁ I₁ R₁ κ.toZFSet I₁
local notation "S₁" => inclusion P₁


structure Pairing (B : Z) (ι δ : UniversalDet.Ord) (G : Z) (β κ : UniversalDet.Ord)
    (H : Z) : Prop extends StageOne B ι δ G where
  large : UnboundedExtendibles B
  height : β + Ordinal.omega0 < κ
  carrier : (conditions B ι.toZFSet δ.toZFSet).rank < κ
  order : (reverse (conditions B ι.toZFSet δ.toZFSet)).rank < κ
  point : ExtendibleIn B κ
  second : Generic (extension B G)
    (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet (Tag.vertices B β))
    (inclusion (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet
      (Tag.vertices B β))) H

namespace Pairing
variable (u : Pairing B ι δ G β κ H)
include u

theorem above : ExtendibleIn A₁ κ :=
  High.preserved u.first.base u.generic u.large u.point u.carrier u.order

theorem regular : Omega.Big A₁ κ := High.big u.first.shared.model.1 u.above
theorem strong : PowerBound A₁ κ := High.strong u.first.shared.model u.above

theorem setting : Setting A₁ I₁ R₁ κ := u.first.setting u.regular u.strong u.height

theorem base : Base A₁ P₁ S₁ := u.setting.forcing u.setting.toBoard.all.1

theorem first_large : UnboundedExtendibles A₁ := High.unbounded u.first.base u.generic u.large

theorem final_large : UnboundedExtendibles C₁ := High.unbounded u.base u.second u.first_large

theorem end_ch : CH C₁ := u.ch_second u.regular u.strong u.height u.second

theorem transfer : Transfer B C₁ := u.first.transfer u.regular u.strong u.height u.second

theorem unchanged : space C₁ β.toZFSet = space A₁ β.toZFSet :=
  u.first.middle_power u.regular u.strong u.height u.second

theorem recovered (X : Z) : Tag.Reads A₁ C₁ κ.toZFSet β.toZFSet X ↔ X ⊆ β.toZFSet ∧ X ∈ B :=
  (u.first.combined u.regular u.strong u.height u.second).2.2.1 X

theorem high (l : (P₀).rank < α) (r : (R₀).rank < α)
    (f : (P₁).rank < α) (t : (S₁).rank < α) (d : ExtendibleIn B α) : ExtendibleIn C₁ α :=
  High.preserved u.base u.second u.first_large (High.preserved u.first.base u.generic u.large d l r) f t
end Pairing

theorem StageOne.finish (u : StageOne B ι δ G) (large : UnboundedExtendibles B)
    (a : β.toZFSet ∈ B) : ∃ κ H, Pairing B ι δ G β κ H := by
  obtain ⟨κ,h,p,r,d,e⟩ := High.select u.first.base u.generic large a
  have m := u.first.shared.model
  have j := u.first.setting (High.big m.1 e) (High.strong m e) h
  obtain ⟨H,g,_⟩ := (j.forcing j.toBoard.all.1).through u.first.shared.count j.greatest.1
  exact ⟨κ,H,u,large,h,p,r,d,g⟩

theorem production (m : ModelsZFC B) (c : (B : Set Z).Countable) (large : UnboundedExtendibles B) :
    ∃ ι δ G, StageOne B ι δ G ∧ CH (extension B G) ∧ UnboundedExtendibles (extension B G) ∧
      ∀ β : UniversalDet.Ord, β.toZFSet ∈ B → ∃ κ H, Pairing B ι δ G β κ H := by
  obtain ⟨ι,δ,G,u⟩ := choose_first m c
  exact ⟨ι,δ,G,u,u.ch,High.unbounded u.first.base u.generic large,fun _ k => u.finish large k⟩
end
end CanonicalContinuum.Collapse
