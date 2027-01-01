import Continuum.Transfer
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}

open CanonicalContinuum.Tag
variable {β₀ κ : UniversalDet.Ord}
variable {F H : Z}
local notation "M₁" => extension B F
local notation "V₁" => extension M₁ G
local notation "I₁" => vertices B β₀
local notation "R₁" => relation B β₀
local notation "K₁" => κ.toZFSet
local notation "P₁" => poset M₁ I₁ R₁ K₁ I₁
local notation "S₁" => inclusion P₁

open UniversalDet.Companion
variable {Ω : Cardinal.{0}} {ν : UniversalDet.Ord}

namespace First
variable (u : First B P R t F) (k : Omega.Big (extension B F) κ)
  (l : PowerBound (extension B F) κ) (h : β₀ + Ordinal.omega0 < κ)
include u k h

theorem low : β₀.toZFSet ∈ B :=
  u.ground.1.trans _ ((u.shared.ordinals _).mp k.card.1)
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans (lt_add_of_pos_right _ Ordinal.omega0_pos) h))

include l
theorem setting : Setting M₁ I₁ R₁ κ :=
  Tag.prepared u.shared.model k l u.ground.1 u.shared.ground (u.low k h) h

theorem middle_power (g : Generic M₁ P₁ S₁ G) : space V₁ β₀.toZFSet = space M₁ β₀.toZFSet := by
  have d := u.setting k l h
  have b := u.shared.ground (u.low k h)
  have z : β₀ < κ := lt_trans (lt_add_of_pos_right _ Ordinal.omega0_pos) h
  obtain ⟨α,a,f,r,v⟩ := small_ordinal u.shared.model.1 k.card.1 z
  ext x
  rw [in_space,in_space]
  exact and_congr_right fun s => ⟨fun i => d.old_subsets a b g r v i s,
    fun i => (d.forcing d.toBoard.all.1).ground g i⟩

theorem combined (g : Generic M₁ P₁ S₁ G) :
    Transfer B V₁ ∧ space V₁ β₀.toZFSet = space M₁ β₀.toZFSet ∧
    (∀ X, Tag.Reads M₁ V₁ K₁ β₀.toZFSet X ↔ X ⊆ β₀.toZFSet ∧ X ∈ B) ∧
    (UniversalOD B → UniversalOD V₁) ∧
    (Class V₁ ZFSet.IsOrdinal B →
      HOD V₁ = HOD B ∧
      (∀ X ∈ B, ∀ A, (IsPayoff V₁ X A ∧ OD V₁ A) ↔ (IsPayoff B X A ∧ OD B A)) ∧
      (∀ X ∈ B, ∀ z ∈ B, ∀ A, (IsPayoff V₁ X A ∧ Def V₁ (With z) A) ↔
        (IsPayoff B X A ∧ Def B (With z) A)) ∧
      (UniversalOD V₁ ↔ UniversalOD B)) := by
  have w := u.transfer k l h g
  exact ⟨w,u.middle_power k l h g,
    fun _ => Tag.old_family u.shared.model k l u.ground.1 u.shared.ground (u.low k h) h g,
    w.determined,w.equal⟩

theorem through :
    ∃ G, Generic M₁ P₁ S₁ G ∧ Transfer B (extension M₁ G) ∧
      space (extension M₁ G) β₀.toZFSet = space M₁ β₀.toZFSet ∧
      ∀ X, Tag.Reads M₁ (extension M₁ G) K₁ β₀.toZFSet X ↔ X ⊆ β₀.toZFSet ∧ X ∈ B := by
  have d := u.setting k l h
  obtain ⟨G,g,_⟩ := (d.forcing d.toBoard.all.1).through u.shared.count d.greatest.1
  obtain ⟨v,e,r,_⟩ := u.combined k l h g
  exact ⟨G,g,v,e,r⟩

end First
end
end CanonicalContinuum.Definition
