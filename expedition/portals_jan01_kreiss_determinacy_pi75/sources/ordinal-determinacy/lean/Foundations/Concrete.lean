import Foundations.PovedaLayers
import Foundations.StructuralTowers

/-! The forcing, generics and embeddings are now fixed explicitly.
These are conditional reductions for tracking the remaining work. -/
namespace UniversalDet.Foundations.Concrete
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Berkeley Sealing

def Hereditary :=
  ∀ M : Z, ∀ m : ModelsZFC M, ∀ cnt : (M : Set Z).Countable,
    ∀ u : UnboundedSupercompacts M, ∀ κ, ∀ s : SupercompactIn M κ,
      Cross.AllHereditary (Tower.build m cnt u s)

def Ordinals :=
  ∀ M : Z, ∀ m : ModelsZFC M, ∀ cnt : (M : Set Z).Countable,
    ∀ u : UnboundedSupercompacts M, ∀ κ, ∀ s : SupercompactIn M κ,
      ∀ a ∈ M, a.IsOrdinal → Fixed (Tower.build m cnt u s) a

def CollapseComparison :=
  ∀ M : Z, ∀ m : ModelsZFC M, ∀ cnt : (M : Set Z).Countable,
    ∀ u : UnboundedSupercompacts M, ∀ κ, ∀ s : SupercompactIn M κ,
      Joins (Tower.build m cnt u s)

variable (h : Hereditary) (o : Ordinals) (c : CollapseComparison)
include h o c

theorem structure_of : Structural := by
  intro M m cnt u κ s
  exact ⟨Tower.build m cnt u s,⟨h _ m cnt u κ s,o _ m cnt u κ s⟩,
    Poveda.projects_built m cnt u s,c _ m cnt u κ s⟩

theorem towers : TowerTheorem := Sealing.towers (structure_of h o c)

theorem main (n : NeemanAtExtendibles) : MainStatement := Two.main (towers h o c) n

end
end UniversalDet.Foundations.Concrete
