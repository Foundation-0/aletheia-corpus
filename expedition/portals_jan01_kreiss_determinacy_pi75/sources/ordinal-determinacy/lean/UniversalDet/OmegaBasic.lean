import UniversalDet.LimitPacking
import UniversalDet.LimitHeight
import UniversalDet.ClosedOrder

/-!
# The ω-club filter in a transitive universe

Cofinality and club witnesses are internal. Closure is ordinary closure
at every nonzero limit below the cardinal, with no restriction on its
cofinality. Trace tests only points of cofinality ω on such a club.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet

structure Big (W : Z) (κ : Ord) : Prop where
  card : CardinalIn W κ
  uncountable : Ordinal.omega0 < κ
  reg : Iteration.RegularBound W κ

structure Club (W : Z) (κ : Ord) (C : Z) : Prop where
  mem : C ∈ W
  sub : C ⊆ κ.toZFSet
  unbounded : ∀ β < κ, ∃ α < κ, β < α ∧ α.toZFSet ∈ C
  closed : ∀ α < κ, Order.IsSuccLimit α →
    (∀ β < α, ∃ γ < α, β < γ ∧ γ.toZFSet ∈ C) → α.toZFSet ∈ C

def CofOmega (W : Z) (α : Ord) : Prop :=
  Order.IsSuccLimit α ∧ ∃ f ∈ W, IsFunc omegaZ α.toZFSet f ∧
    ∀ x ∈ α.toZFSet, ∃ n ∈ omegaZ, ∃ y ∈ α.toZFSet, pair n y ∈ f ∧ x ∈ y

def Trace (W : Z) (κ : Ord) (S : Z) : Prop :=
  ∃ C, Club W κ C ∧ ∀ α < κ, α.toZFSet ∈ C → CofOmega W α → α.toZFSet ∈ S

variable {W C S T : Z} {κ α : Ord}

theorem Big.limit (b : Big W κ) (m : ModelsZF W) : Order.IsSuccLimit κ :=
  b.card.limit m b.uncountable.le

theorem Big.low (b : Big W κ) (m : ModelsZF W) (h : α < κ) : α.toZFSet ∈ W :=
  m.trans _ b.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem Club.trace (c : Club W κ C) : Trace W κ C := ⟨C,c,fun _ _ h _ => h⟩

theorem Trace.mono (h : Trace W κ S) (s : S ⊆ T) : Trace W κ T := by
  obtain ⟨C,c,k⟩ := h
  exact ⟨C,c,fun _ h e w => s (k _ h e w)⟩

end
end UniversalDet.Omega
