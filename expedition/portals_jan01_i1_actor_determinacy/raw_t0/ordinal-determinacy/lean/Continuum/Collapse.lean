import Continuum.Integrated
import UniversalDet.ColumnClosed
import UniversalDet.LimitNext
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet


/-- A countable partial function at the first uncountable is equivalently
one supported in an initial segment of the first uncountable. -/
def BoundedAt (L D p a : Z) :=
  ∀ i ∈ L, ∀ y ∈ D, pair i y ∈ p → i ∈ a
def SmallGraph (L D p : Z) :=
  UniqueValues p ∧ ∃ a ∈ L, BoundedAt L D p a
def conditions (B L D : Z) := (space B (prod L D)).sep (SmallGraph L D)

theorem mem : p ∈ conditions B L D ↔
    (p ⊆ prod L D ∧ p ∈ B) ∧ UniqueValues p ∧ ∃ a ∈ L, BoundedAt L D p a := by
  rw [conditions,mem_sep,in_space]
  rfl

theorem condition_def (m : ModelsZF B) (l : Def B ZFSet.IsOrdinal L)
    (d : Def B ZFSet.IsOrdinal D) : OD B (conditions B L D) := by
  have h := (l.product d m).power m
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ SmallGraph (v (some 1)) (v (some 2)) (v none)) := by
    unfold SmallGraph BoundedAt
    apply Expressible.conj
    · apply Expressible.member
    apply Expressible.conj
    · apply unique_expressible
    firstOrder
  have u : ∀ i, Def B ZFSet.IsOrdinal (![space B (prod L D),L,D] i) := by
    intro i; fin_cases i; exact h; exact l; exact d
  have a : Class B ZFSet.IsOrdinal (conditions B L D) :=
    ((Pred.of_code m e).constants u).change fun _ _ => mem_sep.symm
  exact od_iff.mpr (a.capture m h.1 sep_subset)

theorem reverse_def (m : ModelsZF B) (a : OD B P) : OD B (reverse P) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧ ∀ x ∈ q, x ∈ p) := by firstOrder
  apply od_iff.mpr
  refine Def.by_members m (reverse_order m a.1).order e (fun _ => P) (fun _ => od_iff.mp a) ?_
  intro z _
  apply pairs (reverse_order m a.1).domain
  intro p h q k
  rw [reverse_mem,and_iff_right h,and_iff_right k]
  exact ⟨fun l _ u => l u,fun l _ u => l _ u⟩

structure Context (B : Z) (ι δ : UniversalDet.Ord) : Prop where
  model : ModelsZFC B
  regular : Omega.Big B ι
  target : δ.toZFSet ∈ B
  positive : 0 < δ

theorem first_big (m : ModelsZFC B) (n : Next B Ordinal.omega0 ι) : Omega.Big B ι :=
  ⟨n.initial m.1 m.1.omega_mem,n.above m.1 m.1.omega_mem,
    n.regular m.1 m.1.omega_mem le_rfl (Coding.history m m.1.omega_mem)⟩

local notation "P₀" => conditions B L₁ D₁
namespace Context
variable (c : Context B ι δ)
include c

theorem row : L₁ ∈ B := c.regular.card.1

theorem od : OD B P₀ := condition_def c.model.1
  (parameter c.row (isOrdinal_toZFSet _)) (parameter c.target (isOrdinal_toZFSet _))

theorem base : Base B P₀ (reverse P₀) := ⟨c.model.1,reverse_order c.model.1 c.od.1⟩

theorem greatest : IsTop P₀ (reverse P₀) ∅ := by
  have z : (∅ : Z) ∈ P₀ := by
    have e (x : Z) := notMem_empty x
    exact mem.mpr ⟨⟨fun _ p => (e _ p).elim,c.model.1.empty⟩,fun _ _ _ p => (e _ p).elim,
      _,Ordinal.toZFSet_mem_toZFSet_iff.mpr c.regular.uncountable,
      fun _ _ _ _ p => (e _ p).elim⟩
  exact ⟨z,fun _ p => reverse_mem.mpr ⟨p,z,fun _ h => (notMem_empty _ h).elim⟩⟩

end Context
end
end CanonicalContinuum.Collapse
