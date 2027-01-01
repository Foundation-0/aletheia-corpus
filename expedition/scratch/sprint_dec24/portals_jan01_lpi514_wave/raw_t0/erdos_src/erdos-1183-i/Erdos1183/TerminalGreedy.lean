import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Erdos1183.TerminalPool

/-! A greedy lower bound on ordered tuples of pairwise disjoint
observations from a finite family. The witness chosen at any start
may be adaptive once its full set of possible keys is bounded. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} {V : Finset α} {L : α → Finset β} {r q : ℕ}
variable {t : Fin q → α} {x : α}

def records (L : α → Finset β) (V : Finset α) (q : ℕ) :=
  (Fintype.piFinset fun _ : Fin q => V).filter fun t =>
    Pairwise fun i j => Disjoint (L (t i)) (L (t j))

theorem mem_records :
    t ∈ records L V q ↔ (∀ i, t i ∈ V) ∧
      Pairwise fun i j => Disjoint (L (t i)) (L (t j)) := by
  simp only [records,mem_filter,Fintype.mem_piFinset]

theorem records_upper (L : α → Finset β) (V : Finset α) (q : ℕ) :
    (records L V q).card ≤ V.card^q :=
  (card_filter_le _ _).trans (by simp [Fintype.card_piFinset])

def extensions (L : α → Finset β) (V : Finset α) (t : Fin q → α) :=
  V.filter fun x => ∀ i, Disjoint (L x) (L (t i))

theorem cons_record (ht : t ∈ records L V q) (hx : x ∈ extensions L V t) :
    Fin.cons x t ∈ records L V (q+1) := by
  obtain ⟨hv,hp⟩ := mem_records.mp ht
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  refine mem_records.mpr ⟨?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hv i
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (hij rfl)
    | succ j => simpa using hd j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa using (hd i).symm
    | succ j => simpa using hp (show i ≠ j from fun h => hij (congrArg Fin.succ h))

theorem extensions_lower (ht : t ∈ records L V q)
    (h : ∀ x ∈ V, (V.filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r) :
    V.card - q*r ≤ (extensions L V t).card := by
  let A (i : Fin q) := V.filter fun y => ¬ Disjoint (L y) (L (t i))
  have hh : (univ.biUnion A).card ≤ q*r := by
    simpa using card_biUnion_le_card_mul (univ : Finset (Fin q)) A r
      (fun i _ => h _ ((mem_records.mp ht).1 i))
  have hs : V ⊆ extensions L V t ∪ univ.biUnion A := by
    intro x hx
    by_cases he : ∀ i, Disjoint (L x) (L (t i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

end
end Erdos1183.Terminal.Run
