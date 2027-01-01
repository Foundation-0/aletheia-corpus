import Erdos1183.TerminalAnchor
import Erdos1183.TerminalConicRows
import Erdos1183.TerminalConicIncidence

/-! A three-parameter grid is specified by three site names, its
bottom left corner and its immediate neighbours on the two axes.
The block test uses the full key on those same sites. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d r K m T A C V : ℕ} {S B : Finset ℕ}

theorem volume (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k)
    (hK : K ≤ s) (hr : r ≤ s)
    (hdis : ∀ i j, i < j → j ≤ K → Disjoint (column a x d r i) (column a x d r j))
    (hl : ∀ i ≤ K, m ≤ (symbols key a x d r i).card) :
    (K+1)*m ≤ 2*((range (K+1)).biUnion (symbols key a x d r)).card +
      (K+1)^4*(4*budgetArc s k) := by
  have hd : ∀ i ∈ range (K+1), ∀ j ∈ range (K+1), ∀ l ∈ range (K+1), i < j → j < l →
      (symbols key a x d r i ∩ symbols key a x d r j ∩ symbols key a x d r l).card ≤
        4*budgetArc s k := by
    intro i _ j hj l hll hij hjl
    have hl := Nat.le_of_lt_succ (mem_range.mp hll)
    exact triples H U hk hij hjl (hl.trans hK) hr
      (hdis _ _ hij (Nat.le_of_lt_succ (mem_range.mp hj)))
      (hdis _ _ (hij.trans hjl) hl) (hdis _ _ hjl hl)
  simpa only [card_range] using incidence hd
    (fun i hi => hl _ (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem strip (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k)
    (hK : K ≤ s) (hr : r ≤ s) (hd : 0 < d)
    (hv : ∀ a ∈ B, Erdos1183.Terminal.row a d s ⊆ S)
    (hl : ∀ a ∈ B, m ≤ ((Erdos1183.Terminal.row a d r).image fun x : ℕ => key x).card)
    (hu : ∀ a x, Erdos1183.Terminal.row a x K ⊆ B →
      ((range (K+1)).biUnion (symbols key a x d r)).card ≤ T)
    (hp : 2*T + (K+1)^4*(4*budgetArc s k) < (K+1)*m)
    (hb : ∀ b e, b ≤ max K V → b*e = d → RowBound S e A)
    (ha : A < (s-r)*(C+1)) :
    Strip S B d s r K V C A := by
  refine ⟨hd,hr,hv,?_,hb,ha⟩
  intro a x hax
  by_contra! he
  have hh : ∀ i j, i < j → j ≤ K → Disjoint (column a x d r i) (column a x d r j) := by
    intro i j hij hj
    exact disjoint_iff_inter_eq_empty.mpr (he i j hij hj)
  have hm : ∀ i ≤ K, m ≤ (symbols key a x d r i).card := by
    intro i hi
    exact hl _ (hax (mem_row.mpr ⟨i,hi,rfl⟩))
  exact hp.not_ge ((volume H U hk hK hr hh hm).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hu a x hax)) _))

end Erdos1183.Terminal.Conic
