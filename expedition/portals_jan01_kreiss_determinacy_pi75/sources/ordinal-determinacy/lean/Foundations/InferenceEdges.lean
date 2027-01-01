import Foundations.Ranking
import Foundations.TowerLists

/-! An inductive system consists of rules (x,Y). To derive x,
choose a rule and then establish every premise y in Y. Use the
previous reachability game on two tagged copies of the domains. -/
namespace UniversalDet.Foundations.Inference
noncomputable section
open ZFSet Search.Code Search.Code.Listing Arena
variable {M X Y P R F S a b c x y z : Z}

def choiceNodes (X : Z) := prod {X} X
def board (X P : Z) := choiceNodes X ∪ choiceNodes P
def step (X P R : Z) := filterPairs (prod (board X P) (board X P)) fun a b =>
  (∃ x ∈ X, ∃ Y ∈ P, pair x Y ∈ R ∧ a = pair X x ∧ b = pair P Y) ∨
  (∃ Y ∈ P, ∃ y ∈ Y, a = pair P Y ∧ b = pair X y)

theorem nodes_mem (m : ModelsZF M) (h : X ∈ M) : choiceNodes X ∈ M :=
  m.product (m.sing h) h

theorem board_mem (m : ModelsZF M) (h : X ∈ M) (k : P ∈ M) : board X P ∈ M :=
  m.un (nodes_mem m h) (nodes_mem m k)

theorem step_mem (m : ModelsZF M) (h : X ∈ M) (k : P ∈ M) (r : R ∈ M) : step X P R ∈ M := by
  let d := fun j : Fin 3 => some (some (some j))
  have i := board_mem m h k
  apply Tower.table_mem m (m.product i i) ![X,P,R] (by intro j; fin_cases j; exact h; exact k; exact r)
    _ (fun _ v =>
      (∃ x ∈ v (d 0), ∃ Y ∈ v (d 1), pair x Y ∈ v (d 2) ∧
        v (some none) = pair (v (d 0)) x ∧ v none = pair (v (d 1)) Y) ∨
      (∃ Y ∈ v (d 1), ∃ y ∈ Y, v (some none) = pair (v (d 1)) Y ∧ v none = pair (v (d 0)) y))
  · firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem owns (h : x ∈ X) : pair X x ∈ choiceNodes X :=
  pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩

theorem left (P : Z) (h : x ∈ X) : pair X x ∈ board X P := mem_union.mpr (.inl (owns h))

theorem right (X : Z) (h : Y ∈ P) : pair P Y ∈ board X P := mem_union.mpr (.inr (owns h))

theorem other (h : X ≠ P) : pair P Y ∉ choiceNodes X :=
  fun k => h (mem_singleton.mp (pair_mem_prod.mp k).1).symm

theorem choose (hx : x ∈ X) (hy : Y ∈ P) (h : pair x Y ∈ R) :
    pair (pair X x) (pair P Y) ∈ step X P R :=
  pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨left _ hx,right _ hy⟩,.inl ⟨_,hx,_,hy,h,rfl,rfl⟩⟩

theorem require (R : Z) (hy : Y ∈ P) (s : Y ⊆ X) (h : y ∈ Y) :
    pair (pair P Y) (pair X y) ∈ step X P R :=
  pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨right _ hy,left _ (s h)⟩,.inr ⟨_,hy,_,h,rfl,rfl⟩⟩

theorem chosen (h : X ≠ P) (k : pair (pair X x) z ∈ step X P R) :
    ∃ Y ∈ P, pair x Y ∈ R ∧ z = pair P Y := by
  rcases (pair_filterPairs.mp k).2 with ⟨_,_,_,i,r,f,g⟩ | ⟨_,_,_,_,e,_⟩
  · obtain ⟨_,rfl⟩ := pair_inj.mp f
    exact ⟨_,i,r,g⟩
  exact (h (pair_inj.mp e).1).elim

theorem required (h : X ≠ P) (k : pair (pair P Y) z ∈ step X P R) :
    ∃ y ∈ Y, z = pair X y := by
  rcases (pair_filterPairs.mp k).2 with ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,i,f,g⟩
  · exact (h (pair_inj.mp e).1.symm).elim
  obtain ⟨_,rfl⟩ := pair_inj.mp f
  exact ⟨_,i,g⟩

end
end UniversalDet.Foundations.Inference
