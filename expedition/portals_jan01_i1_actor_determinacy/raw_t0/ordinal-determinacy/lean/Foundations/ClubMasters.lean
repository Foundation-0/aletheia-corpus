import Foundations.LocalSealing

/-! Club formulation of total properness on the set consisting of
the conditions and all ground dense open sets. Transfer a sample
at the seed to obtain the required tower master. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open Persist
variable {p q a U : Z} {ι : Type}

def Ready (P R B p a : Z) :=
  ∃ q ∈ P, relates R q p ∧ MeetsSample P R B q a

theorem ready_code (u r d p a : ι) : Expressible
    (fun _ v => Ready (v u) (v r) (v d) (v p) (v a)) := by
  unfold Ready MeetsSample relates
  firstOrder

def Proper (D P R : Z) :=
  ∀ p ∈ P, OnClub D (P ∪ openSets D P R)
    ((CountableIn D (P ∪ openSets D P R)).sep (Ready P R (openSets D P R) p))

theorem ready_mem (b : Forcing.Base D P R) (hp : p ∈ P)
    (hu : U ∈ D) (ha : A ∈ D) : (U.sep (Ready P R A p)) ∈ D :=
  (ready_code (some 0) (some 1) (some 2) (some 3) none).sep b.model hu ![P,R,A,p]
    (by intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact ha; exact b.point hp)

theorem Proper.master (a : Proper D P R) (d : ModelsZFC D) (b : Forcing.Base D P R)
    (lim : IsSuccLimit δ) (small : P.rank < δ) (s : OrdinaryTower D δ) (k : s.Index)
    (hp : p ∈ P) : ∃ q, Master D P R (s.images k) q ∧
      relates ((s.images k).map R) q ((s.images k).map p) := by
  let j := s.images k
  let B := openSets D P R
  let U := P ∪ B
  have hb := openSets_in d.1 b.order.conditions b.order.order
  have hu := d.1.un b.order.conditions hb
  have lt : U.rank < δ := (rank_union _ _).trans_lt (max_lt small (rank_dense D R lim small))
  let T := (CountableIn D U).sep (Ready P R B p)
  have ht : T ∈ D := ready_mem b hp (countable_in d.1 hu) hb
  have w := (seed_iff d hu lim lt s ht sep_subset).mp (a _ hp) k
  have c : Expressible (fun _ (v : Fin 5 → Z) =>
      ∀ z ∈ v 0, Ready (v 1) (v 2) (v 3) (v 4) z) := by
    apply Expressible.boundedAll
    apply ready_code
  obtain ⟨q,hq,l,r⟩ := (c.transfer j.elem d.1.trans j.trans ![T,P,R,B,p] (by
    intro i; fin_cases i; exact ht; exact b.order.conditions; exact b.order.order
    exact hb; exact b.point hp)).mp (fun _ h => (mem_sep.mp h).2) _ w
  have m := (sample_iff d.1 j hu b.order.conditions hb
    (fun _ h => mem_union.mpr (.inl h)) (fun _ h => mem_union.mpr (.inr h))).mp r
  refine ⟨q,⟨hq,?_⟩,l⟩
  intro E he
  obtain ⟨x,_,h,t⟩ := m E he
  exact ⟨_,h,t⟩

end
end UniversalDet.Foundations.Sealing
