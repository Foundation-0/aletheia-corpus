import Foundations.MasterReverse

/-! Lemma 2.27, first and third bullets, for small orders with
total masters and countable distributivity. The two tower
arguments require neither representation nor invariance. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem of_clubs (m : ModelsZFC M) (b : Base M P R) (cl : Total M P R)
    (lim : IsSuccLimit δ) (hx : X ∈ M) (lt : X.rank < δ) (ha : A ∈ M)
    (s : OrdinaryTower M δ) (hp : p ∈ P)
    (h : ∀ g, Generic M P R g → p ∈ g → OnClub (extension M g) X (val g A)) :
    AllMasters P R p X A s := by
  intro k j q mq l G gen qh
  have n := target_model m (s.images k)
  exact forward m b cl lim hx lt ha s k mq gen qh
    (h _ (ground_generic b n.1 mq) (mem_sep.mpr ⟨hp,l⟩))

theorem club_of_masters (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (b : Base M P R) (ht : IsTop P R t) (cl : Total M P R)
    (lim : IsSuccLimit δ) (small : P.rank < δ) (hx : X ∈ M) (lt : X.rank < δ)
    (ha : A ∈ M) (s : OrdinaryTower M δ) (all : AllMasters P R p X A s)
    (gen : Generic M P R g) (hp : p ∈ g) (u : OrdinaryTower (extension M g) δ) :
    OnClub (extension M g) X (val g A) := by
  let U := (P ∪ openSets M P R) ∪ X
  have hd := openSets_in m.1 b.order.conditions b.order.order
  have hu := m.1.un (m.1.un b.order.conditions hd) hx
  have lb : U.rank < δ :=
    (rank_union _ _).trans_lt (max_lt ((rank_union _ _).trans_lt
      (max_lt small (rank_dense M R lim small))) lt)
  have ps : P ⊆ U := fun _ k => mem_union.mpr (.inl (mem_union.mpr (.inl k)))
  have ds : openSets M P R ⊆ U := fun _ k => mem_union.mpr (.inl (mem_union.mpr (.inr k)))
  have xs : X ⊆ U := fun _ k => mem_union.mpr (.inr k)
  obtain ⟨T,hT,w⟩ := table_exists b ht ha (countable_in m.1 hx)
  have old := old_samples m cnt b ht (gen.cond _ hp) hx ha hu hT w ps ds xs s lb all
  have point := new_samples m b ht cl gen hp hx ha hu hT w ps ds xs u lim lb old
  have v := b.zf gen
  have x := b.ground gen hx
  have a := (eval_extension M g _).mpr ⟨_,ha,rfl⟩
  have d := countable_in v x
  have e := v.intersection d a
  have cut : OnClub (extension M g) X (CountableIn (extension M g) X ∩ val g A) := by
    apply u.criterion X x lt _ e (fun _ h => (mem_inter.mp h).1)
    intro k
    let j := u.images k
    have code : Expressible (fun _ (z : Fin 3 → Z) =>
        ∀ r ∈ z 0, r ∈ z 1 → r ∈ z 2) := by firstOrder
    exact (code.transfer j.elem v.trans j.trans ![CountableIn (extension M g) X,val g A,CountableIn (extension M g) X ∩ val g A] (by
      intro i; fin_cases i; exact d; exact a; exact e)).mp
        (fun _ h l => mem_inter.mpr ⟨h,l⟩) _ (u.domain X x lt k) (point k)
  obtain ⟨C,c,f⟩ := cut
  exact ⟨C,c,fun _ h => (mem_inter.mp (f h)).2⟩

theorem master_iff (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (b : Base M P R) (ht : IsTop P R t) (cl : LiteralClosed M P R)
    (lim : IsSuccLimit δ) (small : P.rank < δ) (hx : X ∈ M) (lt : X.rank < δ)
    (ha : A ∈ M) (s : OrdinaryTower M δ) (hp : p ∈ P)
    (supply : ∀ g, Generic M P R g → Nonempty (OrdinaryTower (extension M g) δ)) :
    (∀ g, Generic M P R g → p ∈ g → OnClub (extension M g) X (val g A)) ↔
      AllMasters P R p X A s := by
  refine ⟨of_clubs m b (Total.closed m b cl) lim hx lt ha s hp,?_⟩
  intro all g gen h
  obtain ⟨u⟩ := supply g gen
  exact club_of_masters m cnt b ht (Total.closed m b cl) lim small hx lt ha s all gen h u

end
end UniversalDet.Foundations.Persist
