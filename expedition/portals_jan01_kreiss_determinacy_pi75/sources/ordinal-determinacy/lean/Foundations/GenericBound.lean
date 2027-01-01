import Foundations.ForcedEntry

/-! A generic filter for a countably distributive order contains
a common lower bound for the part of the filter in any countable
sample of conditions in the extension. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem bound_sample (m : ModelsZFC M) (b : Base M P R) (cl : Total M P R)
    (gen : Generic M P R g) (hx : X ∈ CountableIn M P) :
    ∃ q ∈ g, ∀ p ∈ X, p ∈ g → relates R q p := by
  obtain ⟨a,ha⟩ := gen.nonempty
  rcases countTest hx with lack|⟨f,hf,fn,onto⟩
  · exact ⟨a,ha,fun p hp => (lack ⟨p,hp,rfl⟩).elim⟩
  let D := (prod omegaZ P).sep fun t =>
    ∃ i ∈ omegaZ, ∃ r ∈ P, t = pair i r ∧ ∃ p ∈ X, pair i p ∈ f ∧
      (relates R r p ∨ ¬ ∃ y ∈ P, relates R y r ∧ relates R y p)
  have hd : D ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
        ∃ i ∈ v (some 0), ∃ r ∈ v (some 1), v none = pair i r ∧
          ∃ p ∈ v (some 3), pair i p ∈ v (some 4) ∧
            (relates (v (some 2)) r p ∨
              ¬ ∃ y ∈ v (some 1), relates (v (some 2)) y r ∧ relates (v (some 2)) y p)) := by
      unfold relates
      firstOrder
    exact e.sep m.1 (m.1.product m.1.omega_mem b.order.conditions) ![omegaZ,P,R,X,f] (by
      intro i; fin_cases i; exact m.1.omega_mem; exact b.order.conditions; exact b.order.order
      exact (countable_parts hx).1; exact hf)
  have dense : ListDense P R D := by
    intro i hi x w
    obtain ⟨p,k,_⟩ := fn.2 _ hi
    have hp := (pair_mem_prod.mp (fn.1 k)).2
    by_cases hit : ∃ y ∈ P, relates R y x ∧ relates R y p
    · obtain ⟨y,hy,l,t⟩ := hit
      exact ⟨y,hy,l,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hy⟩,_,hi,_,hy,rfl,_,hp,k,.inl t⟩⟩
    exact ⟨x,w,b.reflexive w,mem_sep.mpr
      ⟨pair_mem_prod.mpr ⟨hi,w⟩,_,hi,_,w,rfl,_,hp,k,.inr hit⟩⟩
  obtain ⟨q,hq,v⟩ := cl.lists g gen _ hd dense
  refine ⟨q,hq,?_⟩
  intro p hp pg
  obtain ⟨i,hi,k⟩ := onto _ hp
  obtain ⟨r,hr,l,u⟩ := v i hi
  obtain ⟨_,_,_,_,e,z,_,w,s⟩ := (mem_sep.mp u).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain rfl := (fn.2 _ hi).unique w k
  rcases s with t|no
  · exact b.chain l t
  obtain ⟨y,hy,rq,rp⟩ := gen.directed _ hq _ pg
  exact (no ⟨y,gen.cond _ hy,b.chain rq l,rp⟩).elim

theorem seed_bound (m : ModelsZFC M) (b : Base M P R) (cl : Total M P R)
    (gen : Generic M P R g) (u : OrdinaryTower (extension M g) δ) (k : u.Index)
    (lt : P.rank < δ) :
    ∃ q ∈ (u.images k).map g, ∀ p ∈ g,
      relates ((u.images k).map R) q ((u.images k).map p) := by
  let j := u.images k
  have sub := b.ground gen
  have v := b.zf gen
  have t := b.generic_mem gen
  have e : Expressible (fun W (a : Fin 4 → Z) =>
      ∀ x ∈ W, (∀ p ∈ x, p ∈ a 0) → CountTest W (a 1) x →
        ∃ q ∈ a 2, ∀ p ∈ x, p ∈ a 2 → pair q p ∈ a 3) := by
    unfold CountTest
    firstOrder
  have w := e.transfer j.elem v.trans j.trans ![P,omegaZ,g,R] (by
    intro i; fin_cases i; exact sub b.order.conditions; exact v.omega_mem; exact t; exact sub b.order.order)
  have old := same_countable m.1 sub (cl.old b gen) b.order.conditions
  have step : ∀ x ∈ extension M g, (∀ p ∈ x, p ∈ P) → CountTest (extension M g) omegaZ x →
      ∃ q ∈ g, ∀ p ∈ x, p ∈ g → pair q p ∈ R := by
    intro x hx d c
    apply bound_sample m b cl gen
    rw [← old]
    exact (ClubCode.space _ _ _ hx).mpr ⟨d,c⟩
  have y := seed_count u k (sub b.order.conditions) lt
  have cnt : CountTest j.target (j.map omegaZ) (imageSupport j.map P) := by
    rw [j.omega]
    exact countTest y
  obtain ⟨q,hq,a⟩ := w.mp step _ (countable_parts y).1 (fun _ r => (countable_parts y).2 r) cnt
  exact ⟨q,hq,fun p hp => a _ (mem_range.mpr ⟨⟨p,gen.cond p hp⟩,rfl⟩)
    ((j.elem.mem (v.trans _ t hp) t).mp hp)⟩

end
end UniversalDet.Foundations.Persist
