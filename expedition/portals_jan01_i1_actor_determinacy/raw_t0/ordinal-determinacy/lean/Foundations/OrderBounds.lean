import Foundations.OrderReflect

/-! The labels occurring below X form an initial segment of X.
A failure of the forcing test persists on some whole cone. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

theorem label_bound (m : ModelsZF M) (i : a ∈ M) (h : y ∈ S) (o : y.IsOrdinal)
    (p : At M S y a) : a ⊆ y := by
  induction y using ZFSet.mem_wf.induction generalizing a with
  | h y ih =>
    intro b l
    obtain ⟨z,j,r,t⟩ := p.prev h i l
    have e := (pair_filterPairs.mp r).2
    exact ((label_ord m h o i p).mem l).mem_of_subset_of_mem o
      (ih _ e (m.trans _ i l) j (o.mem e) t) e

theorem bounds (m : ModelsZF M) (h : H ∈ M) (x : X ∈ M) (o : X.IsOrdinal)
    (l : a ∈ M) (q : Event M H a X) : a ∈ X ∧ ∀ b ∈ a, Event M H b X := by
  obtain ⟨y,i,p⟩ := (event_iff m h x).mp q
  have j := (mem_inter.mp i).2
  have t := o.mem j
  refine ⟨(label_ord m i t l p).mem_of_subset_of_mem o (label_bound m l i t p) j,?_⟩
  intro b k
  obtain ⟨_,u,_,v⟩ := p.prev i l k
  exact (event_iff m h x).mpr ⟨_,u,v⟩

theorem Guard.down (f : Guard M P R p a X) (b : Base M P R)
    (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M) (r : y ∈ a) : Guard M P R p y X :=
  fun _ h i => (bounds (b.zf h) (b.generic_mem h) (b.ground h x) o (b.ground h l)
    (f _ h i)).2 _ r

theorem Guard.lt (f : Guard M P R p a X) (b : Base M P R) (cnt : (M : Set Z).Countable)
    (i : p ∈ P) (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M) : a ∈ X := by
  obtain ⟨_,h,k⟩ := b.through cnt i
  exact (bounds (b.zf h) (b.generic_mem h) (b.ground h x) o (b.ground h l) (f _ h k)).1

theorem Guard.stronger (f : Guard M P R p a X) (i : p ∈ P) (k : relates R q p) :
    Guard M P R q a X :=
  fun _ g h => f _ g (g.upward _ h _ i k)

def Stops (M P R p a X : Z) := ∀ q ∈ P, relates R q p → ¬ Guard M P R q a X

theorem Stops.sound (s : Stops M P R p a X) (b : Base M P R)
    (x : X ∈ M) (l : a ∈ M) (h : Generic M P R H) (i : p ∈ H) :
    ¬ Event (extension M H) H a X := by
  intro v
  obtain ⟨_,j,g⟩ := truth b h l x v
  obtain ⟨_,k,r,t⟩ := h.directed _ i _ j
  exact s _ (h.cond _ k) r (g.stronger (h.cond _ j) t)

theorem stops_of_failure (b : Base M P R) (cnt : (M : Set Z).Countable)
    (x : X ∈ M) (l : a ∈ M) (f : ¬ Guard M P R p a X) :
    ∃ q ∈ P, relates R q p ∧ Stops M P R q a X := by
  unfold Guard at f
  push Not at f
  obtain ⟨_,h,i,t⟩ := f
  let D := P.sep fun q => States M P R (filterName P) q a X
  have d : D ∈ M := by
    have c : Expressible (fun W (v : Option (Fin 5) → Z) =>
        States W (v (some 0)) (v (some 1)) (v (some 2)) (v none) (v (some 3)) (v (some 4))) :=
      states_code _ _ _ _ _ _
    exact c.sep b.model b.order.conditions ![P,R,filterName P,a,X] (by
      intro z; fin_cases z; exact b.order.conditions; exact b.order.order
      exact filterName_mem b.model b.order.conditions; exact l; exact x)
  rcases b.decide h d with ⟨_,j,k⟩|⟨_,j,k⟩
  · exact (t ((states_iff b cnt (h.cond _ j) l x).mp (mem_sep.mp k).2 _ h j)).elim
  obtain ⟨_,r,u,v⟩ := h.directed _ i _ j
  exact ⟨_,h.cond _ r,u,fun _ y z g =>
    k ⟨_,mem_sep.mpr ⟨y,(states_iff b cnt y l x).mpr g⟩,b.chain z v⟩⟩

end
end UniversalDet.Foundations.OrderTest
