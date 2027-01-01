import Continuum.Negative
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}
local notation "X₀" => events M P R
local notation "L₀" => space M X₀
local notation "Q₀" => negative P R U
local notation "R₀" => inclusion Q₀
local notation "H₀" => hits Q₀ G

namespace Algebra
variable (d : Algebra M P R K T U)
include d

theorem find_below (v : A ∈ Q₀) (l : A ⊆ opp P R (⋃₀ (away U R p))) :
    ∃ q ∈ A, relates R q p := by
  by_contra h
  have t' : A ∈ away U R p := mem_sep.mpr ⟨(mem_sep.mp v).1,h⟩
  obtain ⟨q,w⟩ := (d.neg_iff.mp v).1
  have m := mem_sep.mp (l w)
  exact m.2 ⟨q,mem_sUnion.mpr ⟨A,t',w⟩,d.base.reflexive m.1⟩

theorem dense (h : Dense (fun x => x ∈ Q₀) (relates R₀) D) :
    Dense (fun p => p ∈ P) (relates R) (⋃₀ D) := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    obtain ⟨A,k,l⟩ := mem_sUnion.mp i
    exact (in_events.mp (d.neg_event (h.1 _ k))).1.1 l
  · intro p i
    obtain ⟨A,k,l⟩ := h.2.1 _ (d.avoid i).1
    obtain ⟨q,t',r'⟩ := d.find_below (h.1 _ k) (below_iff.mp l).2.2
    exact ⟨_,mem_sUnion.mpr ⟨A,k,t'⟩,r'⟩
  intro p i q t' r'
  obtain ⟨A,k,l⟩ := mem_sUnion.mp i
  exact mem_sUnion.mpr ⟨A,k,(in_events.mp (d.neg_event (h.1 _ k))).2 _ l _ t' r'⟩

theorem generic (g : Generic M P R G) : Generic M Q₀ R₀ H₀ := by
  constructor
  · obtain ⟨p,i⟩ := g.nonempty
    obtain ⟨v,w⟩ := d.avoid (g.cond _ i)
    exact ⟨_,hit_iff.mpr ⟨v,p,i,w⟩⟩
  · exact fun _ i => (hit_iff.mp i).1
  · intro A i B t' l
    obtain ⟨_,p,v,w⟩ := hit_iff.mp i
    exact hit_iff.mpr ⟨t',p,v,(below_iff.mp l).2.2 w⟩
  · intro A i B j
    obtain ⟨h,p,u,v⟩ := hit_iff.mp i
    obtain ⟨k,q,w,z⟩ := hit_iff.mp j
    obtain ⟨r,s',l,t'⟩ := g.directed _ u _ w
    have a' := g.cond _ s'
    have e := mem_inter.mpr ⟨(in_events.mp (d.neg_event h)).2 _ v _ a' l,
      (in_events.mp (d.neg_event k)).2 _ z _ a' t'⟩
    have f' := d.inter h k ⟨r,e⟩
    exact ⟨_,hit_iff.mpr ⟨f',r,s',e⟩,below_iff.mpr ⟨f',h,fun _ b => (mem_inter.mp b).1⟩,
      below_iff.mpr ⟨f',k,fun _ b => (mem_inter.mp b).2⟩⟩
  intro D v w
  obtain ⟨p,l,t'⟩ := g.meet _ (d.base.model.union _ v) (d.dense w)
  obtain ⟨A,i,j⟩ := mem_sUnion.mp t'
  exact ⟨_,hit_iff.mpr ⟨w.1 _ i,p,l,j⟩,i⟩

theorem hit_column (g : Generic M P R G) (u : i ∈ K) :
    i ∈ readBits K G T ↔ opp P R (col P T i) ∉ H₀ := by
  have c := d.columns u
  rw [← col_hit g u]
  have h := BaseFacts.opp_hit d.base g (d.sub c)
  refine ⟨fun l j => h.mp (hit_iff.mp j).2 l,fun l => ?_⟩
  by_contra v
  obtain ⟨p,k,w⟩ := h.mpr v
  exact l (hit_iff.mpr ⟨d.neg_iff.mpr ⟨⟨_,w⟩,_,c,rfl⟩,p,k,w⟩)

theorem reads (g : Generic M P R G) :
    readBits K G T ∈ extension M H₀ := by
  have eq : readBits K G T = K.sep fun i =>
      ¬ ∃ A ∈ U, HasCol P T i A ∧ ∃ B ∈ H₀, HasOpp P R A B := by
    ext i
    rw [mem_sep]
    by_cases k' : i ∈ K
    · rw [d.hit_column g k',and_iff_right k']
      apply not_congr
      constructor
      · intro h
        have a' := d.columns k'
        exact ⟨_,a',(hasCol_iff (in_events.mp (d.sub a')).1.1).mpr rfl,_,h,
          (hasOpp_iff (in_events.mp (d.neg_event (hit_iff.mp h).1)).1.1).mpr rfl⟩
      rintro ⟨A,a',b',B,v,w⟩
      obtain rfl := (hasCol_iff (in_events.mp (d.sub a')).1.1).mp b'
      exact ((hasOpp_iff (in_events.mp (d.neg_event (hit_iff.mp v).1)).1.1).mp w) ▸ v
    exact iff_of_false (fun i' => k' (mem_sep.mp i').1) (fun i' => k' i'.1)
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ¬ ∃ A ∈ v (some 0), HasCol (v (some 1)) (v (some 2)) (v none) A ∧
        ∃ B ∈ v (some 3), HasOpp (v (some 1)) (v (some 4)) A B) := by
    unfold HasCol HasOpp; firstOrder
  have o := d.neg_base
  have j := d.generic g
  have l := o.ground j
  rw [eq]
  exact e.sep (o.zf j) (l d.index) ![U,P,T,H₀,R] (by
    intro n; fin_cases n
    · exact l d.member
    · exact l d.base.order.conditions
    · exact l d.table
    · exact o.generic_mem j
    · exact l d.base.order.order)
end Algebra
end
end CanonicalContinuum.Intermediate
