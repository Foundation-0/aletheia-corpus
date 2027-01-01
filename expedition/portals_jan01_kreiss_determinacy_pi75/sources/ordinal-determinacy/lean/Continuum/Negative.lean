import Continuum.EventAlgebra
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

def negative (P R U : Z) := U.sep fun A => (∃ p ∈ A, p = p) ∧ ∃ D ∈ U, HasOpp P R D A
def hits (Q G : Z) := Q.sep (Hit G)
def away (U R p : Z) := U.sep fun D => ¬ ∃ q ∈ D, pair q p ∈ R

local notation "X₀" => events M P R
local notation "Q₀" => negative P R U
local notation "R₀" => inclusion Q₀
local notation "H₀" => hits Q₀ G

theorem hit_iff : A ∈ hits Q G ↔ A ∈ Q ∧ Hit G A := mem_sep
theorem hits_mem (m : ModelsZF M) (a' : Q ∈ M) (g : G ∈ M) : hits Q G ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
    ∃ p ∈ v (some 0), p ∈ v none) := by firstOrder
  exact e.sep m a' (fun _ => G) (fun _ => g)

theorem opposite_union : opp P R (A ∪ B) = opp P R A ∩ opp P R B := by
  ext p
  simp only [opp,mem_inter,mem_sep,mem_union]
  constructor
  · rintro ⟨h,v⟩
    exact ⟨⟨h,fun ⟨q,k,l⟩ => v ⟨q,.inl k,l⟩⟩,h,fun ⟨q,k,l⟩ => v ⟨q,.inr k,l⟩⟩
  rintro ⟨⟨h,v⟩,_,w⟩
  refine ⟨h,?_⟩
  rintro ⟨q,k|k,l⟩
  · exact v ⟨q,k,l⟩
  exact w ⟨q,k,l⟩

namespace Algebra
variable (d : Algebra M P R K T U)
include d

theorem neg_iff : A ∈ Q₀ ↔ A.Nonempty ∧ ∃ D ∈ U, A = opp P R D := by
  constructor
  · rintro v
    obtain ⟨l,⟨p,h,_⟩,D,k,f⟩ := mem_sep.mp v
    exact ⟨⟨p,h⟩,D,k,(hasOpp_iff (in_events.mp (d.sub l)).1.1).mp f⟩
  rintro ⟨⟨p,h⟩,D,k,rfl⟩
  have l := d.opposite k
  exact mem_sep.mpr ⟨l,⟨p,h,rfl⟩,D,k,(hasOpp_iff (in_events.mp (d.sub l)).1.1).mpr rfl⟩

theorem neg_event (h : A ∈ Q₀) : A ∈ X₀ := d.sub (mem_sep.mp h).1

theorem neg_base : Base M Q₀ R₀ := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    (∃ p ∈ v none, p = p) ∧ ∃ D ∈ v (some 0), HasOpp (v (some 1)) (v (some 2)) D (v none)) := by
    unfold HasOpp; firstOrder
  exact inclusion_base d.base.model (e.sep d.base.model d.member ![U,P,R] (by
    intro i; fin_cases i; exact d.member; exact d.base.order.conditions; exact d.base.order.order))

theorem binary (a' : A ∈ U) (b' : B ∈ U) : A ∪ B ∈ U := by
  have m := d.base.model
  have e : ⋃₀ ({A,B} : Z) = A ∪ B := by ext x; simp
  rw [← e]
  apply d.unions (m.pair _ (m.trans _ d.member a') _ (m.trans _ d.member b'))
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|l
  · exact a'
  exact (mem_singleton.mp l).symm ▸ b'

theorem inter (a' : A ∈ Q₀) (b' : B ∈ Q₀) (h : (A ∩ B).Nonempty) : A ∩ B ∈ Q₀ := by
  obtain ⟨_,D,v,rfl⟩ := d.neg_iff.mp a'
  obtain ⟨_,E,w,rfl⟩ := d.neg_iff.mp b'
  exact d.neg_iff.mpr ⟨h,_,d.binary v w,opposite_union.symm⟩

theorem avoid (a' : p ∈ P) : opp P R (⋃₀ (away U R p)) ∈ Q₀ ∧
    p ∈ opp P R (⋃₀ (away U R p)) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ¬ ∃ q ∈ v none, pair q (v (some 0)) ∈ v (some 1)) := by firstOrder
  have t' : away U R p ∈ M := e.sep d.base.model d.member ![p,R] (by
    intro i; fin_cases i; exact d.base.point a'; exact d.base.order.order)
  have l := d.unions t' sep_subset
  have k' : p ∈ opp P R (⋃₀ (away U R p)) := by
    refine mem_sep.mpr ⟨a',?_⟩
    rintro ⟨q,i,j⟩
    obtain ⟨A,t,k⟩ := mem_sUnion.mp i
    exact (mem_sep.mp t).2 ⟨q,k,j⟩
  exact ⟨d.neg_iff.mpr ⟨⟨_,k'⟩,_,l,rfl⟩,k'⟩
end Algebra
end
end CanonicalContinuum.Intermediate
