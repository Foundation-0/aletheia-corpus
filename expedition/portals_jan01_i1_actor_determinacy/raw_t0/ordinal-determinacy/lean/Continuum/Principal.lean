import Continuum.Degrees
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

structure OrderData (M I R : Z) : Prop where
  base : Base M I R
  anti : ∀ {i j}, relates R i j → relates R j i → i = j

def principal (M I R J : Z) := (lattice M I R).sep fun H => ∀ x ∈ J, x ∈ H
def sectionOf (I R i : Z) := I.sep fun j => relates R j i

namespace OrderData
variable (d : OrderData M I R)
include d

theorem all : Region M I R I := ⟨d.base.order.conditions,fun _ i => i,fun _ p => d.base.left p⟩

theorem lattice_iff : J ∈ lattice M I R ↔ Region M I R J := by
  rw [lattice,mem_sep,in_space]
  exact ⟨fun ⟨⟨u,v⟩,f⟩ => ⟨v,u,fun i l => f _ i _ (d.base.left l) l⟩,
    fun ⟨v,u,f⟩ => ⟨⟨u,v⟩,fun _ i _ _ l => f i l⟩⟩

theorem lattice_mem : lattice M I R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v none, ∀ j ∈ v (some 0), relates (v (some 1)) j i → j ∈ v none) := by
    unfold relates
    firstOrder
  have m := d.base.model
  exact e.sep m (m.power _ d.all.1) ![I,R] (by
    intro i; fin_cases i; exact d.all.1; exact d.base.order.order)

theorem principal_iff : H ∈ principal M I R J ↔ Region M I R H ∧ J ⊆ H := by
  rw [principal,mem_sep,d.lattice_iff]
  exact ⟨fun ⟨h,s⟩ => ⟨h,fun _ v => s _ v⟩,fun ⟨h,s⟩ => ⟨h,fun _ v => s v⟩⟩

theorem principal_self (j : Region M I R J) : J ∈ principal M I R J :=
  d.principal_iff.mpr ⟨j,fun _ v => v⟩

theorem principal_filter (j : Region M I R J) : AllFilters M I R (principal M I R J) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ x ∈ v (some 0), x ∈ v none) := by firstOrder
  have m := d.base.model
  refine ⟨e.sep m d.lattice_mem (fun _ => J) (fun _ => j.1),sep_subset,
    d.principal_iff.mpr ⟨d.all,j.2.1⟩,?_,?_⟩
  · intro K H _ h s p
    exact d.principal_iff.mpr ⟨h,fun _ a => s ((d.principal_iff.mp p).2 a)⟩
  intro K H k h p q
  exact d.principal_iff.mpr ⟨k.inter h m,fun _ a =>
    mem_inter.mpr ⟨(d.principal_iff.mp p).2 a,(d.principal_iff.mp q).2 a⟩⟩

theorem principal_sub (j : Region M I R J) (v : AllFilters M I R V) :
    principal M I R J ⊆ V ↔ J ∈ V := by
  refine ⟨fun p => p (d.principal_self j),?_⟩
  intro p X hx
  obtain ⟨a,b⟩ := d.principal_iff.mp hx
  exact v.2.2.up j a b p

theorem reverse (j : Region M I R J) (h : Region M I R H) :
    principal M I R J ⊆ principal M I R H ↔ H ⊆ J := by
  rw [d.principal_sub j (d.principal_filter h),d.principal_iff,and_iff_right j]

theorem section_mem (hi : i ∈ I) : Region M I R (sectionOf I R i) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  have m := d.base.model
  refine ⟨e.sep m d.all.1 ![i,R] (by
    intro j; fin_cases j; exact d.base.point hi; exact d.base.order.order),sep_subset,?_⟩
  intro x y h l
  exact mem_sep.mpr ⟨d.base.left l,d.base.chain l (mem_sep.mp h).2⟩

theorem section_self (hi : i ∈ I) : i ∈ sectionOf I R i :=
  mem_sep.mpr ⟨hi,d.base.reflexive hi⟩

theorem section_le (hi : i ∈ I) (h : Region M I R H) : sectionOf I R i ⊆ H ↔ i ∈ H :=
  ⟨fun s => s (d.section_self hi),fun i _ k => h.2.2 i (mem_sep.mp k).2⟩

theorem emb (hi : i ∈ I) (hj : j ∈ I) : sectionOf I R i ⊆ sectionOf I R j ↔ relates R i j :=
  (d.section_le hi (d.section_mem hj)).trans (mem_sep.trans (and_iff_right hi))

end OrderData
end
end CanonicalContinuum.Rebuild
