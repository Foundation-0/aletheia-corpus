import UniversalDet.OrdinalChoice
import UniversalDet.SearchOrder
/-! Set forcing preserves Choice. In the extension, evaluate an ordinal
enumeration of potential subnames in the ground. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration
variable {M P R g A : Z}

namespace Base
variable (b : Base M P R) (gen : Generic M P R g)
include b gen

theorem cover (ac : ChoiceIn M) (ha : A ∈ extension M g) :
    ∃ D ∈ extension M g, D.IsOrdinal ∧ ∃ B ∈ extension M g, CoversFrom A D B := by
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp ha
  let V := extension M g
  let L := rankIn M t.rank
  let U := rankIn V t.rank
  have m := b.zf gen
  have hi := b.model.rankOrdinal ht
  have hl := b.model.rank_mem hi
  have sub := b.ground gen
  have hu := m.rank_mem (sub hi)
  have into (u) (k : u ∈ L) : val g u ∈ U := by
    obtain ⟨h,l⟩ := rankIn_iff.mp k
    exact rankIn_iff.mpr ⟨(eval_extension _ _ _).mpr ⟨u,h,rfl⟩,(val_rank g u).trans_lt l⟩
  have hg := valuation_graph m (rankIn_trans b.model.trans _) (rankIn_trans m.trans _)
    (sub hl) hu (b.generic_mem gen) into
  obtain ⟨D,hd,ord,e,he⟩ := Search.Code.Listing.wellorder b.model ac hl
  refine ⟨D,sub hd,ord,_,m.compose_mem (sub hd) (sub hl) hu (sub he) hg,?_,?_⟩
  · intro i y z a c
    obtain ⟨_,_,u,_,iu,uy⟩ := pair_mem_compose.mp a
    obtain ⟨_,_,v,_,iv,vz⟩ := pair_mem_compose.mp c
    obtain ⟨j,ej⟩ := mem_range.mp iu
    obtain ⟨k,ek⟩ := mem_range.mp iv
    have eq : j = k := Subtype.ext ((pair_inj.mp ej).1.trans (pair_inj.mp ek).1.symm)
    subst k
    have w : u = v := (pair_inj.mp ej).2.symm.trans (pair_inj.mp ek).2
    subst v
    exact (pair_graphOn.mp uy).2.trans (pair_graphOn.mp vz).2.symm
  · intro x hx
    obtain ⟨u,p,_,k,rfl⟩ := mem_val.mp hx
    have h : u ∈ L := rankIn_iff.mpr
      ⟨fst_in b.model.trans (b.model.trans _ ht k),first_lower k⟩
    obtain ⟨i,eq⟩ := e.surjective ⟨u,h⟩
    refine ⟨_,i.property,pair_mem_compose.mpr ⟨i.property,into _ h,u,h,?_,
      pair_graphOn.mpr ⟨h,rfl⟩⟩⟩
    exact (letterZ_at e i _).mpr (congrArg Subtype.val eq)

theorem zfc (ac : ChoiceIn M) : ModelsZFC (extension M g) :=
  ⟨b.zf gen,choice_of_covers (b.zf gen) (fun _ ha => b.cover gen ac ha)⟩

end Base

theorem extension_countable (count : (M : Set Z).Countable) (g : Z) :
    (extension M g : Set Z).Countable :=
  (count.image (val g)).mono fun _ h => (eval_extension _ _ _).mp h

end
end UniversalDet.Forcing
