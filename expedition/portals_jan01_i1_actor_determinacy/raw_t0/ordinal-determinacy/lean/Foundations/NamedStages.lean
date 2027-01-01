import Foundations.NamedTables

/-! Each member of a section has a single ordinal-set name in the
union, with the seed family and restricted filter as constants. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Search.Code.Small OrdinalDefinition Construct Berkeley
variable {J M C F X x : Z} {δ α : Ord} {s : OrdinaryTower M δ}
  (j : ModelsZF J) (basic : Basic J s) (merge : Pairs J s)
include j basic merge

theorem named_base (hc : C ∈ J) : Named J C F s (base C) := by
  have a : Named J C F s C := constant_left j basic merge hc
  have b := base_in j hc
  exact operate j basic merge act_baseOp a a a a b
    ⟨(base_iff j hc b).mpr rfl,fun _ h => (base_iff j hc h).mp⟩

theorem named_stage (hx : Named J C F s X) (hf : F ∈ J) (ha : α.toZFSet ∈ J) :
    Named J C F s (stage X F α) := by
  have t := literal (C := C) (F := F) j basic merge
    (show Good J s α.toZFSet from ⟨⟨ha,fun _ k => (isOrdinal_toZFSet _).mem k⟩,
      basic _ ha (isOrdinal_toZFSet _)⟩)
  obtain ⟨u,_⟩ := stage_value j (hx.mem j) hf ha
  exact operate j basic merge act_stageOp hx (constant_right j basic merge hf) t t u
    ⟨(layer_iff j (hx.mem j) hf ha u).mpr rfl,fun _ h => (layer_iff j (hx.mem j) hf ha h).mp⟩

theorem members (hc : C ∈ J) (hf : F ∈ J) (letters : ∀ x ∈ C, Good J s x)
    (ha : α.toZFSet ∈ J) (k : x ∈ stage (base C) F α) : Named J C F s x := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases mem_stage.mp k with b|⟨β,l,d⟩
    · have hx := j.trans _ (base_in j hc) b
      have ord (o : x.IsOrdinal) : Named J C F s x :=
        literal j basic merge ⟨⟨hx,fun _ h => o.mem h⟩,basic _ hx o⟩
      rcases mem_base.mp b with rfl|h|⟨y,h,u⟩|⟨y,h,z,u,v⟩
      · exact constant_left j basic merge hc
      · exact literal j basic merge (letters _ h)
      · exact ord ((letters _ h).1.2 _ u)
      exact ord (((letters _ h).1.2 _ u).mem v)
    have h := j.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    exact definable j basic merge (named_stage j basic merge (named_base j basic merge hc) hf h)
      hf d (fun _ => ih _ l h)

end
end UniversalDet.Foundations.Names

namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Construct Names
variable {M x : Z} {δ η : Ord} {s : OrdinaryTower M δ}

def traceFilter (M d : Z) := filter M d ∩ (N M).carrier

theorem section_names (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (high : Companion.Abundant M) (large : LargeSections M)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a)
    (fixed : ∀ S, OrdSet M S → GHCode.Canonical M S → Fixed s S)
    (hd : η.toZFSet ∈ M) (k : x ∈ component M η.toZFSet) :
    Named (N M).carrier (sets M η.toZFSet) (traceFilter M η.toZFSet) s x := by
  have j := union_zf m high large
  have b : Basic (N M).carrier s := fun a h => ord a (sub M h)
  have p : Pairs (N M).carrier s := Names.pairs m j (sub M) (fun _ => ordinals m.1) unb b
  have c := sets_mem m.1 hd
  have f := filter_mem m high large hd
  obtain ⟨α,ha,t⟩ := (mem_section m.1 (base_in m.1 (sets_in m.1 hd))
    (filter_in m.1 hd)).mp k
  have a := ordinals m.1 ha (isOrdinal_toZFSet _)
  rw [stage_restrict j (base_in j c) f a] at t
  refine members j b p c f ?_ a t
  intro y h
  obtain ⟨⟨l,w⟩,u⟩ := mem_sets.mp h
  have o : ∀ z ∈ y, z.IsOrdinal := fun _ k => (isOrdinal_toZFSet _).mem (l k)
  exact ⟨⟨j.trans _ c h,o⟩,fixed y ⟨w,o⟩ u⟩

end
end UniversalDet.Foundations.Berkeley
