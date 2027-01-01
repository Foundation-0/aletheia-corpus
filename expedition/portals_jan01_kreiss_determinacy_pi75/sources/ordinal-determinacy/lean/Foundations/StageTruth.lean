import Foundations.StageRule

/-! Exact agreement between internal recursion and actual definability. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Recurrence Search.Code.Listing
variable {M X F H Y x : Z} {α : Ord} {ι : Type}

theorem stage_value (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (hi : α.toZFSet ∈ M) :
    stage X F α ∈ M ∧ Value rule M (pair X F) α.toZFSet (stage X F α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have o := isOrdinal_toZFSet α
    obtain ⟨H,hh,h⟩ := exists_history rule_code m (m.ordered hx hf) o hi
    have c : Correct M X F H α := by
      intro β lt
      have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
      obtain ⟨y,hy,e⟩ := h.entry m k
      have l := h.value m o hi hh e
      obtain ⟨hs,r⟩ := ih β lt (m.trans _ hi k)
      exact ⟨hs,(l.unique m (isOrdinal_toZFSet β) hy hs r) ▸ e⟩
    have hm := stage_in_history m hx hf hi hh h c
    have u : rule M (pair X F) α.toZFSet H (stage X F α) :=
      ⟨_,hx,_,hf,rfl,_,m.omega_mem,Seed.omega_iff.mpr rfl,fun x _ => (at_iff m hf h c x).symm⟩
    exact ⟨hm,H,hh,h,.inl ⟨u,fun _ hy v => unique m hy hm v u⟩⟩

def Layer (M X F i Y : Z) :=
  ∃ z ∈ M, z = pair X F ∧ Value rule M z i Y

theorem layer_code (x f i y : ι) : Expressible (fun M v => Layer M (v x) (v f) (v i) (v y)) := by
  unfold Layer
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply value_code rule_code

theorem layer_iff (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (hi : α.toZFSet ∈ M) (hy : Y ∈ M) : Layer M X F α.toZFSet Y ↔ Y = stage X F α := by
  obtain ⟨hs,t⟩ := stage_value m hx hf hi
  constructor
  · rintro ⟨_,_,rfl,v⟩
    exact v.unique m (isOrdinal_toZFSet α) hy hs t
  rintro rfl
  exact ⟨_,m.ordered hx hf,rfl,t⟩

def RelL (M X F x : Z) :=
  ∃ i ∈ M, OrdinalTest i ∧ ∃ Y ∈ M, Layer M X F i Y ∧ x ∈ Y

theorem rel_code (x f a : ι) : Expressible (fun M v => RelL M (v x) (v f) (v a)) := by
  unfold RelL
  apply Expressible.bound
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (layer_code _ _ _ _)
  firstOrder

theorem rel_iff (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) :
    RelL M X F x ↔ ∃ α : Ord, α.toZFSet ∈ M ∧ x ∈ stage X F α := by
  constructor
  · rintro ⟨i,hi,o,Y,hy,r,h⟩
    rw [← (ordinal_iff.mp o).toZFSet_rank_eq] at hi r
    obtain rfl := (layer_iff m hx hf hi hy).mp r
    exact ⟨_,hi,h⟩
  rintro ⟨α,hi,h⟩
  have hy := (stage_value m hx hf hi).1
  exact ⟨_,hi,ordinal_iff.mpr (isOrdinal_toZFSet α),_,hy,(layer_iff m hx hf hi hy).mpr rfl,h⟩

end
end UniversalDet.Foundations.Construct
