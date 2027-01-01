import Foundations.MeasureFamily

/-! The order compares the least points realizing all decisions on
the sample. At the tower seed this is a comparison of actual ordinals.
Distinct measures have different least points. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {J M I C B U V z : Z} {j : Image M}

def Before (a I U V : Z) :=
  ∃ y ∈ I, Realizes a V y ∧ (∀ w ∈ y, ¬ Realizes a V w) ∧ ∃ x ∈ y, Realizes a U x

def prior : AtSeed.Test (Fin 2) := fun a p v =>
  ∃ U ∈ v 0, ∃ V ∈ v 0, p = pair U V ∧ Before a (v 1) U V

theorem prior_code : AtSeed.Code prior := by
  intro ι a p f
  unfold prior Before Realizes
  firstOrder

theorem realizes_seed (m : ModelsZF M) (j : Image M) (hc : C ∈ M) (hu : U ∈ M) :
    Realizes (imageSupport j.map C) (j.map U) z ↔ Value j.map C U z := by
  constructor
  · intro r A h
    exact (j.elem.mem (m.trans _ hc h) hu).trans (r _ (mem_range.mpr ⟨⟨A,h⟩,rfl⟩))
  intro r A h
  obtain ⟨a,rfl⟩ := mem_range.mp h
  exact (j.elem.mem (m.trans _ hc a.property) hu).symm.trans (r _ a.property)

theorem before_iff (m : ModelsZF M) (j : Image M) (hc : C ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (o : (j.map I).IsOrdinal) {x y : Z}
    (u : Least (j.map I) (Value j.map C U) x)
    (v : Least (j.map I) (Value j.map C V) y) :
    Before (imageSupport j.map C) (j.map I) (j.map U) (j.map V) ↔ x ∈ y := by
  unfold Before
  simp only [realizes_seed m j hc hu,realizes_seed m j hc hv]
  constructor
  · rintro ⟨t,k,r,l,w,b,f⟩
    obtain rfl := v.unique o ⟨k,r,l⟩
    rcases (o.mem u.1).mem_trichotomous ((o.mem k).mem b) with a|a|a
    · exact (o.mem k).isTransitive _ b a
    · exact a.symm ▸ b
    exact (u.2.2 _ a f).elim
  exact fun l => ⟨y,v.1,v.2.1,v.2.2,x,l,u.2.1⟩

theorem order_in (m : ModelsZF M) (d : ModelsZF J) (sub : J ⊆ M)
    (hi : I ∈ J) (o : I.IsOrdinal) (hc : C ∈ J) (hb : B ∈ J)
    (seed : AtSeed.Internal J C j) {r : Z → Z}
    (l : ∀ U ∈ B, Least (j.map I) (Value j.map C U) (r U)) :
    ∃ R ∈ J, ∀ U ∈ B, ∀ V ∈ B, pair U V ∈ R ↔ r U ∈ r V := by
  let v := ![B,I]
  have k : InModel J v := by intro i; fin_cases i; exact hb; exact hi
  refine ⟨_,seed.collect m d sub prior_code (d.product hb hb) k,?_⟩
  intro U h V t
  have a := sub (d.trans _ hb h)
  have b := sub (d.trans _ hb t)
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨h,t⟩),
    j.elem.ordered m.trans j.trans a b (m.ordered a b)]
  rw [← before_iff m j (sub hc) a b (ordinal_image m j (sub hi) o) (l _ h) (l _ t)]
  refine ⟨?_,fun g => ⟨_,(j.elem.mem a (sub hb)).mp h,_,(j.elem.mem b (sub hb)).mp t,rfl,g⟩⟩
  rintro ⟨_,_,_,_,e,g⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact g

end
end UniversalDet.Foundations.Point
