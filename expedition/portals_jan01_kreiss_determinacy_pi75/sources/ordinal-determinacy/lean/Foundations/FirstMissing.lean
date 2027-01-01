import Foundations.TowerPoint

/-! For a support mapping onto both an algebra and a family of
subsets of that algebra, express the least ordinal whose decisions
are missed by the family. All tests are bounded. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {M Y X F C B I a x y : Z} {j : Image M} {P : Z → Prop}

def Least (I : Z) (P : Z → Prop) (x : Z) :=
  x ∈ I ∧ P x ∧ ∀ z ∈ x, ¬ P z

theorem least (o : I.IsOrdinal) (h : ∃ x ∈ I, P x) : ∃ x, Least I P x := by
  obtain ⟨x,⟨k,t⟩,w⟩ := ZFSet.mem_wf.has_min {x | x ∈ I ∧ P x} h
  exact ⟨x,k,t,fun z l u => w z ⟨o.isTransitive _ k l,u⟩ l⟩

theorem Least.unique (o : I.IsOrdinal) (h : Least I P x) (k : Least I P y) : x = y := by
  rcases (o.mem h.1).mem_trichotomous (o.mem k.1) with l|e|r
  · exact (k.2.2 _ l h.2.1).elim
  · exact e
  exact (h.2.2 _ r k.2.1).elim

def Missing (a F C B x : Z) :=
  ¬ ∃ V ∈ B, Visible a F V ∧ ∀ A ∈ C, Visible a F A → (A ∈ V ↔ x ∈ A)

def test : AtSeed.Test (Fin 4) := fun a A v =>
  ∃ x, Least (v 0) (Missing a (v 1) (v 2) (v 3)) x ∧ x ∈ A

theorem missing_code {ι : Type} (a f c b x : ι) :
    Expressible (fun _ v => Missing (v a) (v f) (v c) (v b) (v x)) := by
  unfold Missing Visible
  firstOrder

theorem test_code : AtSeed.Code test := by
  intro ι a x f
  have c : Expressible (fun _ (v : ι → Z) => ∃ z ∈ v (f 0),
      Missing (v a) (v (f 1)) (v (f 2)) (v (f 3)) z ∧
      (∀ w ∈ z, ¬ Missing (v a) (v (f 1)) (v (f 2)) (v (f 3)) w) ∧ z ∈ v x) := by
    apply Expressible.bounded
    apply Expressible.conj (missing_code _ _ _ _ _)
    apply Expressible.conj
    · apply Expressible.boundedAll
      apply Expressible.neg
      apply missing_code
    firstOrder
  refine Block.change c ?_
  intro W v
  exact exists_congr fun z => ⟨fun ⟨h,k,l,t⟩ => ⟨⟨h,k,l⟩,t⟩,fun ⟨⟨h,k,l⟩,t⟩ => ⟨h,k,l,t⟩⟩

theorem visible_part (m : ModelsZF M) (j : Image M) (hy : Y ∈ M) (hx : X ∈ M)
    (hf : F ∈ M) (f : Onto Y X F) (hc : C ∈ M) (inc : C ⊆ X) :
    x ∈ j.map C ∧ Visible (imageSupport j.map Y) (j.map F) x ↔ ∃ y ∈ C, j.map y = x := by
  rw [visible m j hy hx hf f]
  constructor
  · rintro ⟨k,y,l,rfl⟩
    exact ⟨_,(j.elem.mem (m.trans _ hx l) hc).mpr k,rfl⟩
  rintro ⟨y,l,rfl⟩
  exact ⟨(j.elem.mem (m.trans _ hc l) hc).mp l,_,inc l,rfl⟩

theorem missing_iff (m : ModelsZF M) (j : Image M) (hy : Y ∈ M) (hc : C ∈ M) (hb : B ∈ M)
    (hf : F ∈ M) (f : Onto Y (C ∪ B) F) :
    Missing (imageSupport j.map Y) (j.map F) (j.map C) (j.map B) x ↔
      ¬ ∃ V ∈ B, Value j.map C V x := by
  have c (z : Z) := visible_part (x := z) m j hy (m.un hc hb) hf f hc
    (fun _ h => mem_union.mpr (.inl h))
  have b (z : Z) := visible_part (x := z) m j hy (m.un hc hb) hf f hb
    (fun _ h => mem_union.mpr (.inr h))
  apply not_congr
  constructor
  · rintro ⟨U,k,u,r⟩
    obtain ⟨V,hV,rfl⟩ := (b U).mp ⟨k,u⟩
    refine ⟨_,hV,fun A hA => ?_⟩
    obtain ⟨l,t⟩ := (c _).mpr ⟨_,hA,rfl⟩
    exact (j.elem.mem (m.trans _ hc hA) (m.trans _ hb hV)).trans (r _ l t)
  rintro ⟨V,hV,r⟩
  obtain ⟨l,t⟩ := (b _).mpr ⟨_,hV,rfl⟩
  refine ⟨_,l,t,fun z k u => ?_⟩
  obtain ⟨A,hA,rfl⟩ := (c z).mp ⟨k,u⟩
  exact (j.elem.mem (m.trans _ hc hA) (m.trans _ hb hV)).symm.trans (r _ hA)

end
end UniversalDet.Foundations.Point
