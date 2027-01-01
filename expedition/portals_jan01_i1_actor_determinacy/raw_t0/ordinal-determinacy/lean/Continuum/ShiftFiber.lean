import Continuum.ShiftSigns
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationFiber and IterationDecide. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E W : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {x y : Z} {g : Set P}

structure Tokens (a : Alphabet C) (worlds : Bundle C) where
  table : Z
  ground : table ∈ D
  term : ∀ i, i < T.endPt → ∀ x y, pair i.toZFSet (pair x y) ∈ table ↔ (x,y) ∈ T.tokens i
  bound : ∀ i, i < T.endPt → ∀ x y, (x,y) ∈ T.tokens i → pair x y ∈ a.U
  realizes : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
    ∀ x y, (x,y) ∈ T.tokens i → T.value i g y =
      val (worlds.atCut i hi g hg).generic.G y
  covers : ∀ i, i < T.endPt → ∀ g ∈ T.worlds, ∀ x y, (x,y) ∈ T.allowed i g →
    ∃ z, (x,z) ∈ T.tokens i ∧ T.value i g z = y


theorem fiber_value (d : ModelsZF D) (pres : T.Presentation) (tokens : Tokens a worlds)
    (hi : i < T.endPt) (hg : g ∈ T.worlds) (s : P) (x y : Z) :
    y ∈ val (worlds.atCut i hi g hg).generic.G (fiber a s i x) ↔ (x,y) ∈ T.entries s i g := by
  let w := worlds.atCut i hi g hg
  have f := (fiber_iff (x := x) d a hi s).mpr rfl
  rw [mem_val]
  constructor
  · rintro ⟨t,u,hu,h,rfl⟩
    obtain ⟨_,_,_,hu',e,he⟩ := f.1 _ h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨r,rfl⟩ := C.range _ hu'
    have hread := (term_entry d a hi s r x t).mp he
    have tok := (pres.typed le_rfl (pres.readNative le_rfl s) i hi _ _ hread).2
    exact ⟨r,((w.generic.gate _).mp hu).2,t,hread,tokens.realizes _ hi g hg _ _ tok⟩
  · rintro ⟨r,hr,t,hread,e⟩
    have tok := (pres.typed le_rfl (pres.readNative le_rfl s) i hi _ _ hread).2
    have hm := snd_in d.trans (d.trans _ a.terms (tokens.bound _ hi _ _ tok))
    exact ⟨t,_,(w.generic.gate _).mpr ⟨pres.readBound _ _ hi _ _ hread,hr⟩,
      f.2 t hm _ (a.contains r) ((term_entry d a hi s r x t).mpr hread),
      (tokens.realizes _ hi g hg _ _ tok).symm.trans e⟩

end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y V : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {x z : Z} {g h : Set P} {L : Action P} {back : Bool}

theorem prefixGeneric (w : Realized E a worlds) (hi : i < T.endPt) (hg : g ∈ T.worlds) :
    Generic D (a.earlier i) (prefixOrd a i) (worlds.atCut i hi g hg).generic.G := by
  have h := w.generic i hi g hg
  refine ⟨h.nonempty,h.cond,?_,?_,?_⟩
  · intro p hp q hq hpq
    exact h.upward _ hp _ hq ((prefixOrd_iff (h.cond _ hp) hq).mp hpq)
  · intro p hp q hq
    obtain ⟨t,ht,l,r⟩ := h.directed _ hp _ hq
    exact ⟨t,ht,(prefixOrd_iff (h.cond _ ht) (h.cond _ hp)).mpr l,
      (prefixOrd_iff (h.cond _ ht) (h.cond _ hq)).mpr r⟩
  · intro F hf f
    apply h.meet _ (w.contains hf)
    refine ⟨f.1,?_,?_⟩
    · intro t ht
      obtain ⟨u,hu,he⟩ := f.2.1 _ ht
      exact ⟨u,hu,(prefixOrd_iff (f.1 _ hu) ht).mp he⟩
    · intro t ht u hu l
      exact f.2.2 _ ht _ hu ((prefixOrd_iff hu (f.1 _ ht)).mpr l)

theorem prefixForces (pres : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hi : i < T.endPt) (hs : T.proj i s = s)
    {α : Type} [Fintype α] (φ : Form α) {v : α → Z} (hv : InModel D v) :
    forces D (a.earlier i) (prefixOrd a i) (C.code s) φ v ↔
      ∀ g, ∀ hg : g ∈ T.worlds, s ∈ g →
        Holds (worlds.atCut i hi g hg).row.W φ
          (val (worlds.atCut i hi g hg).generic.G ∘ v) := by
  have base := prefixBase d a hi
  constructor
  · intro hf g hg hsg
    exact not_not.mp ((base.set_truth (prefixGeneric w hi hg)
      (w.evaluated _ hi g hg) (.neg (.neg φ)) v hv).mpr
        ⟨_,((worlds.atCut i hi g hg).generic.gate _).mpr ⟨hs,hsg⟩,hf⟩)
  · intro h u _ he hn
    have lt := base.set_le.mp he
    have hu := base.left lt
    obtain ⟨r,rfl⟩ := C.range _ (mem_sep.mp hu).1
    obtain ⟨g,hg,hr⟩ := pres.through r
    have hsg := (pres.filter _ hg).up hr ((a.relates_code _ _).mp
      ((prefixOrd_iff hu ((a.earlier_iff hi _).mpr hs)).mp lt))
    have neg := (base.set_truth (prefixGeneric w hi hg)
      (w.evaluated _ hi g hg) (.neg φ) v hv).mpr
        ⟨_,((worlds.atCut i hi g hg).generic.gate _).mpr
          ⟨(a.earlier_iff hi _).mp hu,hr⟩,hn⟩
    exact neg (h g hg hsg)

theorem singleDecision (d : ModelsZF D)
    (w : Realized E a worlds) (hi : i < T.endPt) (hg : g ∈ T.worlds)
    {α : Type} [Fintype α] (φ : Form α) {v : α → Z} (hv : InModel D v)
    (h : Holds (worlds.atCut i hi g hg).row.W φ
      (val (worlds.atCut i hi g hg).generic.G ∘ v)) :
    ∃ s ∈ g, T.proj i s = s ∧
      forces D (a.earlier i) (prefixOrd a i) (C.code s) φ v := by
  have base := prefixBase d a hi
  obtain ⟨u,hu,he⟩ := (base.set_truth (prefixGeneric w hi hg)
    (w.evaluated _ hi g hg) (.neg (.neg φ)) v hv).mp (not_not.mpr h)
  let f := (worlds.atCut i hi g hg).generic
  obtain ⟨s,rfl⟩ := C.range _ (f.sub hu)
  obtain ⟨fix,hs⟩ := (f.gate s).mp hu
  exact ⟨s,hs,fix,he⟩

end

end
end CanonicalContinuum.Flat.Shift
