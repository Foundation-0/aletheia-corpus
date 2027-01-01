import UniversalDet.IterationQuery

/-! Prefix orders use the restriction of the full order relation.
A positive decision is equivalent to truth at all presented generics
through that prefix condition. We use the availability of such worlds,
without an assumption of countability of the universe. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y V : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Tower C}
    {x z : Z} {g h : Set P} {L : Action P} {back : Bool}

def prefixOrd (a : Alphabet C) (i : Ord) := a.O ∩ prod (a.earlier i) (a.earlier i)

theorem prefixOrd_iff {s t : Z} (hs : s ∈ a.earlier i) (ht : t ∈ a.earlier i) :
    relates (prefixOrd a i) s t ↔ relates a.relation s t := by
  rw [relates,relates,prefixOrd,Alphabet.relation,mem_inter,mem_inter,
    and_iff_left (pair_mem_prod.mpr ⟨hs,ht⟩),
    and_iff_left (pair_mem_prod.mpr ⟨(mem_sep.mp hs).1,(mem_sep.mp ht).1⟩)]

theorem prefixBase (d : ModelsZF D) (a : Alphabet C) (hi : i < T.endPt) :
    Base D (a.earlier i) (prefixOrd a i) := by
  have hm := a.earlier_mem d hi
  refine ⟨d,hm,d.intersection a.order (d.product hm hm),fun _ h => (mem_inter.mp h).2,?_,?_⟩
  · intro s hs
    exact (prefixOrd_iff hs hs).mpr ((a.groundOrder d).refl _ (mem_sep.mp hs).1)
  · intro x y z l r
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp (mem_inter.mp l).2
    have hz := (pair_mem_prod.mp (mem_inter.mp r).2).2
    exact (prefixOrd_iff hx hz).mpr ((a.groundOrder d).trans _ _ _
      ((prefixOrd_iff hx hy).mp l) ((prefixOrd_iff hy hz).mp r))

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
end UniversalDet.Iteration.Frame
