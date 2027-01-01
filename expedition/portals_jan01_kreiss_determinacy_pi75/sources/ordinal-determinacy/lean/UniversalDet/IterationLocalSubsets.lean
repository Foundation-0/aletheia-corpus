import UniversalDet.IterationProgress
import UniversalDet.LimitInputs

/-! The two inputs to the bounded-rank argument at a direct cut.
The successor column is used in the prefix where it was added.
A single such prefix then catches every subset of the chosen ground
set. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Order
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G L : Z}
    {C : Coding D T} {b τ : Ord} {a : Alphabet C} {worlds : Tower C}
    {γ : Ord → Ord}

/-- Statement about each individual successor column only. -/
structure SuccessorColumns (a : Alphabet C) (γ : Ord → Ord) (G : Z) : Prop where
  advances : ∀ i, i + 1 < T.endPt → γ i < γ (i + 1)
  covers : ∀ i, i + 1 < T.endPt → ∀ L ∈ rankIn D (γ (i + 1)), L.Nonempty →
    ∃ f ∈ extension D (G ∩ a.earlier (i + 1)), Approx.Surjects (γ i).toZFSet L f

theorem Earlier.above (early : Earlier a worlds γ G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (steps : SuccessorColumns a γ G) (hb : b < T.endPt) : b ≤ γ b := by
  induction b using WellFoundedLT.induction with
  | ind i ih =>
    by_contra! lt
    have le : γ i + 1 ≤ i := succ_le_iff.mpr lt
    have low := le.trans_lt hb
    have h := worlds.increasing _ _ le hb low _ hg
    rw [early.fixed,early.fixed] at h
    exact ((ih _ lt (lt.trans hb)).trans_lt ((steps.advances _ low).trans_le h)).false

theorem Earlier.later (early : Earlier a worlds γ G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (steps : SuccessorColumns a γ G) (lim : IsSuccLimit T.endPt) (hl : L ∈ rankIn D T.endPt) :
    ∃ i, i + 1 < T.endPt ∧ L ∈ rankIn D (γ (i + 1)) := by
  obtain ⟨hm,hr⟩ := rankIn_iff.mp hl
  have lt : L.rank + 1 < T.endPt := lim.succ_lt hr
  exact ⟨L.rank,lt,rankIn_iff.mpr ⟨hm,(lt_succ _).trans_le (early.above hg steps lt)⟩⟩

theorem prefix_inclusion (d : ModelsZF D) (a : Alphabet C)
    (gen : GenericOver a D G) (hb : b < T.endPt) :
    extension D (G ∩ a.earlier b) ⊆ extension D G := by
  have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have w := base.zf gen
  exact evaluations_subset (eval_extension _ _) w (base.ground gen)
    (w.intersection (base.generic_mem gen) (base.ground gen (a.earlier_mem d hb)))

theorem limit_columns (d : ModelsZF D) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (steps : SuccessorColumns a γ G) (lim : IsSuccLimit T.endPt) :
    Limit.Columns D G T.endPt := by
  intro L hL ne
  obtain ⟨i,hi,k⟩ := early.later hg steps lim hL
  obtain ⟨f,hf,onto⟩ := steps.covers i hi L k ne
  have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  exact ⟨_,base.ground gen (early.inside i ((lt_succ _).trans hi)),f,
    prefix_inclusion d a gen hi hf,onto⟩

theorem limit_local_subsets (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (steps : SuccessorColumns a γ G) (direct : T.endPt ∈ C.cuts) :
    Limit.LocalSubsets D G T.endPt := by
  intro L hL
  obtain ⟨i,hi,k⟩ := early.later hg steps (C.direct _ direct).limit hL
  have pre := prefixBase d a hi
  have pg := initial_generic w hi hg
  refine ⟨_,rankIn_iff.mpr ⟨pre.order.conditions,early.rank _ direct _ hi⟩,
    _,pre.order,pg,?_⟩
  intro X hx sub
  by_cases ne : L.Nonempty
  · obtain ⟨f,hf,onto⟩ := steps.covers i hi L k ne
    have u := steps.advances _ hi
    have hγ := early.inside i ((lt_succ _).trans hi)
    apply (quotient_distributive A d w tokens hi gen hg hγ
      (fun _ hh => early.rank _ hh _)
      (fun _ hh b => u.trans (early.smaller _ hh _ b))
      (fun g h => u.trans_eq (early.fixed _ hi g h).symm) ((early.level _ hi).dc _ u)).2
      L (pre.ground pg (rankIn_iff.mp hL).1) f hf onto X hx sub
  · have h : X = ∅ := by
      ext x
      exact iff_of_false (fun h => ne ⟨_,sub h⟩) (notMem_empty _)
    rw [h]
    exact (pre.zf pg).empty

end
end UniversalDet.Iteration.Frame
