import Continuum.ShiftProgress
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationLocalSubsets. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing Order
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G L : Z}
    {C : Coding D T} {b τ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {γ : Ord → Ord}

structure SuccessorColumns (a : Alphabet C) (γ : Ord → Ord) (G : Z) : Prop where
  advances : ∀ i, Boundary i → i + 1 < T.endPt → γ i < γ (i + 1)
  covers : ∀ i, Boundary i → i + 1 < T.endPt → ∀ L ∈ rankIn D (γ (i + 1)), L.Nonempty →
    ∃ f ∈ extension D (G ∩ a.earlier (i + 1)), Approx.Surjects (γ i).toZFSet L f


end

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G L : Z}
    {C : Coding D T} {b τ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {γ : Ord → Ord}

theorem Earlier.above (early : Earlier a worlds γ G) (d : ModelsZF D)
    (w : Realized E a worlds) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (steps : SuccessorColumns a γ G) (hb : b < T.endPt) (e : Boundary b) : b ≤ γ b := by
  induction b using WellFoundedLT.induction with
  | ind i ih =>
    by_contra! lt
    have m := (prefixBase d a hb).zf (initial_generic w hb hg)
    have l := early.level i hb
    have f := limit_boundary (l.cardinal.limit m l.infinite.le)
    have k : γ i + 1 ≤ i := succ_le_iff.mpr lt
    have low := k.trans_lt hb
    exact ((ih _ lt (lt.trans hb) f).trans_lt
      ((steps.advances _ f low).trans_le (early.restart _ _ k hb e))).false

theorem Earlier.later (early : Earlier a worlds γ G) (d : ModelsZF D)
    (w : Realized E a worlds) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (steps : SuccessorColumns a γ G) (lim : IsSuccLimit T.endPt) (hl : L ∈ rankIn D T.endPt) :
    ∃ i, Boundary i ∧ i + 1 < T.endPt ∧ L ∈ rankIn D (γ (i + 1)) := by
  obtain ⟨hm,hr⟩ := rankIn_iff.mp hl
  obtain ⟨i,hi,e,l⟩ := Shift.later lim hr
  have k : i + 1 < T.endPt := lim.succ_lt hi
  exact ⟨i,e,k,rankIn_iff.mpr ⟨hm,(l.trans (early.above d w hg steps hi e)).trans_lt
    (steps.advances i e k)⟩⟩

theorem limit_columns (d : ModelsZF D) (w : Realized E a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (steps : SuccessorColumns a γ G) (lim : IsSuccLimit T.endPt) :
    Limit.Columns D G T.endPt := by
  intro L hL ne
  obtain ⟨i,e,hi,k⟩ := early.later d w hg steps lim hL
  obtain ⟨f,hf,onto⟩ := steps.covers i e hi L k ne
  have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  exact ⟨_,base.ground gen (early.inside i ((lt_succ _).trans hi)),f,
    prefix_inclusion d a gen hi hf,onto⟩

theorem limit_local_subsets (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (steps : SuccessorColumns a γ G) (direct : T.endPt ∈ C.cuts) :
    Limit.LocalSubsets D G T.endPt := by
  intro L hL
  obtain ⟨i,e,hi,k⟩ := early.later d w hg steps (C.direct _ direct).limit hL
  have lim := (C.direct _ direct).limit
  have h : i + 1 + 1 + 1 < T.endPt := lim.succ_lt (lim.succ_lt hi)
  have step : i + 1 ≤ i + 1 + 1 + 1 := (lt_succ _).le.trans (lt_succ _).le
  have pre := prefixBase d a h
  have pg := initial_generic w h hg
  refine ⟨_,rankIn_iff.mpr ⟨pre.order.conditions,early.rank _ direct _ h⟩,
    _,pre.order,pg,?_⟩
  intro X hx sub
  by_cases ne : L.Nonempty
  · obtain ⟨f,hf,onto⟩ := steps.covers i e hi L k ne
    have u := (steps.advances _ e hi).trans_le (early.restart _ _ step h e.next)
    have lift := worlds.nested _ _ step h hi _ hg
    rw [prefix_model w hi hg, prefix_model w h hg] at lift
    have hγ := early.inside i ((lt_succ _).trans hi)
    apply (quotient_distributive A d w tokens e.next h gen hg hγ
      (fun _ hh => early.rank _ hh _)
      (fun _ hh b => u.trans (early.smaller _ hh _ b))
      (fun g t => u.trans_eq (early.fixed _ h g t).symm) ((early.level _ h).dc _ u)).2
      L (pre.ground pg (rankIn_iff.mp hL).1) f (lift hf) onto X hx sub
  · have h : X = ∅ := by
      ext x
      exact iff_of_false (fun h => ne ⟨_,sub h⟩) (notMem_empty _)
    rw [h]
    exact (pre.zf pg).empty

end
end CanonicalContinuum.Flat.Shift
