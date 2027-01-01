import Continuum.ShiftArithmetic
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationProgress. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing Order
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G : Z}
    {C : Coding D T} {b τ σ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {γ : Ord → Ord}

theorem initial_generic (w : Realized E a worlds) (hb : b < T.endPt)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) :
    Generic D (a.earlier b) (prefixOrd a b) (G ∩ a.earlier b) := by
  rw [← filter_prefix_eq a hb (worlds.atCut b hb _ hg).generic]
  exact prefixGeneric w hb hg

theorem quotient_dc (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (edge : Boundary b) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (hi : τ.toZFSet ∈ D)
    (rank : ∀ h ∈ C.cuts, b < h → (a.earlier b).rank < h)
    (small : ∀ h ∈ C.cuts, b < h → τ < h)
    (short : ∀ u, ∀ hu : u ∈ T.worlds, τ < (worlds.atCut b hb u hu).row.κ)
    (dc : HistoryDC (extension D (G ∩ a.earlier b)) τ) :
    HistoryDC (extension D G) τ := by
  obtain ⟨sub,base,filter,closed⟩ := residual_forcing A d w tokens edge hb gen hg hi rank small short
  have h : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  rw [← extension_factor h gen (a.earlier_mem d hb) (initial_generic w hb hg).nonempty]
  exact preserve_history base filter (sub hi) dc closed

/-- Induction hypotheses at the proper initial segments. The rank and
ordinal bounds at direct limits are the two tests appearing in the
definition of a direct limit. -/
structure Earlier (a : Alphabet C) (worlds : Bundle C) (γ : Ord → Ord) (G : Z) : Prop where
  inside : ∀ i < T.endPt, (γ i).toZFSet ∈ D
  fixed : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
    (worlds.atCut i hi g hg).row.κ = γ i
  rank : ∀ h ∈ C.cuts, ∀ i < h, (a.earlier i).rank < h
  smaller : ∀ h ∈ C.cuts, ∀ i < h, γ i < h
  restart : ∀ i j, i ≤ j → j < T.endPt → Boundary j → γ i ≤ γ j
  level : ∀ i < T.endPt, Rows.Level (extension D (G ∩ a.earlier i)) (γ i)

theorem limit_dc (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (early : Earlier a worlds γ G) (lim : IsSuccLimit T.endPt)
    (sup : IsLUB (γ '' Set.Iio T.endPt) σ) :
    ∀ τ < σ, HistoryDC (extension D G) τ := by
  intro α lt
  have h : ∃ i < T.endPt, α < γ i := by
    by_contra! no
    exact lt.not_ge (sup.2 (by rintro _ ⟨i,hi,rfl⟩; exact no i hi))
  obtain ⟨j,hj,f⟩ := h
  obtain ⟨i,hi,e,l⟩ := later lim hj
  have k := f.trans_le (early.restart j i l hi e)
  have hm := d.trans _ (early.inside i hi) (Ordinal.toZFSet_mem_toZFSet_iff.mpr k)
  apply quotient_dc A d w tokens e hi gen hg hm (fun _ hh => early.rank _ hh i)
    (fun _ hh l => k.trans (early.smaller _ hh _ l)) _ ((early.level i hi).dc α k)
  intro g h
  rwa [early.fixed i hi g h]

theorem limit_level (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (early : Earlier a worlds γ G) (lim : IsSuccLimit T.endPt)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ) (hs : σ.toZFSet ∈ D) :
    ∃ δ, Rows.AtLimit (extension D G) σ δ ∧ σ ≤ δ ∧ Rows.Level (extension D G) δ := by
  have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have big := (early.level _ pos).infinite.trans_le (sup.1 (Set.mem_image_of_mem γ pos))
  have limσ : IsSuccLimit σ := by
    rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨(bot_le.trans_lt big).ne',?_⟩
    · intro i hi
      have h : ∃ j < T.endPt, i < γ j := by
        by_contra! no
        exact hi.not_ge (sup.2 (by rintro _ ⟨j,hj,rfl⟩; exact no j hj))
      obtain ⟨j,hj,lt⟩ := h
      have k := early.level j hj
      have m := (prefixBase d a hj).zf (initial_generic w hj hg)
      exact ⟨_,lt_succ i,((k.cardinal.limit m k.infinite.le).succ_lt lt).trans_le
        (sup.1 (Set.mem_image_of_mem γ hj))⟩
  exact Rows.limit (base.zf gen) (base.ground gen hs) big limσ
    (limit_dc A d w tokens gen hg early lim sup)

end

end
end CanonicalContinuum.Flat.Shift
