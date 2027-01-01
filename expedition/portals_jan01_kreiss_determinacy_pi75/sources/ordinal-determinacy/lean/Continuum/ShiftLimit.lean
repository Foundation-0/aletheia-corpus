import Continuum.ShiftChoice
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationLimitLevel. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code Order
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G B : Z}
    {C : Coding D T} {σ δ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {t : P} {γ : Ord → Ord}

theorem Earlier.sup_bounds (early : Earlier a worlds γ G) (d : ModelsZF D)
    (w : Realized E a worlds) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ) :
    Ordinal.omega0 < σ ∧ IsSuccLimit σ := by
  have big := (early.level _ pos).infinite.trans_le (sup.1 (Set.mem_image_of_mem γ (show 0 ∈ Set.Iio T.endPt from pos)))
  refine ⟨big,?_⟩
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(bot_le.trans_lt big).ne',?_⟩
  intro i hi
  have h : ∃ j < T.endPt, i < γ j := by
    by_contra! no
    exact hi.not_ge (sup.2 (by rintro _ ⟨j,hj,rfl⟩; exact no j hj))
  obtain ⟨j,hj,lt⟩ := h
  have k := early.level j hj
  have m := (prefixBase d a hj).zf (initial_generic w hj hg)
  exact ⟨_,lt_succ i,((k.cardinal.limit m k.infinite.le).succ_lt lt).trans_le
    (sup.1 (Set.mem_image_of_mem γ hj))⟩

theorem limit_choice (e : IsSuccLimit T.endPt) (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ) (hs : σ.toZFSet ∈ D) :
    ∃! K, K ∈ D ∧ Rows.Decision D C.poset a.relation (C.code t) σ.toZFSet K := by
  obtain ⟨big,lim⟩ := early.sup_bounds d w hg pos sup
  exact Rows.decision_exists ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen hs big lim
    (limit_dc A d w tokens gen hg early e sup)

theorem limit_level_at (e : IsSuccLimit T.endPt) (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ)
    (hs : σ.toZFSet ∈ D) (hd : δ.toZFSet ∈ D)
    (decision : Rows.Decision D C.poset a.relation (C.code t) σ.toZFSet δ.toZFSet) :
    σ ≤ δ ∧ Rows.Level (extension D G) δ := by
  obtain ⟨big,lim⟩ := early.sup_bounds d w hg pos sup
  exact Rows.decision_level ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen hs hd decision big lim
    (limit_dc A d w tokens gen hg early e sup)


end

end
end CanonicalContinuum.Flat.Shift
