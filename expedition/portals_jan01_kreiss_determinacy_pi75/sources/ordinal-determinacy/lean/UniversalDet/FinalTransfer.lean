import UniversalDet.Neeman

/-! §7, from the descending tower and the canonical-model tree lemma.
The first step is uniform in the family of forcing extensions. The second
needs only the instances at the actual countable collapses of extendibles. -/
namespace UniversalDet
noncomputable section
open ZFSet Order

structure DiagonalStage (K : Z) (D : Ord → Z) (d : Ord → Ord)
    (θ κ : Ord) (W : Z) : Prop where
  stages : ∀ a < θ, Segment K D d a
  bound : κ < θ
  height : ∀ x ∈ K, x.rank < θ
  same : ∀ α : Ord, α < θ ↔ α.toZFSet ∈ D κ
  limit : IsSuccLimit κ
  closed : ∀ i < κ, d i < κ
  embeddings : ∀ b < θ, ∃ η > b, ∃ ζ < θ, ∃ (E : Z → Prop) (j : Z → Z),
    Tagged K D E κ η ζ j ∧ graphOn (rankIn K η) j ∈ K
  inclusion : D κ ⊆ W
  old : OldPlays (D κ) W
  model : ModelsZFC W

/-- The tree assertion to be proved by the §2 construction, factored out
so the same result also applies before taking a diagonal. -/
def HasPairs (J W : Z) (extensions : Z → Prop) :=
  ∀ X ∈ J, X.Nonempty → ∀ A : Z, IsPayoff J X A → AbsolutePair W X A extensions

namespace DiagonalStage
variable {K : Z} {D : Ord → Z} {d : Ord → Ord} {θ κ : Ord} {W : Z}
    (h : DiagonalStage K D d θ κ W)
include h

theorem ranks {x : Z} (hx : x ∈ D κ) : x.rank < θ :=
  h.height x ((h.stages κ h.bound).subset le_rfl hx)

theorem pairs {extensions : Z → Prop}
    (ext : ∀ E, extensions E → ModelsZF E ∧ W ⊆ E)
    (trees : HasPairs (D (κ+1)) W extensions) :
    HasPairs (D κ) W extensions := by
  intro X hx ne A ha
  obtain ⟨η,hη,ζ,hζ,_,j,e,hj⟩ := h.embeddings _
    (max_lt (h.ranks hx) (h.ranks ha.1))
  have k := (rankIn_iff.mp (e.elem.maps (e.ordinal e.src))).2
  have s := h.stages _ (k.trans hζ)
  obtain ⟨hy,ny,hb,_,_,r⟩ := s.reduces e h.limit hj h.closed le_rfl h.old
    h.inclusion hx ne ha (lt_of_le_of_lt (le_max_left _ _) hη)
      (lt_of_le_of_lt (le_max_right _ _) hη)
  have le : κ + 1 ≤ (j κ.toZFSet).rank := succ_le_iff.mpr (e.src.trans e.moves)
  have sub := s.descend (show κ ≤ κ+1 from (lt_succ _).le) le
  exact (trees _ hy ny _ hb).reduce h.model.1 (h.inclusion hx) (h.inclusion (sub hy)) ext r

theorem allGames (N : NeemanAtExtendibles)
    (large : UnboundedExtendibles W)
    (generic : ∀ δ, ExtendibleIn W δ → ∃ E, Collapsed W δ E)
    (trees : ∀ δ, ExtendibleIn W δ → HasPairs (D (κ+1)) W (Collapsed W δ)) :
    AllGroundGames (D κ) W := by
  intro X hx ne A ha
  have hr := h.inclusion ((h.same _).mp (h.ranks hx))
  obtain ⟨δ,lt,hd⟩ := large X.rank hr
  obtain ⟨E,he⟩ := generic δ hd
  have p := h.pairs (fun _ he => ⟨he.1.1,he.2.1⟩) (trees δ hd)
  exact (p X hx ne A ha).win N h.model hd (h.inclusion hx) ne lt he

theorem final_of_capture (N : NeemanAtExtendibles)
    (large : UnboundedExtendibles W)
    (generic : ∀ δ, ExtendibleIn W δ → ∃ E, Collapsed W δ E)
    (trees : ∀ δ, ExtendibleIn W δ → HasPairs (D (κ+1)) W (Collapsed W δ))
    (ord : ∀ α : Ord, α.toZFSet ∈ W → α < θ)
    (capture : ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam →
      ∀ A : Z, IsPayoff W lam.toZFSet A → OD W A → A ∈ D κ) :
    FinalWorld W :=
  ⟨h.model,large,universal_of_capture (fun α hα => (h.same α).mp (ord α hα))
    capture (h.allGames N large generic trees)⟩

end DiagonalStage
end
end UniversalDet
