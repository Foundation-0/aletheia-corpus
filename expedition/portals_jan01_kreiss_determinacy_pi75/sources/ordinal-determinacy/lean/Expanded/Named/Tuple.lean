import Expanded.Named.Ranks

/-! The same rank formula and finite tuple work in the forward direction.
In reverse the syntax is fixed and relativized, and just the rank ordinal
is added to the original tuple. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing OrdinalDefinition
variable {D W B K : Z} {Ω : Cardinal.{0}} {n : ℕ} {η : Ord} {v : Fin n → Z}
  {φ : Form (Option (Fin n))}

theorem reflect_tuple (w : Construction.Witness D W) (hb : B ∈ W) (hv : InModel W v)
    (p : ∀ Y ∈ W, Holds W φ (bindVar Y v) ↔ Y = B) :
    ∃ η : Ord, η.toZFSet ∈ W ∧ B ∈ rankIn W η ∧ InModel (rankIn W η) v ∧
      ∀ Y ∈ rankIn W η, Holds (rankIn W η) φ (bindVar Y v) ↔ Y = B := by
  have m := w.world.1.1
  obtain ⟨η,hη,hh,el⟩ := reflects w (m.pair _ hb _ (tuple_mem m hv))
  have tr := rankIn_trans m.trans η
  have b := tr _ hh (show B ∈ ({B,ZFSet.range v} : Z) by simp)
  have z := tr _ hh (show ZFSet.range v ∈ ({B,ZFSet.range v} : Z) by simp)
  have env : InModel (rankIn W η) v := fun j => tr _ z (mem_range.mpr ⟨j,rfl⟩)
  refine ⟨η,hη,b,env,?_⟩
  intro y hy
  exact (Limit.cut_holds el φ _ (env.cons hy)).trans (p _ (rankIn_iff.mp hy).1)

def fromRank (φ : Form (Option (Fin n))) : Form (Option (Option (Fin n))) :=
  onRank (.conj (.ex (.eq none (some none))) φ)

theorem lift_tuple (m : ModelsZF W) (hη : η.toZFSet ∈ W) (hb : B ∈ rankIn W η)
    (hv : InModel (rankIn W η) v)
    (p : ∀ Y ∈ rankIn W η, Holds (rankIn W η) φ (bindVar Y v) ↔ Y = B) :
    ∀ Y ∈ W, Holds W (fromRank φ) (bindVar Y (bindVar η.toZFSet v)) ↔ Y = B := by
  intro Y hY
  have e : InModel W v := fun j => (rankIn_iff.mp (hv j)).1
  rw [fromRank,onRank_iff m hη hY _ _ e]
  change ((∃ x ∈ rankIn W η, x = Y) ∧ Holds (rankIn W η) φ (bindVar Y v)) ↔ _
  constructor
  · rintro ⟨⟨_,h,rfl⟩,a⟩
    exact (p _ h).mp a
  rintro rfl
  exact ⟨⟨_,hb,rfl⟩,(p _ hb).mpr rfl⟩

theorem rank_iff_internal (r : Integration.Joint Ω D K W) :
    OverRank D W B ↔ Internal W B :=
  (rank_iff r).symm.trans (internal_unrestricted r)

end
end UniversalDet.Expanded.Named
