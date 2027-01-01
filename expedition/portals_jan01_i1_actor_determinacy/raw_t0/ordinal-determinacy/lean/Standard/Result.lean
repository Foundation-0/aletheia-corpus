import Standard.Internal
import Standard.Paper
import Foundations.Closed

namespace UniversalDet.Standard
noncomputable section
open ZFSet Order Limit Foundations
variable {M : Z} {δ β : Ord}

def ManySmall (M : Z) :=
  ∀ i : Ord, i.toZFSet ∈ M → ∃ δ > i, SmallEmbedding M δ

theorem many_iff (m : ModelsZF M) : ManySmall M ↔ UnboundedSupercompacts M := by
  constructor
  · intro h i a
    obtain ⟨δ,l,t⟩ := h i a
    exact ⟨δ,l,(small_iff m).mp t⟩
  intro h i a
  obtain ⟨δ,l,t⟩ := h i a
  exact ⟨δ,l,(small_iff m).mpr t⟩

theorem class_test (m : ModelsZF M) : CardinalCode.Many M ↔ ManySmall M :=
  (CardinalCode.many m).trans (many_iff m).symm

theorem extendible_small (m : ModelsZF M) (d : Extendible M δ) : SmallEmbedding M δ :=
  (small_iff m).mpr (supercompact_of_extendible m ((extendible_iff m).mp d))

theorem unbounded_small (m : ModelsZF M) (u : UnboundedExtendibles M) : ManySmall M :=
  (many_iff m).mpr (unbounded_supercompacts m u)

theorem use_at_rank (m : ModelsZFC M) (h : SmallEmbedding M δ) :
    ModelsZFC (rankIn M δ) ∧ Iteration.RegularBound M δ ∧
    ∀ β < δ, ∀ a ∈ M, ∃ α < δ, β < α ∧ Ordinal.omega0 < α ∧ IsSuccLimit α ∧
      ∃ η < δ, α < η ∧ ∃ ζ > δ, ∃ j : Z → Z,
        Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j ∧
        j α.toZFSet = δ.toZFSet ∧ j (rankIn M α) = rankIn M δ ∧
        (∀ x ∈ M, x.rank < α → j x = x) ∧
        ∃ b ∈ rankIn M η, j b = a := by
  have t := (small_iff m.1).mp h
  exact ⟨Magidor.zfc m t,Magidor.regular m.1 t,fun _ l _ a => Magidor.reflect m.1 t l a⟩

theorem use_in_restoration {Ω : Cardinal.{0}} {D K W : Z} (j : Integration.Joint Ω D K W) :
    ManySmall W ∧ ∀ δ, ExtendibleIn W δ → Extendible W δ ∧ SmallEmbedding W δ :=
  ⟨unbounded_small j.zfc.1 j.exteriorLarge,fun _ h =>
    ⟨(extendible_iff j.zfc.1).mpr h,(small_iff j.zfc.1).mpr (supercompact_of_extendible j.zfc.1 h)⟩⟩

theorem use_in_external (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (h : ManySmall M) :
    Bound.Uniform (Berkeley.N M).carrier M ∧ AllGroundGames (Berkeley.N M).carrier M ∧
      Construction.Comparisons (Berkeley.N M).carrier M ∧ Companion.Tests (Berkeley.N M).carrier M :=
  Foundations.Closed.games m cnt ((many_iff m.1).mp h)

end
end UniversalDet.Standard
