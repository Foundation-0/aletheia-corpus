import Standard.Result

namespace UniversalDet.StandardTests
open ZFSet Standard Limit Foundations Integration Expanded Unified Boundary
variable {Ω : Cardinal.{0}} {W D K A : Z} {κ δ : Ord}

example : StructureVopenka Ω ↔ Ω.IsInaccessible ∧
    ∀ A : Z, (A ⊆ vonNeumann Ω.ord ∧ A.card = Ω ∧ ∀ x ∈ A, ∃ M : Model,
      (M.domain.Nonempty ∧ M.rel ⊆ prod M.domain M.domain ∧ M.mark ⊆ M.domain) ∧
        pair M.domain (pair M.rel M.mark) = x) →
      ∃ M N : Model, M.code ∈ A ∧ N.code ∈ A ∧ M ≠ N ∧ ∃ j : Z → Z,
        (∀ x ∈ M.domain, j x ∈ N.domain) ∧
        (∀ x ∈ M.domain, ∀ y ∈ M.domain, j x = j y → x = y) ∧
        ∀ (n : ℕ) (p : Form (Fin n)) (v : Fin n → Z), InModel M.domain v →
          (M.truth p v ↔ N.truth p (j ∘ v)) := Iff.rfl

example : StructureVopenka Ω → Vopenka Ω := to_predicate
example : Vopenka Ω → StructureVopenka Ω := from_predicate
example : StructureVopenka Ω ↔ Ω.IsInaccessible ∧
    ∀ S : Z → Prop, ∃ κ : Ord, κ < Ω.ord ∧ κ.card.ord = κ ∧
      ∀ η > κ, η < Ω.ord → ∃ ζ < Ω.ord, ∃ j : Z → Z,
        Elementary S (vonNeumann η) (vonNeumann ζ) j ∧
        (∀ α < κ, j α.toZFSet = α.toZFSet) ∧ η.toZFSet ∈ j κ.toZFSet := structure_iff

example (h : Ω.IsInaccessible) :
    StructureVopenka Ω ↔ ∀ A : Z, A ⊆ vonNeumann Ω.ord →
      ∃ k : Cardinal.{0}, k < Ω ∧ ∀ η : Ord, k.ord < η → η < Ω.ord →
        ∃ ζ : Ord, η < ζ ∧ ζ < Ω.ord ∧ ∃ j : Z → Z, graphOn (vonNeumann η) j ∈ vonNeumann Ω.ord ∧
          Embeds (actual (vonNeumann η) (· ∈ A)) (actual (vonNeumann ζ) (· ∈ A)) j ∧
          ((∀ α < k.ord, j α.toZFSet = α.toZFSet) ∧ j k.ord.toZFSet ≠ k.ord.toZFSet) ∧
            η < (j k.ord.toZFSet).rank := proposition7 h

example (m : ModelsZF W) : Extendible W κ ↔ ExtendibleIn W κ := extendible_iff m
example (m : ModelsZF W) : SmallEmbedding W δ ↔
    Ordinal.omega0 < δ ∧ CardinalIn W δ ∧
      ∀ η > δ, η.toZFSet ∈ W → ∀ a ∈ rankIn W η,
        ∃ θ < δ, ∃ α < θ, ∃ b ∈ rankIn W θ, ∃ j : Z → Z,
          graphOn (rankIn W (θ+1)) j ∈ W ∧
          Elementary (fun _ => False) (rankIn W (θ+1)) (rankIn W (η+1)) j ∧
          (∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧ j α.toZFSet = δ.toZFSet ∧ j b = a := small_iff m
example (m : ModelsZF W) : Extendible W κ → SmallEmbedding W κ := extendible_small m
example (m : ModelsZF W) : CardinalCode.Many W ↔ ManySmall W := class_test m
example (j : Joint Ω D K W) : ManySmall W ∧
    ∀ δ, ExtendibleIn W δ → Extendible W δ ∧ SmallEmbedding W δ := use_in_restoration j

example : ∀ {Ω : Cardinal.{0}}, StructureVopenka Ω →
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Expanded.Binary D ∧
      OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a := @Standard.paper

end UniversalDet.StandardTests
