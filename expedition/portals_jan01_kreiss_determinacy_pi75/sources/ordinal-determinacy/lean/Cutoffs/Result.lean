import Cutoffs.Consequences

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

local notation "C" => CountableIn

/-- Section 19 in one transitive universe. Each field is a conclusion.
No part of this conjunction is used as a premise to prove another endpoint. -/
structure Results (D : Z) : Prop where
  words : ∀ {γ ν : Ord}, ν.toZFSet ∈ D → 2 ≤ γ → γ ≤ ν →
    (Compares D (sequences D γ.toZFSet) (sequences D ν.toZFSet) ↔
      ImageOf D (sequences D γ.toZFSet) ν.toZFSet)
  binary : ∀ {ν : Ord} {K : Z}, ν.toZFSet ∈ D → 2 ≤ ν → Theta D K →
    (Compares D (sequences D (2 : Ord).toZFSet) (sequences D ν.toZFSet) ↔ ν.toZFSet ∈ K)
  principal : ∀ {X Y F G : Z}, X ∈ D → Y ∈ D → F ∈ D → Onto X Y F → G ∈ D → Onto Y X G →
    ∃ Q P, Coupling D (C D X) (C D Y) (quasi D X) (quasi D Y) Q P ∧
      PointRows D X Y F Q ∧ PointRows D Y X G P
  projection : ∀ {β τ : Ord}, β.toZFSet ∈ D → τ.toZFSet ∈ D → β < τ →
    Boundary.Projects D (C D β.toZFSet) (C D τ.toZFSet)
      (quasi D β.toZFSet) (quasi D τ.toZFSet) (fun s => s ∩ β.toZFSet)
  measurable : ∀ {β τ : Ord}, Measurable D β → CardinalIn D τ → β < τ → Excluded D β τ
  theta : ∃! δ : Ord, Theta D δ.toZFSet
  finiteTheta : ∀ {δ β τ : Ord}, Theta D δ.toZFSet → ∀ n : ℕ, FiniteNext D δ n β →
    CardinalIn D τ → β < τ → Excluded D β τ
  finite : ∀ {X : Z} {δ β τ : Ord}, X ∈ D → Two X → ImageOf D X (sequences D X) →
    Cutoff D X δ.toZFSet → ∀ n : ℕ, FiniteNext D δ n β →
      CardinalIn D τ → β < τ → Excluded D β τ
  finiteIndices : ∀ {δ : Ord}, δ.toZFSet ∈ D → ∀ i ∈ omegaZ, ∃! β : Ord, SuccessorGraph D δ i β
  arithmetic : ∀ {X : Z} {δ β : Ord}, X ∈ D → Two X → ImageOf D X (sequences D X) →
    Cutoff D X δ.toZFSet → ∀ n : ℕ, FiniteNext D δ n β →
      CardinalIn D β ∧ Ordinal.omega0 < β ∧ UncountableCofinality D β.toZFSet ∧
      NoSmallWords D β.toZFSet ∧
      ∀ ν : Ord, Next D β ν → ¬ ImageOf D (sequences D β.toZFSet) ν.toZFSet
  positions : ∀ {I U L K F : Z}, IsMeasure D I U → L ∈ D → L.IsOrdinal → OmegaOne D K →
    Intrinsic.Witness D I U L F →
    (∀ x ∈ L, AE U fun i => ev F i ∩ x ∈ C D L) →
      (AE U fun i => ∃ B, OrderType D (ev F i) B ∧ B ⊆ K) ∧
        (L.Nonempty → ImageOf D (prod I K) L)
  nextcount : ∀ {β ν : Ord}, CardinalIn D β → Ordinal.omega0 < β → Next D β ν →
    Intrinsic.R D (C D β.toZFSet) (quasi D β.toZFSet) ν.toZFSet →
      ImageOf D (sequences D β.toZFSet) ν.toZFSet
  cutoff : ∀ {X : Z}, X ∈ D → ∃! δ : Ord, Cutoff D X δ.toZFSet
  wordcount : ∀ {X K L : Z}, X ∈ D → Two X → ImageOf D X (sequences D X) →
    Cutoff D X K → L ∈ D → L.IsOrdinal → L.Nonempty →
      (Intrinsic.R D (C D X) (quasi D X) L ↔ L ∈ K)
  covercount : ∀ {β ν : Ord} {U F : Z}, CardinalIn D β → Ordinal.omega0 ≤ β → Next D β ν →
    IsMeasure D β.toZFSet U → F ∈ D → IsFunc β.toZFSet (powers D ν.toZFSet) F →
    (∀ y ∈ ν.toZFSet, AE U fun i => y ∈ ev F i) →
    (∀ x ∈ ν.toZFSet, AE U fun i => ∃ j ∈ β.toZFSet, Emb D (ev F i ∩ x) j) → False

theorem results (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Results D where
  words := words m dc ta
  binary := real_words m dc ta
  principal := principal_both m dc ta
  projection := projection m dc ta
  measurable := measurable m dc ta
  theta := theta_ordinal m
  finiteTheta := finite_theta m dc ta
  finite := finite_cutoff m dc ta
  finiteIndices := fun hd _ => finite_index m hd
  arithmetic := finite_arithmetic m dc
  positions := positions m
  nextcount := hit_next m dc ta
  cutoff := cutoff_ord m
  wordcount := word_hit m dc ta
  covercount := graph_covercount m

end
end UniversalDet.Cutoffs
