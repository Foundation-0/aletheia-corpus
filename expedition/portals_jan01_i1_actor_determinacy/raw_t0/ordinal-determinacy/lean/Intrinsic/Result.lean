import Intrinsic.Joint

/-! Section 18, collected for specialization to one fixed inner model. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

local notation "C" => CountableIn

structure Results (D : Z) : Prop where
  hit : ∀ {I U Y : Z}, IsMeasure D I U → Y ∈ D →
    (R D I U Y ↔ ∃ F ∈ D, IsFunc I (powers D Y) F ∧
      (∀ y ∈ Y, I.sep (fun i => y ∈ ev F i) ∈ U) ∧
      ∀ A ∈ D, IsFunc I (powers D Y) A → (∀ i ∈ I, ev A i ⊆ ev F i) →
        I.sep (fun i => (ev A i).Nonempty) ∈ U → ∃ y ∈ Y, I.sep (fun i => y ∈ ev A i) ∈ U)
  selector : ∀ {I U Y F : Z}, IsMeasure D I U → Wellorderable D Y →
    (FixedHit D I U Y F ↔ ∀ B ∈ U, ∀ f ∈ D, IsFunc B Y f → (∀ i ∈ B, ev f i ∈ ev F i) →
      ∃ y ∈ Y, AE U fun i => i ∈ B ∧ ev f i = y)
  empty : ∀ {I U : Z}, IsMeasure D I U → Witness D I U ∅ (graphOn I fun _ => ∅)
  unique : ∀ {I U Y F G : Z}, IsMeasure D I U → Witness D I U Y F → Witness D I U Y G →
    AE U fun i => ev F i = ev G i
  restrict : ∀ {I U Y F X : Z}, IsMeasure D I U → Witness D I U Y F → X ∈ D → X ⊆ Y →
    Witness D I U X (graphOn I fun i => ev F i ∩ X)
  image : ∀ {I U X Y F G : Z}, IsMeasure D I U → Witness D I U X F →
    X ∈ D → Y ∈ D → G ∈ D → Onto X Y G →
    Witness D I U Y (graphOn I fun i => im (ev F i) (ev G))
  square : ∀ {I U Y F : Z}, IsMeasure D I U → Witness D I U Y F → Y ∈ D →
    Witness D I U (prod Y Y) (graphOn I fun i => prod (ev F i) (ev F i))
  traces : ∀ {X : Z}, X ∈ D → Witness D (C D X) (quasi D X) X (graphOn (C D X) id)
  forward : ∀ {I U Y H Q P : Z}, IsMeasure D I U → Y ∈ D →
    IsMeasure D (prod I (C D Y)) H → Rows D I (C D Y) U H Q →
    Columns D I (C D Y) (quasi D Y) H P →
    JointDiag D I (C D Y) H Y ∧ Witness D I U Y (graphOn I (seen Y Q))
  backward : ∀ {I U Y F : Z}, IsMeasure D I U → Y ∈ D → Witness D I U Y F →
    ∃ H Q, IsMeasure D (prod I (C D Y)) H ∧
      (∀ i ∈ I, ev Q i = push D (C D Y) (quasi D (ev F i)) id) ∧
      Rows D I (C D Y) U H Q ∧ Second D I (C D Y) H (quasi D Y) ∧
      JointDiag D I (C D Y) H Y
  criterion : ∀ {X Y : Z}, X ∈ D → Y ∈ D →
    (Boundary.Square D (C D X) (C D Y) (quasi D X) (quasi D Y) ↔
      R D (C D X) (quasi D X) Y ∧ R D (C D Y) (quasi D Y) X)
  images : ∀ {X Y H Q P : Z}, X ∈ D → Y ∈ D → IsMeasure D (prod (C D X) (C D Y)) H →
    Rows D (C D X) (C D Y) (quasi D X) H Q → Columns D (C D X) (C D Y) (quasi D Y) H P →
    TaggedImage D X Y H
  construct : ∀ {X Y F G : Z}, X ∈ D → Y ∈ D →
    Witness D (C D X) (quasi D X) Y F → Witness D (C D Y) (quasi D Y) X G →
    ∃ H Q P, IsMeasure D (prod (C D X) (C D Y)) H ∧
      (∀ i ∈ C D X, ev Q i = push D (C D Y) (quasi D (ev F i)) id) ∧
      (∀ t ∈ C D Y, ev P t = push D (C D X) (quasi D (ev G t)) id) ∧
      Rows D (C D X) (C D Y) (quasi D X) H Q ∧
      Columns D (C D X) (C D Y) (quasi D Y) H P ∧ TaggedImage D X Y H
  intersection : ∀ {X Y : Z}, X ∈ D → Y ∈ D → X ⊆ Y →
    Witness D (C D Y) (quasi D Y) X (graphOn (C D Y) fun t => t ∩ X) ∧
    (Disintegrates D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) ↔
      R D (C D X) (quasi D X) Y)
  columns : ∀ {I Y H : Z}, I ∈ D → Wellorderable D I → Y ∈ D →
    IsMeasure D (prod I (C D Y)) H → Second D I (C D Y) H (quasi D Y) →
    JointDiag D I (C D Y) H Y →
    ∃ P ∈ D, IsFunc (C D Y) (measures D I) P ∧
      ∀ E ∈ powers D (prod I (C D Y)), E ∈ H ↔
        (C D Y).sep (fun t => I.sep (fun i => pair i t ∈ E) ∈ ev P t) ∈ quasi D Y
  oneSided : ∀ {I U Y : Z}, IsMeasure D I U → Wellorderable D I → Y ∈ D →
    (Boundary.Square D I (C D Y) U (quasi D Y) ↔ R D I U Y)

theorem results (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Results D where
  hit := literal_hit m
  selector := fixedHit_iff_partial m
  empty := empty_witness m
  unique := fun u w g => w.unique g m u
  restrict := fun u w => w.subset m u
  image := fun u w => w.image m u
  square := fun u w => w.square m u
  traces := fun hx => identity m hx (quasi_ultra m dc ta hx)
  forward := by
    intro I U Y H Q P u hy h q p
    have v := quasi_ultra m dc ta hy
    have j := p.jointDiag m (dom u) hy v h
    exact ⟨j,witness_of_rows m u hy v h q (p.second m v.measure (dom u)) j⟩
  backward := inclusion_rows m dc ta
  criterion := twohit m dc ta
  images := every_law m dc ta
  construct := both_sums m dc ta
  intersection := fun hx hy s => ⟨intersection_witness m hx hy s (quasi_ultra m dc ta hy),
    nested m dc ta hx hy s⟩
  columns := reverse_sections m dc ta
  oneSided := onehit m dc ta

end
end UniversalDet.Intrinsic
