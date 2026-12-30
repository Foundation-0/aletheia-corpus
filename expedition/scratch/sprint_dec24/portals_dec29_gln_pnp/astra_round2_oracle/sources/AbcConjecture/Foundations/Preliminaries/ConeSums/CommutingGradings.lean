module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations
open HCone

theorem HCone.exists_flatCone_of_par {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {J : Type*} {x x' : J → X}
    (opp : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, Par (x i) (x' i) (x j) ∧ Par (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, FlatCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Par (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, Par (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → Par y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, box_zero 0, fun j => par_zero _ _, fun j => par_zero _ _, fun z _ => by simp [Par]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', opp_smul h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).smul_left a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', kz⟩
    obtain ⟨h₁, h₂⟩ := opp_box k h (kz y hy) (kz y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => Par.box (opp j) (hy j) (hw j), fun j => Par.box (opp j) (hy' j) (hw' j),
      fun z h => h₂ z (kz z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact Par.inner_box_left_of_parallel h (hz y hy) (hz w hw)
  · exact ⟨x' j, opp j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (box_comm _ _).trans (opp j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem Fil.Comm.exists_flatCone {L : Type*} [RkLat L] {J : Type} {x x' : J → Fil L} (h : Fil.Comm x x') :
    ∃ 𝒦 : Set (Fil L), FlatCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Fil.Keeps (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := HCone.exists_flatCone_of_par (x := x) (x' := x') h.opp fun i j =>
    ⟨((h.opp i).keeps_iff _).1 (h.keeps i j).1, ((h.opp i).keeps_iff _).1 (h.keeps i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.opp j).keeps_iff y).2 (h₃ j y hy)⟩

end AbcFoundations
