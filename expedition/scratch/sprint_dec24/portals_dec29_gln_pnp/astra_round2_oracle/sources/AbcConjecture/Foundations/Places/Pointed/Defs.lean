module

public import AbcConjecture.Foundations.Places.ModelNorms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

structure PModel where
  J : SysFun Name
  Δ : ℕ → SysFun Name
  M : FiniteLengthSystem.{0} ℚ
  F : LeveledPartitionParty Name → M.F
  model : IsModel LeveledPartitionParty.Plus J Δ
  rep : Rep LeveledPartitionParty.Plus J M F
  gen : ∀ (ι : Type) [Fintype ι], M.WordClosure (stepsOf LeveledPartitionParty.Plus F) ι = Set.univ
  prod : ProductLaw LeveledPartitionParty.Plus F
  add : ∀ I I' (x x' : LeveledPartitionParty Name), x.IsOn I → x'.IsOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : LeveledPartitionParty Name), x.IsOn I → F (x.lift ϱ I) = (ϱ • F (LeveledPartitionParty.F (fine I))) ⊞₂ F x
  lift_dist : ∀ (ϱ : ℝ≥0) I (x x' : LeveledPartitionParty Name), x.IsOn I → x'.IsOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def ModelOn.IsPointed (m : ModelOn Name) (J : SysFun Name) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ) (I : Finset Name),
    s.Valid LeveledPartitionParty.Plus → s.IsSystemOn I →
      Tendsto (fun ϱ : ℝ => joinDeg m.F (s.mapLeveledPartitionParty (LeveledPartitionParty.lift ϱ I))) atTop (𝓝 (J s))

end AbcFoundations
