import Literature.Seeds
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


/-- Conditional kernels for a prescribed marginal V. -/
def Represents (D K U V F : Z) :=
  Family D K K F ∧ ∀ A ∈ powers D K, A ∈ V ↔ AE U fun i => A ∈ ev F i

def choices (D K U V : Z) := (powers D (prod K (measures D K))).sep fun F =>
  IsFunc K (measures D K) F ∧ ∀ A ∈ powers D K, A ∈ V ↔ AE U fun i => A ∈ ev F i

theorem choice_iff : F ∈ choices D K U V ↔ Represents D K U V F := by
  rw [choices,mem_sep,mem_powers]
  exact ⟨fun t => ⟨⟨t.1.1,t.2.1⟩,t.2.2⟩,fun t => ⟨⟨t.1.1,t.1.2.1⟩,t.1.2,t.2⟩⟩

theorem choices_old (m : ModelsZF D) (u : IsMeasure D K U) (v : IsMeasure D K V) :
    choices D K U V ∈ D := by
  have d := dom u
  have p := m.power _ d
  have r := measures_internal m d
  have a := u.internal
  have b := v.internal
  apply Rel.sep m (m.power _ (m.product d r))
  uniform

theorem exists_choice (m : ModelsZF D) (u : IsMeasure D K U) (v : IsMeasure D K V) :
    (choices D K U V).Nonempty := by
  have a := v.internal
  refine ⟨graphOn K (fun _ => V),choice_iff.mpr
    ⟨family_graph m (dom u) (by model) (fun _ _ => v),fun A _ => ?_⟩⟩
  exact (AE.const u).symm.trans (AE.congr u fun _ e => by rw [ev_graph e])

def Drops (D K U F G : Z) :=
  AE U fun i => Before D K (quasi D (powers D K)) (ev G i) (ev F i)

def steps (D K U Y : Z) :=
  (prod Y Y).sep fun z => Drops D K U (left z) (right z)

theorem steps_old (m : ModelsZF D) (u : IsMeasure D K U) (y : Y ∈ D) :
    steps D K U Y ∈ D := by
  have k := dom u
  have q := quasi_mem m (m.power _ k)
  have r : traces D K ∈ D := countable_in m (m.power _ k)
  have zero := m.empty
  have v := u.internal
  have l : Fn D left := by unfold left; model
  have b : Fn D right := by unfold right; model
  apply Rel.sep m (m.product y y)
  unfold Drops Before comparisonSet earlier Least Hits
  uniform

theorem step_iff : pair F G ∈ steps D K U Y ↔ F ∈ Y ∧ G ∈ Y ∧ Drops D K U F G := by
  simp only [steps,mem_sep,pair_mem_prod,left_pair,right_pair,and_assoc]

end ComparisonStep

end
end UniversalDet.Literature
