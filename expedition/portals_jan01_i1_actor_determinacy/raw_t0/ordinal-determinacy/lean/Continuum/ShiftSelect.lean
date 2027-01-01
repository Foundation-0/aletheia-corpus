import Continuum.ShiftScale
import Continuum.ChooseLevel

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet
open UniversalDet.Stages (Series Data Background Table Over over_iff)
variable {S : Series} {φ : Form (Fin 1)} {P R Y t : Z}

def Tag (M b x d : Z) :=
  (Diagram.Bit M b ∧ Step x d) ∨ (¬ Diagram.Bit M b ∧ Stages.Vacant d)

theorem tag_code (b x d : ι) :
    Expressible (fun W v => Tag W (v b) (v x) (v d)) := by
  unfold Tag Step Stages.Vacant
  apply Expressible.disj
  · exact (Diagram.bit_code _).conj (by firstOrder)
  exact (Diagram.bit_code _).neg.conj (by firstOrder)

theorem tag_iff : Tag M b ι₀ D ↔ D = (flag (Diagram.Bit M b) i).toZFSet := by
  by_cases h : Diagram.Bit M b
  · simp only [Tag, flag, h, ite_true, true_and, not_true_eq_false, false_and,
      or_false, step_ordinal]
  rw [flag,ite_eq_right h,Ordinal.toZFSet_zero]
  simp only [Tag,h,false_and,not_false_eq_true,true_and,false_or]
  exact ⟨fun z => ZFSet.ext fun x => iff_of_false (fun w => z ⟨x,w,rfl⟩) (notMem_empty _),
    by rintro rfl ⟨x,q,_⟩; exact notMem_empty _ q⟩

def Moves (M H I P R t K D b x y z : Z) :=
  (I = y ∧ Over M H x (fun _ _ _ B _ => K = B) ∧ Seed.Chosen M P R t K D) ∨
  (I = z ∧ Over M H x (fun _ _ A _ _ => K = A) ∧
    Over M H y (fun _ _ _ B _ => Tag M b B D)) ∨
  (Step z I ∧ Over M H y (fun _ _ _ B _ => K = B) ∧ Seed.Chosen M P R t K D)

def Select (φ : Form (Fin 1)) (M H I P R t K D : Z) :=
  (Stages.Vacant I ∧ Long.startAt φ M K ∧ Seed.Chosen M P R t K D) ∨
  (Limit.NoLast I ∧ Stages.StepOrdinal M H I P R t K ∧ Seed.Chosen M P R t K D) ∨
  (∃ b ∈ M, ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, Scale M b x ∧ Step x y ∧ Step y z ∧
    Moves M H I P R t K D b x y z)

theorem moves_code (h i p r t k d b x y z : ι) :
    Expressible (fun W v => Moves W (v h) (v i) (v p) (v r) (v t) (v k) (v d)
      (v b) (v x) (v y) (v z)) := by
  unfold Moves Step
  apply Expressible.disj
  · apply Expressible.conj (by firstOrder)
    apply Expressible.conj
    · openStage; firstOrder
    · apply Seed.chosen_code
  apply Expressible.disj
  · apply Expressible.conj (by firstOrder)
    apply Expressible.conj
    · openStage; firstOrder
    · openStage; apply tag_code
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · openStage; firstOrder
  · apply Seed.chosen_code

theorem select_code (φ : Form (Fin 1)) (h i p r t k d : ι) :
    Expressible (fun W v => Select φ W (v h) (v i) (v p) (v r) (v t) (v k) (v d)) := by
  unfold Select Stages.Vacant Limit.NoLast Step
  apply Expressible.disj
  · apply Expressible.conj (by firstOrder)
    exact (Long.start_code _ _).conj (Seed.chosen_code _ _ _ _ _)
  apply Expressible.disj
  · apply Expressible.conj (by firstOrder)
    exact (Stages.stepOrdinal_code _ _ _ _ _ _).conj (Seed.chosen_code _ _ _ _ _)
  iterate 4 apply Expressible.bound
  apply Expressible.conj
  · apply scale_code
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply moves_code

end
end CanonicalContinuum.Flat.Shift
