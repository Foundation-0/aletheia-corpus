module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Cancellation
public import AbcConjecture.Foundations.WittJets.LevelOperators.Contact
import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.FiberSymmetry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
def phT (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (Kb p)ˣ) : Ω.F :=
  ofUnit ((X.nl a).tor p D t)⁻¹ • X.ζ (ph i a b s)
def BaseRel (i a b : ℕ) : Prop :=
  Sim p (ι := {q : (Kb p)ˣ × (Kb p)ˣ // (q.1 : Kb p) + q.2 = 1})
    (fun D q => X.a (basisShear a (eA b)) • X.phT i a b (-1) D q.1.1) fun D q => X.phT i a b 1 D q.1.2

theorem moduleWeightFixedProperty_ph_zero {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.ModuleWeightFixedProperty (Finsupp.single a 1) (ph 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.ModuleWeightFixedProperty (Finsupp.single a 1) (ph 0 a b 1) := ⟨1, .of_forall fun D _ => PlaneCurves.fp_Phi X h D⟩
  have moved := one.map (grMap_diagonalUnit u b _) (.inl (PlaneCurves.fg_planeModule 0 1))
  rwa [PlaneCurves.mv_diagUnit_ph h, one_mul] at moved
theorem baseRel_zero {a b : ℕ} (h : a ≠ b) : X.BaseRel 0 a b :=
  ⟨6, .of_forall fun D q => PlaneCurves.near_base X h D q.2⟩
end ExactModuleSystem

end AbcFoundations.WittJets
