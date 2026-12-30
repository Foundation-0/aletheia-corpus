module

public import AbcConjecture.Foundations.JetTheory.BandLaw.Products
public import AbcConjecture.Foundations.JetTheory.BandLaw.Distribution
import AbcConjecture.Foundations.JetTheory.GradedPoints.Invariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}
theorem exists_invMember (h : Par p η l) (hG : Good D η l j G) : Nonempty (InvMember D η l G) := by
  obtain ⟨T⟩ := exists_grTower W.mass (finitaryGLAction W j) (StandardFrameSum G) fun g => (eventually_act_Vd_eq h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (GradedPoints.preMember T h hG).exists_bands T.mass
  exact ⟨T, Z, hF, hH⟩

end AbcFoundations.JetTheory
