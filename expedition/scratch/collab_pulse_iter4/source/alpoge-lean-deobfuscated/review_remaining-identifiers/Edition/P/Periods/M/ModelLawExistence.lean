/- Reading edition
Proves that every covering datum admits a compatible lattice model, by constructing a
period structure and verifying the required action properties.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.T.ThetaUniformizationPeriodRepresentation

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 AbelianVarietyGalois CategoryTheory AlgebraicGeometry

theorem law_exists : LawExists := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, hEmbedMem, hEmbedEq, hact⟩ := LawExists.exists_period_representation4 hu Z
  obtain ⟨Y, hY⟩ := X.exists_compatible_system
  refine ⟨Y, hY.period.trans hEmbedMem, fun a => ?_, fun σ a a' => ?_⟩
  · rw [ArithmeticThetaSystem.mem_periodLattice_iff5]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hEmbedEq ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [hEmbedEq]
        convert h using 2
        ext <;> simp [localShiftPoint, withTensor]
      · ext <;> simp [localShiftPoint, withTensor]
  · rw [hY.actionIff, ThetaCoordinateUniformization.HasLabelSymmetry, ← hact, hEmbedEq]
    exact ⟨fun h => (congrArg CoordinateFamily.schemeHom h).symm, fun h => CoordinateFamily.ext h.symm⟩

end PeriodLatticeRealization.ConcreteEstimates
