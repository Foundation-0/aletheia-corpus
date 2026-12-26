/- Reading edition
Specializes the general existence criterion for plain limit data to degree constant 2000
using a uniform upper bound on scale thresholds for n ≤ m.
-/

import P.Arithmetic.A.AssemblyOfLimitAndFrobeniusEstimates
import P.Arithmetic.V.VanishingThresholdsAndAbcReductions

noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory

def scaleThresholdLeUniformBound : Prop := ∀ n m : ℕ, n ≤ m → LatticeExpr 2000 n ≤ importedAuxiliaryConstant m

def plainLimitDataAboveUniformBound : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (importedAuxiliaryConstant m : ℝ) ≤ J →
    ∃ W : Setup2 d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = exponentialParameterOffset 2000 n ∧ W.C =
        parameterProductMaximum 2000 n ∧ W ∈ {W : Setup2 d n | tThreshold ≤ W.t}

theorem uniform_limit_data_of_threshold_le (hW : plainLimitDataAboveThreshold) (hF : scaleThresholdLeUniformBound) :
    plainLimitDataAboveUniformBound := by
  intro A d hd n m J hnm hJ
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) hJ

end ArithmeticCore.E
