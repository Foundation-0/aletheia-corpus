module

public import AbcConjecture.Foundations.Heights.Variables.Sizes
public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Statement.RingIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.TripleIsometry
open Regime
variable {R : Regime}

theorem tendsto_log_div : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_J

theorem tendsto_rate (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_log_div (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [ShearDivision.eventually_J_pos] with i hJ
  field_simp

variable {A B : IntVariableSeq} {x y : ℕ → ℝ}

end AbcFoundations.Heights.TripleIsometry
