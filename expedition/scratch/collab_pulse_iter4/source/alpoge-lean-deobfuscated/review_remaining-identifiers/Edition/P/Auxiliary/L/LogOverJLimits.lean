/- Reading edition
Shows log J divided by J tends to zero along the ultrafilter, hence (sJ + k log J)/J
converges to s for all real s and k.
-/

module
public import P.Auxiliary.A.AdmissiblePathPairAsymptotics
public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
public import P.Auxiliary.S.SignTableDiagonalApproxHardness

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ScaleAsymptotics
open GrowthScale
variable {R : GrowthScale}

theorem tendsto_log_J_div_J2 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (R.hIndexJ.mono_left R.hU)

theorem tendsto_linear_log_div_J (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_log_J_div_J2 (R := R)).const_mul k |>.const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' (((R.hIndexJ.mono_left R.hU).eventually_gt_atTop 0).mono fun i hi => ?_)
  field_simp

end AuxiliaryTheory.GrowthScaleModels.ScaleAsymptotics
