namespace Test
noncomputable section

/-- The currently accepted exact lower bound. -/
def currentRecordKappa : ℝ := (5872578967643 : ℝ) / 6012138051253

/-- The candidate's exact rational lower bound. -/
def candidateKappa : ℝ := (48589516433372288017597225932430353474289050251248250443426711171002023729112131003826857255518080504794378162566965413 : ℝ) / 49744104714774682397606816704791650584093483883110951064334109852018996837048268289723060266909769932106186307558159221

end
noncomputable section
open Distinct67.FullBasis

theorem score_eq : candidateKappa = (score : ℝ) := by
  unfold candidateKappa score
  push_cast
  rfl

theorem candidate_strict_improvement :
    currentRecordKappa < candidateKappa := by
  norm_num [currentRecordKappa, candidateKappa]

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T) := by
  rw [score_eq]
  exact (windows _root_.riemannHypothesis).1

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T := by
  rw [score_eq]
  exact (windows _root_.riemannHypothesis).2
end
end Test
