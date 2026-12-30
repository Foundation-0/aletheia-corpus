module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationSum
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.FiniteDense
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.Completeness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
theorem filtrationDist_self (x : Fil L) : filtrationDist x x = 0 := FilDistance.filtrationDist_self x
theorem filtrationDist_comm (x y : Fil L) : filtrationDist x y = filtrationDist y x := by simp only [filtrationDist, add_comm]
theorem filtrationDist_triangle (x y z : Fil L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z := FilDistance.filtrationDist_triangle x y z
theorem eq_of_filtrationDist {x y : Fil L} (h : filtrationDist x y = 0) : x = y := FilDistance.eq_of_filtrationDist h
instance instMetricSpace : MetricSpace (Fil L) where
  dist := filtrationDist
  dist_self := filtrationDist_self
  dist_comm := filtrationDist_comm
  dist_triangle := filtrationDist_triangle
  eq_of_dist_eq_zero := eq_of_filtrationDist
theorem dist_def (x y : Fil L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (ell x y r + ell y x r)) := rfl
theorem dist_sq (x y : Fil L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂law2 x y := filtrationDist_sq x y
theorem integral_d1_le (x y : Fil L) : Integrable (fun a => ValLat.d1 (x.step a) (y.step a)) ∧
    ∫ a, ValLat.d1 (x.step a) (y.step a) ≤ √(mass L) * dist x y :=
  ⟨FilDistance.integrable_d1 x y, FilDistance.integral_d1_le x y⟩
theorem exists_finite_steps (x : Fil L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Fil L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := FilDistance.exists_finite_steps x hε
theorem dense_finite_steps : Dense {x : Fil L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (exists_finite_steps x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem complete : CompleteSpace (Fil L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (FilDistance.exists_lim_fil u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem exists_subseq_step {x : ℕ → Fil L} {y : Fil L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ValLat.d1 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FilDistance.exists_subseq_step (tendsto_iff_dist_tendsto_zero.1 h)
end Fil

end AbcFoundations
