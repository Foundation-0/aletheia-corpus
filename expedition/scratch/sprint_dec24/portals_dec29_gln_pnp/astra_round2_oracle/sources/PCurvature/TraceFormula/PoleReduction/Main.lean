import PCurvature.TraceFormula.PoleReduction.DworkFrobeniusConvergence
import PCurvature.TraceFormula.PoleReduction.Parametrix

namespace PCurvatureTheory.Trace
open scoped PowerSeries
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [Fintype ι] [DecidableEq ι] {S : Sys K ι}

theorem IsFrobenius.solvable {Q : ℕ} {g g' : Matrix ι ι K⟦X⟧} (h : IsFrobenius S Q g) (inv : g * g' = 1)
    (bounded : ∃ b, ∀ i j k, ‖PowerSeries.coeff k (g' i j)‖ ≤ b) : Solvable S :=
  bounded.elim fun _ => Poles.solvable_of_frobenius h inv

theorem exists_parametrix (hq : Unital S.q) (apart : Apart S.q) (tame : S.Tame) (solvable : Solvable S) :
    ∃ (h : Module.End K (ι → K⟦X⟧)) (c : ℕ), Banded S.q h ∧ ∀ n f, (∀ i, f i ∈ poles S.q n) →
      ∀ i, f i - nabla S (h f) i ∈ poles S.q c ∧ f i - h (nabla S f) i ∈ poles S.q c := Poles.parametrix hq apart tame solvable

end PCurvatureTheory.Trace
