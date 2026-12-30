import GaussianModel.AllRanks.CuspForms.Main
import GaussianModel.AllRanks.HodgeSign.NoPairOfClasses
import GaussianModel.AllRanks.Limit.Main
import GaussianModel.AllRanks.Zeros.TwoClasses

namespace Grand

variable {n : ℕ} [HasField n] [∀ (n : ℕ) [HasField n] (P : Type) [Limit.Setting n P], Zero.HasSeries P]

theorem Shtukas.isEmpty_zero (Y : Shtukas n) (two : 2 ≤ frank n) : IsEmpty (Zeta.Zero n) :=
  let ⟨P, ⟨_⟩⟩ := Limit.exists_setting two Y
  HodgeSignConclusion.isEmpty_zero P

theorem riemannHypothesis_of_shtukas (Y : ∀ (n : ℕ) [HasField n], 2 ≤ frank n → Nonempty (Shtukas n)) : FormsOfAllRanks.Statement.RiemannHypothesis :=
  Cusp.riemannHypothesis_of fun n _ two => (Y n two).elim (·.isEmpty_zero two)

theorem criticalLine_of_shtukas (Y : ∀ (n : ℕ) [HasField n], 2 ≤ frank n → Nonempty (Shtukas n)) : FormsOfAllRanks.Statement.CriticalLine :=
  Cusp.criticalLine_of fun n _ two => (Y n two).elim (·.isEmpty_zero two)

end Grand
