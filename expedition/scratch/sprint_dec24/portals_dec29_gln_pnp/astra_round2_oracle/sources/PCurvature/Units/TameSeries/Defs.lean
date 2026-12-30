import PCurvature.Units.UniversalOperator

namespace PCurvatureTheory.Diag
variable {p : ℕ} [Fact p.Prime] {X ι : Type} [Index X] [Fintype ι]

@[fun_prop] def GeoFam (F : X → MvPowerSeries ι ℂ_[p]) : Prop := Geo fun z : X × (ι →₀ ℕ) => MvPowerSeries.coeff z.2 (F z.1)

def GeoMv (f : MvPowerSeries ι ℂ_[p]) : Prop := Geo fun m : ι →₀ ℕ => MvPowerSeries.coeff m f

end PCurvatureTheory.Diag
