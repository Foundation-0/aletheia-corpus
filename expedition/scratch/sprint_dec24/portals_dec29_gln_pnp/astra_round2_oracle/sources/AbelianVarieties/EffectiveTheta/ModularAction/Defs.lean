import AbelianVarieties.EffectiveTheta.Tangent.Defs

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure Change (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  half : (ν → ℤ) × (ν → ℤ)
  map_lat : ∀ l, ∃ l', map (lat l) = lat l'
  symm_lat : ∀ l, ∃ l', map.symm (lat l) = lat l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def Change.Governs (T : Change ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, per W (T.map a) = A *ᵥ per Ω a) ∧
    ∀ a, ThetaSeriesValue Ω a = κ * tr 1 (torsion 2 T.half) (ThetaSeriesValue W) (T.map a)

end ThetaBound
