import Ising.Shared.Foundations.EnergyShells

/-!
# `H-sing_phys` and the block-energy scaling hypothesis B1: definitions

Verbatim from `Challenge_full.lean` (the definitions used by the statements C7 and C58).
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-- `H-sing_phys`: the physical pressure `ψ` is not real-analytic at `K_c`. -/
def HSingPhys : Prop := ¬ AnalyticAt ℝ isoPressure criticalCoupling

/-- The variance of the block energy `E_L = Σ_{x ∈ [0, L)³} ε_x` in the infinite-volume state. -/
def blockEnergyVariance (β : ℝ) (L : ℕ) : ℝ :=
  ∑ x ∈ box fun _ ↦ L, ∑ y ∈ box fun _ ↦ L, energyCov β x y

/-- The unit cube `[0, 1]³`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}

/-- Hypothesis B1 with overlap `a` and dimension `Δ_ε = Δ`:
`L^{-2(3 - Δ)} Var_{β_c}(E_L) → a² ∫∫_{[0,1]³ × [0,1]³} |u - v|^{-2Δ} du dv`. -/
def BlockEnergyScaling (Δ a : ℝ) : Prop :=
  Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-2 * (3 - Δ)) * blockEnergyVariance criticalCoupling L) atTop
    (𝓝 (a ^ 2 * ∫ u in unitCube, ∫ v in unitCube, ‖u - v‖ ^ (-2 * Δ)))

end Ising3D
