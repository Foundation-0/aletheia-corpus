/- Reading edition
Truncates a decreasing profile to a window, assembles box sums of family vectors over
digit levels, and packages all numerical compatibility inequalities between level data,
scale parameters, and cone constants.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.L.LevelDataAndModularRecursions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def TowerConstants2.trunc {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) (r : ℕ) : RectangleRepresentation g where
  φ := fun _ => 1
  f := fun i => min (t.hConstants2 i) r - min (t.hConstants2 (i + L)) r
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace LevelData
variable (w : Setup2) {sc : InfiniteDepthScaling} (L : LevelData) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def exists_renaming_shift_digit (J : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  coneSum (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def reducedCopySum (J : ∀ r k, w.RationalApproximantFamily sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  coneSum (Finset.range L.n) fun k => (J (L.n - k) k).Y (project2 (L.M k) (L.largeRecursionAtLevel k))

structure AdmissibleScale (L : LevelData) (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {Lp : ℕ} (t : TowerConstants2 g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  width_params_exist : ScaleConditions2 c sc g
  hLogQBound5 : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  scaled_linear_term_le_fourth_pow : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  parameter_bounds : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  hPowerLower5 : sc.T ^ c ≤ (L.u : ℝ)
  hShareLe : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  exists_nondegenerate_residue_approx : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  hScaleLeModulusPow : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  hEPos3 : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  hErrLe8 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  hOneLeG6 : 1 ≤ G₀
  hLogRatioLe5 : Real.log (G₀ / e₀) ≤ sc.T
  hGLarge : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end LevelData
end ZeroEstimates
