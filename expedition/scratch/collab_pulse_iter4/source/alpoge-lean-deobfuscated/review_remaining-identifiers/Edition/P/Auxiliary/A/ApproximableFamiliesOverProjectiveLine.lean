/- Reading edition
Defines families over the projective line approximable by saturated finite-degree data at
Frobenius levels, with their partial order, generators, growth rate at infinity, degree,
and normalized pairing evaluation.
-/

module

public import P.Auxiliary.S.SaturatedFiltrationLocalPairing

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] (Λ : FrobeniusData K) {M : FiniteRankModel.{0} K}

def SaturatedFamily.at (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.eval2 (point2 (Λ.onePointInverseIterate f s))
def ControlledApprox (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop :=
  𝔟.HasFiniteDegree ∧ ∀ s, ValuedLattice.dist2 (x s) (𝔟.at Λ f s) ≤ ε
def UniformlyApproximable (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, ControlledApprox Λ x f 𝔟 ε
def ApproximableFamily (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) : Type := {x : OnePoint K → M.Sub Unit // UniformlyApproximable Λ x}

namespace ApproximableFamily
variable {Λ}
instance : PartialOrder (ApproximableFamily Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : ApproximableFamily Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem uniformlyApproximable_at {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) : UniformlyApproximable Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (ValuedLattice.valDist_self _).trans_le hε.le⟩
def gen (Λ : FrobeniusData K) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ApproximableFamily Λ M := ⟨_, uniformlyApproximable_at h f⟩
def growthRate (x : ApproximableFamily Λ M) : ℝ := FiniteRankModel.size2 (x.1 OnePoint.infty)
def degree4 (x : ApproximableFamily Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : ControlledApprox Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree4 / Λ.Q f)
def _root_.AuxiliaryTheory.LocalModels.SaturatedFamily.normalizedEvalAt (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.localPairing (chartMatrix (Λ.onePointInverseIterate f s)) (Λ.Q f • z) / Λ.Q f
end ApproximableFamily
end LocalModels
end AuxiliaryTheory
