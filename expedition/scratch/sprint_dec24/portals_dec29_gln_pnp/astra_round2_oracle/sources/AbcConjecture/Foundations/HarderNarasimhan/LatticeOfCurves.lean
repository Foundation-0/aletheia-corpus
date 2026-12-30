module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactInequalities

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] (Λ : Lev K) {M : FiniteLengthSystem.{0} K}

def Subbundle₂.at (𝔟 : Subbundle₂ M) (Λ : Lev K) (f : ℕ) : OnePoint K → M.Sub Unit := fun s => 𝔟.fib (pt (Λ.root f s))
def Near (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : Subbundle₂ M) (ε : ℝ) : Prop :=
  𝔟.FinDeg ∧ ∀ s, ValLat.d1 (x s) (𝔟.at Λ f s) ≤ ε
def IsCurvePoint (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, Near Λ x f 𝔟 ε
def Cv (Λ : Lev K) (M : FiniteLengthSystem.{0} K) : Type := {x : OnePoint K → M.Sub Unit // IsCurvePoint Λ x}

namespace Cv
variable {Λ}
instance : PartialOrder (Cv Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : Cv Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y := Subtype.ext (funext h)
theorem isCurve_at {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) (f : ℕ) : IsCurvePoint Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [ValLat.d1, hε.le]⟩
def gen (Λ : Lev K) (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : Cv Λ M := ⟨_, isCurve_at h f⟩
def rk (x : Cv Λ M) : ℝ := FiniteLengthSystem.lg (x.1 OnePoint.infty)
def dg (x : Cv Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : Subbundle₂ M) (_ : Near Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.dg / Λ.Q f)
def _root_.AbcFoundations.HarderNarasimhan.Subbundle₂.conAt (𝔟 : Subbundle₂ M) (Λ : Lev K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.con (nodeMat (Λ.root f s)) (Λ.Q f • z) / Λ.Q f
end Cv
end HarderNarasimhan
end AbcFoundations
