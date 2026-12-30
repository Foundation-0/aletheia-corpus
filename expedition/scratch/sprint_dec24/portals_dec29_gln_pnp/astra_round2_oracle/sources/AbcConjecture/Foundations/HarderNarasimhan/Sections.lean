module

public import AbcConjecture.Foundations.HarderNarasimhan.Curve

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

structure Data (M : FiniteLengthSystem.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  apart : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, IsIntegerLabel (z v) (R v)

namespace Data
variable {k : ℕ} (D : Data M k)
def RR : ℕ := ∑ v, D.R v
def lin (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def Off (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.lin v p ≠ 0
def Gam (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (directSumSub fun j : Fin e => (D.z v).step (D.R v - j)).map (formMat (D.g v) e)
def GeneratedSections (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.Gam e).map (mulBy (X ^ (i : ℕ)) e e')
def linearFormProduct : K[X] := ∏ v, rowLinearForm (D.g v) 0 ^ (2 * D.R v)
def hFam (e : ℕ) : Fam M := fun e' =>
  (D.GeneratedSections (min e (2 * D.RR + 1)) (e' + 2 * D.RR)).comap (mulBy D.linearFormProduct e' (e' + 2 * D.RR))
def rho (e : ℕ) : ℝ := FiniteLengthSystem.lg (D.Gam e) - FiniteLengthSystem.lg (D.Gam (e - 1))
def idx (a : ℝ) : ℕ := ((D.RR : ℤ) - ⌈a⌉ + 1).toNat

def degB (𝔟 : Subbundle₂ M) : ℝ := ∑ v, 𝔟.conInt (D.g v) (D.z v) (D.R v) - 𝔟.dg
def Deg (c : Curve M) : ℝ := ∑ v, c.conInt (D.g v) (D.z v) (D.R v) - c.dg
end Data
end HarderNarasimhan
end AbcFoundations
