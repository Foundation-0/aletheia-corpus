module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Defs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs
import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev blockOrder₂ : WittPolynomials.Var dep → ℕ := fun β => β.1.2
variable {dep}
def above (dep : ι → ℕ) (T : Finset ι) : Finset (WittPolynomials.Var dep) := Finset.univ.filter fun β => β.1.1 ∈ T
def BoundedDegreeExponent (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WittPolynomials.Mon dep // WittPolynomials.generatorDegree₂ p 1 a < N}
theorem finite_boundedDegreeExponent (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (BoundedDegreeExponent p dep N) :=
  ((WittPolynomials.finite_weight_le (w := fun β : WittPolynomials.Var dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun a (ha : WittPolynomials.generatorDegree₂ p 1 a < N) => ha.le).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (BoundedDegreeExponent p dep N) := @Fintype.ofFinite _ (finite_boundedDegreeExponent p N)

structure Head (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] (T : WittPolynomials.Mon (WittPolynomials.blockOrder dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WittPolynomials.O (PrimeFieldClosure₂ p) dep →ₗ[PrimeFieldClosure₂ p] WittPolynomials.TruncatedDistribution p dep (PrimeFieldClosure₂ p) N
  e : (ι → ℤ) → WittPolynomials.O (PrimeFieldClosure₂ p) dep
  ϱ : WittPolynomials.O (PrimeFieldClosure₂ p) dep →ₐ[PrimeFieldClosure₂ p] A
  μ : WittPolynomials.O (PrimeFieldClosure₂ p) dep →ₐ[PrimeFieldClosure₂ p] A
  dist : WittPolynomials.Dist p dep (PrimeFieldClosure₂ p) π e
  lift : WittPolynomials.Lift p (PrimeFieldClosure₂ p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (BoundedDegreeExponent p dep N) (PrimeFieldClosure₂ p) (WittPolynomials.TruncatedDistribution p dep (PrimeFieldClosure₂ p) N)
  bas_eq : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure BlockActionData (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)
  κ : ℝ
  X : Geo p Ω (blockOrder₂ dep) κ
  P : Par
  ok : P.Ok (blockOrder₂ dep) κ
  dd : ℕ
  m : Mod X P dd
  cut : P.R + P.Δ + 3 ≤ p
  h : Head p (dep := dep) m.a.T dd P.N
attribute [instance] BlockActionData.hp

namespace BlockActionData
variable (S : BlockActionData dep)
def BlockPowerProduct : ℝ := ∏ β : WittPolynomials.Var dep, (S.p : ℝ) ^ β.1.2
def DegreeCeiling : ℕ := ⌈S.P.N⌉₊
def cs (t : WittPolynomials.Var dep → ℕ) : Set (WittPolynomials.Var dep → ℕ) := {d | ∀ β, d β / S.p ^ S.dd = t β}
def cell (t : WittPolynomials.Var dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.sub (S.cs t)
def Moves (s : WittPolynomials.Var dep → ℕ) (f : S.m.N.toPP.defEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.dd • s) * f
def BlockLevelEndomorphism (β : WittPolynomials.Var dep) : S.m.N.toPP.defEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def ker : S.m.N.Sub Unit := Sub.comapEnd (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.DegreeCeiling))) ⊥
structure Gen (t : WittPolynomials.Var dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.BlockPowerProduct * lg (S.cell t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.BlockPowerProduct * lg (S.cell t ⊓ S.ker) ≤ C * S.P.ε * S.P.r
def Ψ : Matrix Unit (BoundedDegreeExponent S.p dep S.P.N) S.m.N.toPP.defEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def circ (t : WittPolynomials.Var dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (BoundedDegreeExponent S.p dep S.P.N) :=
  (S.cell t).pow _ ⊓ Sub.comapMat S.Ψ (S.m.lift Z)
def mt (t : WittPolynomials.Var dep → ℕ) (b : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) : S.m.N.Sub (BoundedDegreeExponent S.p dep S.P.N) :=
  tens (b.map S.h.bas.equivFun.toLinearMap) (S.cell t)
def letterT (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (chi (above dep T)) 0 ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P
def mirrorT (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N) :=
  WittPolynomials.ann S.p dep (PrimeFieldClosure₂ S.p) S.P.N (WittPolynomials.indGt dep (PrimeFieldClosure₂ S.p) (WittPolynomials.auxiliaryPoint S.p (PrimeFieldClosure₂ S.p) z) (WittPolynomials.towerIndicator T) θ)
def letterC (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.O S.P
def mirrorC (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N) :=
  WittPolynomials.ann S.p dep (PrimeFieldClosure₂ S.p) S.P.N (WittPolynomials.weightedDegreeLT S.p dep (PrimeFieldClosure₂ S.p) (fun l => ω l) γ)
end BlockActionData

def HoldsUniformly (dep : ι → ℕ) (Q : BlockActionData dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : BlockActionData dep, S.P.ε ≤ ε₀ → Q S C

end AbcFoundations.WittJets.AutomorphicFormDictionary
