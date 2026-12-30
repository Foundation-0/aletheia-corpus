import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.AlgebraicityStatement
import AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.CohomologySignStatement
import AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.Statement

open NumberField Filter RamanujanSelberg MeasureTheory
open QuaternionForms (WeilGroup)

noncomputable section
namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂

def IsMotivicForm {K : Type} [Field K] [NumberField K] (j : ℕ) (a : Sys K) : Prop := ∃ (Y : RealIsobaricSum K) (L : (K →+* ℂ) → Multiset ℂ) (T : Multiset ℝ),
  Has Y a ∧ (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (L τ) ∧ OfWeight j (L τ)) ∧ (∀ᶠ v in cofinite, lr a v = a v) ∧ Whole a (∑ τ, L τ) T ∧ ∀ R : Family, IsRec R →
    (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), (Automorphic.IsChar Y.rank fun g : CompletionLanglandsSubgroup t => R t a g) ∧ ∀ v, PlaceOf t v → HasArtinLFactor t v (R t a) (lr a v)) ∧
    (∀ᶠ v in cofinite, ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v → ∀ g ∈ CompletionLanglandsSubgroup t, ∀ n : ℕ, WeilGroup.deg g.1 = primeDegreeK v * n → R t a g = FunctorialLifts₂.ps n (a v)) ∧
    ∃ c : Pl K →₀ ℝ, 0 ≤ c ∧ (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → c v = artin (inert t) (R t a) (lr a v)) ∧
      ∃ μ ε, Artin.Match (∑ τ, L τ) μ ∧ ∀ μ' N ε', HasFunctionalEquation q (lr a) μ' N ε' ↔ μ' = μ ∧ N = |(discr K : ℝ)| ^ Y.rank * (c.prod fun v x => q v ^ x) ∧ ε' = ε

structure Varieties : Prop where
  parameter : VarietiesAreParameters
  algebraic : VarietiesAreAlgebraic
  automorphic (K : Type) [Field K] [NumberField K] : AllVarietiesAt K IsAutomorphic ∧ EachDegree K IsMotivicForm
  zeros : AllVarieties HasCompletion ∧ ∀ (K : Type) [Field K] [NumberField K], AllVarietiesOver K HasCompletion
  gamma : HodgeFactors
  sign : EpsilonFactors₂.JoinSign
  satoTate : ST.JoinLawVarieties ∧ ∀ (K : Type) [Field K] [NumberField K], ST.JoinLawAt K

end GeneralLinearForms.MainTheorems₃
