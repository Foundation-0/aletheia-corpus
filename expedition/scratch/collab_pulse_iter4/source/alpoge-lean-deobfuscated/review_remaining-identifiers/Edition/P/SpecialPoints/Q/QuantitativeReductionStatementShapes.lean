/- Reading edition
Defines statement shapes asserting uniform bounded reduction data for large primes,
bounded heights for solutions of polynomial systems, and bounded generators of finitely
generated rings.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence
open PureShimura2.Transfer4 (RulePiece)

def generators6 (R : ℕ) {D : Datum2} {C : D.ThetaFamilyData} (g : DominatesLogIterates D C) : Prop := isBoundedDatum D R ∧ C.r 3 ≤ R ∧ Small2 g.s.L R ∧ Small2 g.H₀.L R ∧
  (∀ i j, flagWeightsSatisfy R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, PureShimuraBounds2.C.RankPresentation R a
variable (F : ℕ → ℕ)
def hasUniformReductionData (S : Scheme2) : Prop := ∀ D R, isBoundedDatum D R → Top.IsVariableOrZero D → ∃ (g : DominatesLogIterates D (S.C D)) (ζ : ℂ), generators6 (F R) g ∧ flagWeightsSatisfy (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : RulePiece p), F R < p → PadicFrobeniusLift.tailComplementSum v → v.σ ζ = ζ → ∃ e : Environment D (S.C D) p, e.v = v ∧ e.toDominatesLogIterates = g
def BoundedDescendedSections : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), ScaleAtLeast65536 R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, HasBoundedDenominator2 X (x i)) → firstRadius ℂ R x z → ∀ i, HasBoundedDenominator2 (X ^ A 1 R) (z i)
def BoundedSolutions : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ScaleAtLeast65536 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, productCoeff R f) → ∀ (x : κ → ℂ) (k : H.ComplexSubfield) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ HasBoundedDenominator2 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.ComplexSubfield), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ HasBoundedDenominator2 (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def ForAllGaloisExtensions (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} (s : TaggedSlotIndex) {K N}, normProduct.GlobalChartModel C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) R, FiniteDimensional ℚ K → ScaleAtLeast65536 R → C.r 3 ≤ R → Small2 s.s.L R → Q s g R
def DomainPointsHaveHermitianLifts : Prop := ForAllGaloisExtensions fun _ _ _ g R => ∀ n (υ : Fin n → g.R), PureShimuraBounds2.C.BoundedGeneratingFamily R υ → (∀ l, PureShimuraBounds2.C.SubmoduleReindexing R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, firstRadius ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def PrimeToPTorsionGeneration : Prop := ForAllGaloisExtensions fun {_ C} _ _ _ g R => ∀ ζ : ℂ, PureShimuraBounds2.C.RankPresentation R g → flagWeightsSatisfy R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.On2 x y E → C.Support2 k y → C.HasIntegralHeightBound k y η →
    ∃ k' : H.ComplexSubfield, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ HasBoundedDenominator2 (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def LiftCoeffHeightBound : Prop := ForAllGaloisExtensions fun s K _ g R => ∀ d J, PureShimuraBounds2.C.RankPresentation R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : Vec2 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → Formula (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 (X ^ A 7 R) ((W i).coeff ν)
def LargePrimeCommutatorDescent : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C) R, generators6 R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (SquareMatrix D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ PureShimura2.LatticeModel.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ PureShimura2.LatticeModel.B.U D.L ℚ_[q]

end PureShimuraBounds2.QuantitativeReduction
