/- Reading edition
Packages the local hypotheses on étale charts, residue Jacobians, congruence subgroups and
integral homogeneous descent, and assembles them into an implication giving Frobenius
frame operators for every input.
-/

import P.PureShimura.G.GradedFamilyFrobeniusStatements
import P.PureShimura.F.FrobeniusLiftingStatements
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement
open Matrix PureShimura2.normProduct

def forAllGenerators (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → IsPrimrecBoundedIndex.EtaleCoordinates3 p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def etaleChartUniqueLiftInput : Prop := forAllGenerators fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → IsPrimrecBoundedIndex.EtaleIdentityChart p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def residueEtaleJacobianSelection : Prop := forAllGenerators fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def specializationGroupMembership : Prop := FiniteGrowthAlgebra.everyAtom fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : SquareMatrix _ R), IsUnit (c.factorial : R) → Lie.isAutomorphismMatrix H.L g → g.map x ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ → g.map x' ∈ FiniteGrowthAlgebra.G H ⊤ ⊤

def FixesInvariantVectors (D : Datum2) (α : SquareMatrix D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, LinearGroup.IsKilledByAd D y a) → α *ᵥ a = a
def congruenceInvariantFrameRigidity : Prop := ∀ (D : Datum2) (_ : D.ThetaFamilyData), (∀ γ ∈ D.level2 3, FixesInvariantVectors D (queryKey γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → IsBoundedIsogeny D D d α → IsBoundedIsogeny D D d' β →
  FixesInvariantVectors D α → FixesInvariantVectors D β → E * ratMatrixToComplex α = E * ratMatrixToComplex β → α = β
def frameRelationCongruenceInvariance : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) p (v : Place2 p) α, ∀ y ∈ D.X, ∀ γ ∈ D.level2 3, normProduct.Frame2 v C α (act2 γ y) → normProduct.Frame2 v C (α * queryKey γ.1) y
def AdaptedValuationEstimates : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) p (v : Place2 p) r m c 𝔱 δ σ u, p.Prime → 3 < p → DiagonalFrameData v C r m c 𝔱 δ → IsBoundedIsogeny D D p δ → v.IsThetaFrobCongruent σ →
  translateWitt δ c = c → C.GaloisCompatibleData σ c c u → FixesInvariantVectors D δ ∧ ∀ d α, Nat.Coprime d p → IsBoundedIsogeny D D d α → ∃ α' β u', IsBoundedIsogeny D D d α' ∧ C.GaloisCompatibleData σ (translateWitt α c) (translateWitt α' c) u' ∧
    IsRationallyIntertwined u u' α α' ∧ β * α = α' * δ ∧ β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p 3 δ ∧ FixesInvariantVectors D β
def FrobHodgeFrameDivisibility : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∃ (d : ℕ) (δ₀ : SquareMatrix D.n ℚ), IsBoundedIsogeny D D d δ₀ ∧ translateWitt δ₀ c = c ∧ ∀ p (v : Place2 p) m δ, p.Prime → ¬ p ∣ d →
  DiagonalTorsion v 𝔱 m (Complex.I • permutationTags c) δ → translateWitt δ c = c ∧ ∀ (s : GradedPairingData) E (k : SquareMatrix s.N v.V), Frame s c E → E * ratMatrixToComplex δ₀ = k.map (↑) * E →
    ∃ g : SquareMatrix s.N v.V, (p : ℂ) • (E * ratMatrixToComplex δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def integralHomogeneousDescent : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) p (v : Place2 p) r m c σ, isRulePieceValuation v → v.IsThetaFrobCongruent σ → σ (C.ζ 3) = C.ζ 3 → ResidueProductClosure v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, UniformResiduesBelowDepth v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, UniformResiduesBelowDepth v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, UniformResiduesBelowDepth v C (h'.map (Int.castRingHom _)) y → UniformResiduesBelowDepth v C h y
def InducedHomFamilyExists : Prop := ∀ (D : Datum2) (s : GradedPairingData) l (H : Transfer4.WeightedLieData s.N l) (p j : ℕ) β y E, s.L = H.L → FiniteGrowthAlgebra.Std H → p.Prime → 3 < p →
  IsBoundedIsogeny D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex β = g * E
def frobFrameOperatorOfInputs : Prop := IsPrimrecBoundedIndex.EtaleChartLiftingStatement → IsPrimrecBoundedIndex.ResiduePowerLifting → IsPrimrecBoundedIndex.ChartComparisonStatement → IsPrimrecBoundedIndex.LiftingStatement4 → IsPrimrecBoundedIndex.AnalyticCurveStatement → ModPFrobenius.GoodPointStatement → Lattice3.ModelChartReductionBridge → etaleChartUniqueLiftInput → residueEtaleJacobianSelection → specializationGroupMembership → congruenceInvariantFrameRigidity → frameRelationCongruenceInvariance → AdaptedValuationEstimates →
  FrobHodgeFrameDivisibility → integralHomogeneousDescent → InducedHomFamilyExists → ∀ S, normalizationMatrix.ExistsFrobFrameOperator S

end PureShimura2.HeightCountStatement
