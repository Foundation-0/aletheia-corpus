/- Reading edition
Defines field-of-definition transfer, descent to minimal strata, adic subgroup
nonvanishing, approximation and discriminant bounds, then states implications assembling
these into uniform period witness bounds.
-/

import P.PureShimura.A.ArithmeticSourceHypotheses
import P.PureShimura.A.ArithmeticHeightAndEmbeddingDefinitions
import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.E.EffectiveArithmeticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E
open Matrix Complex NumberField Filter Topology
open Transfer4 (RulePiece queryKey Lower2 Eqv logT)
open W (reindexRat AdmissibleExtension isIrreducibleDatum hasBoundedRepresentationData ApproxStatement scaledOrbitSet GaussianRayAgreement ExplicitAbc IsBoundedAlgebraic)
abbrev ComplexSubfield := IntermediateField ℚ ℂ

variable {D : Datum2} (C : D.ThetaFamilyData)
def absoluteGaloisGroup (k : ComplexSubfield) (y : Vec2 D.n ℝ) (u : ℕ → SquareMatrix D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.GaloisCompatibleData σ y y u
def SourceSlot (D : Datum2) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0) → a = 0
def LatticeExpression (D : Datum2) : Prop := isIrreducibleDatum D ∧ hasBoundedRepresentationData D ∧ ApproxStatement D
variable (S : Scheme2)

def EffectiveConductorInertiaBound : Prop := ∀ D, Top.IsVariableOrZero D → ∃ c : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u → sameValueAt N (u N) 1
def boundedAffineSubspaceLift : Prop := ∀ D₁ : Datum2, isIrreducibleDatum D₁ → (¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D₁.L D₁.y₀ g m)) →
  ∃ (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.boundedSubspaceWithPrime D (LinearMap.range ι.mulVecLin) ∧ LatticeExpression D ∧ AdmissibleExtension D₁ D ι 1 X
def FieldOfDefinitionTransfer : Prop := ∀ (D D' : Datum2) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').Support2 k' (reindexRat α y) ∧
    (S.C D').HasIntegralHeightBound k' (reindexRat α y) ((Module.finrank ℚ k + η + 2) ^ c)
def MinimalStratumDescent : Prop := ∀ (D : Datum2) U y, Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U → ∃ (D₁ : Datum2) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  isIrreducibleDatum D₁ ∧ Lie.CoordinateRankEmbedding D.L D₁.L φ ∧ (∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.graphPoint φ *ᵥ D₁.y₀) * Lie.graphPoint φ = 0 ∧
    ∀ k, (S.C D).Support2 k y → ∃ k', k ≤ k' ∧ (S.C D₁).Support2 k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).GaloisCompatibleData σ y y u →
      (S.C D₁).GaloisCompatibleData σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → sameValueAt N (u N * φ) (φ * u₁ N)
def ColumnTransferFromRankEmbeddings : Prop := ∀ D₀ : Datum2, isIrreducibleDatum D₀ → ∀ f, ∃ c : ℕ, ∀ (F : ComplexSubfield) [NumberField F] [IsTotallyReal F] (j : SquareMatrix D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.boundedIntegralGeneratorData D₀, ∀ b ∈ W.boundedIntegralGeneratorData D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* SquareMatrix D.n ℚ), isIrreducibleDatum D ∧ D.n ≤ c ∧ AdmissibleExtension D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.boundedIntegralGeneratorData D ∧ (∀ a ∈ W.boundedIntegralGeneratorData D₀, ι * a = ω (j a) * ι) ∧
    Set.range matrixCentralizer = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : Vec2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ matrixCentralizer x} : Set (Vec2 D.n ℚ))
def SeparatedByPoints (D : Datum2) (M w : ℕ) {r : ℕ} (z : Vec2 D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, Siegel2.NonzeroScalarProportional (z y) (z y') → ∃ γ ∈ D.level2 M, y' = act2 γ y) ∧
  (∀ M' k f, 0 < M' → D.IsAutomorphicForm M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ complexDimension2 D.L D.y₀
def consequencesOfThetaComparison : Prop := ∀ D₀, LatticeExpression D₀ → ∀ n, ∃ (c : ℕ) (r : Datum2 → ℕ → ℕ)
  (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ SeparatedByPoints D M w (z D M) ((X + 2) ^ c) ∧ scaledOrbitSet D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (reindexRat α y)) (z D' M')

def AdicNormalSubgroupNonvanishing : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def lieCentralizer : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def extensionCandidates {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def ClassificationStatement : Prop := Lie.ForAllSystems fun {𝔤 _ _ H _} b => Lie.ForAllSystems fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ lieCentralizer f) → ¬ Lie.Ab b'.A (extensionCandidates (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ lieCentralizer f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.adIntEigenspaceSum ν = ⊤ ∧
      Module.finrank ℂ ↥(lieCentralizer f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.adIntEigenspaceSum ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ lieCentralizer f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def FormAlgebra (ε : ℝ) (A B : SquareMatrix n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def toPadicSquareMatrix (α : SquareMatrix n ℚ) : SquareMatrix n ℚ_[l] := α.map Rat.cast
end
def UniformResiduesBelowDepth (D : Datum2) (l M : ℕ) : Set (SquareMatrix D.n ℚ) := {α | D.Hom D α ∧ (∃ j, Lower2 (l ^ j) α) ∧ Eqv l M α 1}
def LAdicDensity : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.level2 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = queryKey γ.1 - 1}) → ∃ ε > 0, ∀ g : SquareMatrix D.n ℚ_[l], Lie.isAutomorphismMatrix D.L g →
    FormAlgebra ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, FormAlgebra ε' (toPadicSquareMatrix (queryKey γ.1)) g
def SemisimpleTorsionApproximation : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : SquareMatrix D.n ℚ_[l]) (a : Vec2 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.isAutomorphismMatrix D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ UniformResiduesBelowDepth D l M, ∃ (j : ℕ) (v v' : SquareMatrix D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, reindexRat τ x = x) ∧ Lie.isAutomorphismMatrix D.L v ∧ Lie.isAutomorphismMatrix D.L v' ∧ FormAlgebra ε v 1 ∧ FormAlgebra ε v' 1 ∧ toPadicSquareMatrix τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def ArithmeticElementsLiftToSiegel : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : Vec2 D.n ℚ_[l]), SourceSlot D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ UniformResiduesBelowDepth D l M, FormAlgebra ε (toPadicSquareMatrix α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def BoundedConjugationIntoIntegers : Prop := FiniteGrowthAlgebra.everyAtom fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, FiniteGrowthAlgebra.IsDVRWithUniformizer O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ FiniteGrowthAlgebra.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : SquareMatrix n K) a b ∈ O

def DiscriminantBoundOfDefinition : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ∃ (k₀ : ComplexSubfield) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).Support2 k₀ y ∧ (S.C D).HasIntegralHeightBound k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def boundedIntegralGeneratorData (D : Datum2) (U : RationalSubspace D.n) (z : SquareMatrix D.n ℤ) : Prop := ∀ a, matrixCentralizer a ∈ U → matrixCentralizer (z *ᵥ a) ∈ U ∧
  ∀ b, matrixCentralizer b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def unipotentGrowth : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : RulePiece p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → SourceHypotheses.Good (S.C D) v y
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ D, LatticeExpression D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → Lower2 N δ → x ∈ D.X → (∀ y ∈ D.X, reindexRat δ y = y ↔ y = x) →
  ∃ k, (S.C D).Support2 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).HasIntegralHeightBound k x ((N + 2) ^ c)
def IsConjugateAtLevel (D : Datum2) (U : RationalSubspace D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.lieCenter U
def RationalSlTwoFrame (D : Datum2) (V : RationalSubspace D.n) (t : Vec2 D.n ℤ) (x : Vec2 D.n ℝ) : Prop :=
  matrixCentralizer t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ matrixCentralizer t = 0 → ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a = 0
def combinedStabilizerBound : Prop := ∀ D, LatticeExpression D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → D.IsMinimalLie U y →
  D.PrimePowerOrbitLocalSpec U B → IsConjugateAtLevel D U → x ∈ D.subspaceSlice (D.lieCenter U) y → RationalSlTwoFrame D (D.lieCenter U) t x → |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).Support2 k' x ∧ (S.C D).HasIntegralHeightBound k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).GaloisCompatibleData σ y y u → (S.C D).GaloisCompatibleData σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def ValuationCenterCountBound : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : RulePiece p) y γ, SourceHypotheses.Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  SourceHypotheses.Good (S.C D) v y → (S.C D).GaloisCompatibleData v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → IntGL D.n) (δ η : SquareMatrix D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, reindexRat η x = x) ∧ (∃ j, Lower2 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, logT p M → w M ∈ D.level2 3 ∧ (∀ M', logT p M' → M ∣ M' → sameValueAt M (w M).1 (w M').1) ∧
      Eqv p M (queryKey (w M).1 * δ) (queryKey (γ M ^ e * (w M).1))
def IsMinimalFlat (D : Datum2) (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Prop := D.IsMinimalLie U y ∧ U ≤ D.partner y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) τ, ¬ Real D U' ρ y τ
def hLambdaR : Prop := ∀ (D : Datum2) y k U, (S.C D).Support2 k y → IsMinimalFlat D U y → ∀ l (v : RulePiece l) (e : SquareMatrix D.n ℂ) (Z : Vec2 D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, boundedIntegralGeneratorData D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (permutationTags '' (project2 U : Set (Vec2 D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, absoluteGaloisGroup (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def FrobeniusApproximation : Prop := ∀ (D : Datum2) y k U, (S.C D).Support2 k y → IsMinimalFlat D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → SquareMatrix D.n ℤ,
  (∀ j, boundedIntegralGeneratorData D U (e j) ∧ sameValueAt (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, boundedIntegralGeneratorData D U z → ∃ t : ℤ, ∀ a, matrixCentralizer a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, matrixCentralizer a ∈ U → ∃ u, absoluteGaloisGroup (S.C D) k y u ∧ ∀ b, matrixCentralizer b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def uniformPeriodWitnessBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k η U, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → IsMinimalFlat D U y →
  ∃ N, D.PrimePowerOrbitLocalSpec U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : AdaptedPolynomialBasis ∧ QuadraticProjectionBound ∧ ThetaAlgebraicityFromTorsion ∧ CharacterizationStatement ∧ PrimeFiltrationFamily ∧ GaloisTransportOfLieDomains ∧ GaloisTransportOfHomomorphisms ∧ StabilizerFixesCentralizerModLevel
  lie : Lie.Comparison2 ∧ Lie.PeriodDomainCompatibility ∧ Lie.GaloisEquivThetaRatios ∧ Lie.ProductEquationBound ∧ Lie.boundedFullFrameExists ∧ Lie.PeriodRepresentationOfChartBounds ∧ Lie.DefiningMatrixHeightBound ∧ Lie.NormalizedKillingSubalgebraExists ∧ Lie.uniformThetaSelfBound ∧ ClassificationStatement ∧ ColumnTransferFromRankEmbeddings
  selectionMatrix : boundedAffineSubspaceLift ∧ FieldOfDefinitionTransfer S ∧ MinimalStratumDescent S ∧ Top.boundedQuotientFamily
  hIgnore : SourceHypotheses.uniformPrimeForSubspacePoints ∧ SourceHypotheses.uniformAuxiliaryPrimeGenerators S ∧ SourceHypotheses.BoundedSplitDataTransport S ∧ SourceHypotheses.UnipotentClosureVanishing S ∧ SourceHypotheses.GaloisPreservesIntegerSteps S ∧ EffectiveConductorInertiaBound S
  w : consequencesOfThetaComparison S ∧ W.logDerivFinrankIntegral
def ValuationCenterFromZeroFree : Prop := UniformDedekindZetaZeroFreeRegion → SourceHypotheses.uniformAuxiliaryPrimeGenerators S → ValuationCenterCountBound S
def DescendedFunctionFromExt : Prop := Ext S → BoundedFrobeniusPrime → GlobalSections2 → ArithmeticActionClosedSetCriterion → LAdicDensity → SemisimpleTorsionApproximation → ArithmeticElementsLiftToSiegel → BoundedConjugationIntoIntegers → DiscriminantBoundOfDefinition S → unipotentGrowth S → LinearDescentOfTrivialTorsionFiber S → hLambdaR S
def StabilizerBoundFromExt : Prop := Ext S → GlobalSections2 → combinedStabilizerBound S
def LiftingFromDescendedFunction : Prop := Ext S → hLambdaR S → FrobeniusApproximation S
def PeriodWitnessFromExt : Prop := Ext S → UniformDedekindZetaZeroFreeRegion → BoundedFrobeniusPrime → FrobeniusTwistedSurjectivity → GlobalSections2 → ArithmeticActionClosedSetCriterion → AdicNormalSubgroupNonvanishing → PolynomialBoundOfLogDescent → ArithmeticElementsLiftToSiegel → DiscriminantBoundOfDefinition S → unipotentGrowth S → LinearDescentOfTrivialTorsionFiber S → combinedStabilizerBound S →
  ValuationCenterCountBound S → hLambdaR S → FrobeniusApproximation S → uniformPeriodWitnessBound S
end PureShimura2.E
