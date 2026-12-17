/- Reading edition
Defines the propositions, matrix maps and assembly implications linking p-adic Galois
images, adjoint exponential monoids, orbit chains of cube-idempotent elements and
vanishing of polynomials on unipotent twists.
-/

import P.PureShimura.P.PadicPeriodComparisonAxioms
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.L.LieTheoreticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer
open Matrix Complex Polynomial
open AdicBranch (ArithmeticCompatibleForms CombinedMaskIndex cartan_form_lie_y AnnihilatesExpSeries ev TangentFrameCondition)
open hasTranslationInvariantSize (Invariant2 One minpolyRootSet)
open Transfer4 (RulePiece)
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)

def HasBoundedDuplicationModel {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev ratMatrixToComplex (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def segmentProfile (y : Vec2 n ℝ) : Vec2 n ℂ := -I • permutationTags y
def tripotentPow (A : SquareMatrix n ℂ) (z : ℂ) : SquareMatrix n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def evalEntries (Q : ArithmeticCompatibleForms n ℂ) (A : SquareMatrix n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def complexPadicMatrix {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : SquareMatrix n ℤ_[p]) : SquareMatrix n ℂ := (cartan_form_lie_y a).map j
def IsNeat (g : SquareMatrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : LieLattice2 n)
def ValuationFieldModels (x : Vec2 n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def expAdSubmonoid : Submonoid (SquareMatrix n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def CommutesWithConjugatePairs {r : ℕ} (e f : Fin r → Vec2 n ℂ) (σ : ℂ ≃+* ℂ) (a : Vec2 n ℂ) : Prop := ∀ i, monoElt L ℂ a (σ ∘ e i) = 0 ∧ monoElt L ℂ a (σ ∘ f i) = 0
structure IsCompatibleRepresentation (μ : Vec2 n ℂ) (k : ℕ) {d : ℕ} (R : SquareMatrix d (ArithmeticCompatibleForms n ℂ)) (rep3 : Vec2 n ℂ →ₗ[ℂ] SquareMatrix d ℂ) : Prop where
  mul : ∀ g ∈ expAdSubmonoid L, ∀ h, R.map (evalEntries · (g * h)) = R.map (evalEntries · g) * R.map (evalEntries · h)
  lie : ∀ a b, rep3 (monoElt L ℂ a b) = rep3 a * rep3 b - rep3 b * rep3 a
  ex : ∀ a, R.map (evalEntries · (exp (ad L ℂ a))) = exp (rep3 a)
  wt : ∀ (P P' : SquareMatrix n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ expAdSubmonoid L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (evalEntries · (P * diagonal a * P'))) q = rep3 h
  top : (k : ℂ) ∈ spectrum ℂ (rep3 μ) ∧ ∀ x, ValuationFieldModels L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (rep3 x) →
    HasBoundedDuplicationModel (monoElt L ℂ) μ x
end

def CongruenceSubgroupNeat : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : SquareMatrix n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → IsNeat (complexPadicMatrix j a)
def GaloisEquivarianceOfCharpoly : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (SquareMatrix n ℤ_[p])) (Q : ArithmeticCompatibleForms n ℂ), (∀ a ∈ 𝒮, evalEntries Q (complexPadicMatrix j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → evalEntries Q (complexPadicMatrix j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (cartan_form_lie_y a) = 0) → AnnihilatesExpSeries j Q' Θ) → ∀ t : ℂ, evalEntries Q (exp (t • Θ)) = 0
def PowerSumRealizability : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def jetRowReconstruction : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.eligible A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.isMinuscule A μ → μ ≠ 0 → Lie.wronskianDet2 A μ μ₀

def expMonoidOrbitConnectivity : Prop := ∀ D : Datum2, (∀ g ∈ expAdSubmonoid D.L, isAutomorphismMatrix D.L g ∧ g⁻¹ ∈ expAdSubmonoid D.L ∧ ∀ x, ValuationFieldModels D.L x → HasBoundedDuplicationModel (monoElt D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, ValuationFieldModels D.L (segmentProfile y) ∧ HasBoundedDuplicationModel (monoElt D.L ℂ) (segmentProfile D.y₀) (segmentProfile y)) ∧ ∀ x x', HasBoundedDuplicationModel (monoElt D.L ℂ) x x' → HasBoundedDuplicationModel (monoElt D.L ℂ) x' x ∧ (ValuationFieldModels D.L x → ValuationFieldModels D.L x')
def boundedFrameRescaling : Prop := ∀ (D : Datum2) μ, ValuationFieldModels D.L μ → ∃ k d R rep3, IsCompatibleRepresentation D.L μ k (d := d) R rep3
def NeatGeneratedByExp : Prop := ∀ (D : Datum2) g, isAutomorphismMatrix D.L g → IsNeat g → g ∈ expAdSubmonoid D.L
def SchemeClassFromZeroBound : Prop := ∀ (D : Datum2) (d : ℕ) (rep3 : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix d ℂ) x x', (∀ a b, rep3 (monoElt D.L ℂ a b) = rep3 a * rep3 b - rep3 b * rep3 a) →
  (∀ Q, AdicBranch.IsAdmissible14 D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • rep3 x)).trace = (exp (t • rep3 x')).trace
def rationalEmbeddingSplits : Prop := ∀ (D D' : Datum2) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.CoordDual D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * ratMatrixToComplex α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def HyperbolicityFromHeightBounds : Prop := ∀ (D : Datum2) E r A (P : Lie.RationalSlTwoFrame D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', ValuationFieldModels D.L x → ValuationFieldModels D.L x' →
  (∀ σ, CommutesWithConjugatePairs D.L P.e P.f σ x ↔ CommutesWithConjugatePairs D.L P.e P.f σ x') → HasBoundedDuplicationModel (monoElt D.L ℂ) x x'
def orbitSeparationAssembly : Prop := BinaryPolynomial2.CartanConjugacy → expMonoidOrbitConnectivity → jetRowReconstruction → HyperbolicityFromHeightBounds
def specialPointQuotientExists : Prop := ∀ (D : Datum2) E r A (P : Lie.RationalSlTwoFrame D.L D.y₀ E (r := r) A ⊤), Lie.IsSpecialPoint E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : Datum2) (α : _), Top.HasCompatibleGaloisLift D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.FrameReduction D' E) ∧ Lie.IsIrreducibleRational D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (Vec2 D'.n ℂ), (∀ x, ∀ y ∈ K, monoElt D'.L ℂ x y ∈ K) ∧ ∀ a, ratMatrixToComplex α *ᵥ a ∈ K ↔ CommutesWithConjugatePairs D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * ratMatrixToComplex α = 0 → (∀ b, ad D'.L ℂ b * ratMatrixToComplex α = 0 → monoElt D'.L ℂ c b = 0) → c = 0
def orbitReflectsAlongEmbedding (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', ValuationFieldModels D'.L (ratMatrixToComplex α *ᵥ x) → HasBoundedDuplicationModel (monoElt D'.L ℂ) (ratMatrixToComplex α *ᵥ x) h' →
  ad D'.L ℂ h' * ratMatrixToComplex α = ratMatrixToComplex α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * ratMatrixToComplex α = 0 → monoElt D'.L ℂ h' b = 0) → HasBoundedDuplicationModel (monoElt D.L ℂ) x h
def ExistsInjectiveBoundedModel : Prop := ∀ D : Datum2, D.IsMinimalLie ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.boundedSubspaceWithPrime D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ orbitReflectsAlongEmbedding D D' α
def subgroupClosureAssembly : Prop := Lie.Comparison2 → Lie.boundedFullFrameExists → Lie.MinusculeAbelianDichotomy → Top.boundedCommonFieldExtension → Top.DimensionUltraproduct → expMonoidOrbitConnectivity → rationalEmbeddingSplits → HyperbolicityFromHeightBounds → specialPointQuotientExists → ExistsInjectiveBoundedModel

def galoisDataTransportAlongEmbeddings : Prop := (∀ (D : Datum2) U y, D.IsMinimalLie U y → ∃ (D₁ : Datum2) (α : _), LinearGroup.UniformPowerComparison D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : Datum2) (C₁ : D₁.ThetaFamilyData) (C : D.ThetaFamilyData) α y₁ y, LinearGroup.UniformPowerComparison D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.GaloisCompatibleData σ y₁ y₁ u₁ → C.GaloisCompatibleData σ y y u → IsRationallyIntertwined u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.Support2 k y → ∃ k', k ≤ k' ∧ C₁.Support2 k' y₁) ∧
    (D₁.Hom D α → y = realMatrix α *ᵥ y₁ → C₁.Support2 k y₁ → ∃ k', k ≤ k' ∧ C.Support2 k' y)
def DerivationKernelCondition : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y (l : ℕ) [Fact l.Prime], C.Support2 k y → ∃ ρ : (ℂ ≃+* ℂ) → SquareMatrix D.n ℤ_[l],
  (∀ σ, Invariant2 k σ → (∀ a, CombinedMaskIndex C σ y y a ↔ a = ρ σ) ∧ isAutomorphismMatrix D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.GaloisCompatibleData σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.TriBits) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → Invariant2 k' σ → ∃ (q : ℕ) (v : RulePiece q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def FrobeniusLiftingProperty (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, SourceHypotheses.Condition D r₀ y → (S.C D).Support2 k y →
  ∃ (c r : ℕ) (k' : Top.TriBits), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : RulePiece q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : SquareMatrix D.n ℚ),
    0 < e ∧ 0 < N ∧ isAutomorphismMatrix D.L (ratMatrixToComplex δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ minpolyRootSet δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → CombinedMaskIndex (S.C D) v.σ y y a → ∃ W ∈ expAdSubmonoid D.L, W * ratMatrixToComplex δ ^ e = complexPadicMatrix j a ^ N * W
def integralPolarizationAssembly : Prop := LinearGroup.ValuationMatrixBounds → hasTranslationInvariantSize.FixingEndomorphismProperties → hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds → hasTranslationInvariantSize.unipotentGrowth → CongruenceSubgroupNeat → NeatGeneratedByExp → ∀ S, PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S → FrobeniusLiftingProperty S
def HasCocharacterVanishing (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, SourceHypotheses.Condition D r₀ y → (S.C D).Support2 k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, HasBoundedDuplicationModel (monoElt D.L ℂ) (segmentProfile y) h ∧ ∀ Q,
    (∀ σ a, Invariant2 k σ → CombinedMaskIndex (S.C D) σ y y a → evalEntries Q (complexPadicMatrix j a) = 0) → ∀ z, z ≠ 0 → evalEntries Q (tripotentPow (ad D.L ℂ h) z) = 0
def localParametersAssembly : Prop := hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds → hasTranslationInvariantSize.FiniteTorsionRelationLattices → CongruenceSubgroupNeat → GaloisEquivarianceOfCharpoly → PowerSumRealizability → expMonoidOrbitConnectivity → boundedFrameRescaling → NeatGeneratedByExp → SchemeClassFromZeroBound → DerivationKernelCondition → ∀ S, FrobeniusLiftingProperty S → TangentFrameCondition S → HasCocharacterVanishing S
def unipotentTwistVanishing (S : Scheme2) : Prop := ∀ D y k, (S.C D).Support2 k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ)
  (g : SquareMatrix D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (permutationTags '' (project2 (D.partner y) : Set (Vec2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : SquareMatrix D.n ℚ) (Q : ArithmeticCompatibleForms D.n ℂ), (∀ a, A *ᵥ a ∈ D.shiftDerivation (D.partner y)) →
    (∀ σ a, Invariant2 k σ → CombinedMaskIndex (S.C D) σ y y a → evalEntries Q (complexPadicMatrix j a * ratMatrixToComplex A) = 0) →
    ∀ z : ℂ, z ≠ 0 → evalEntries Q (g * (1 + (z - 1) • D.bracket2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * ratMatrixToComplex A) = 0
def unipotentTwistAssembly : Prop := LinearGroup.BoundedSymplecticDiagonalization → LinearGroup.ValuationMatrixBounds → StabilizerFixesCentralizerModLevel → SourceHypotheses.uniformPrimeForSubspacePoints → expMonoidOrbitConnectivity → galoisDataTransportAlongEmbeddings → DerivationKernelCondition → ExistsInjectiveBoundedModel → ∀ S, HasCocharacterVanishing S → unipotentTwistVanishing S
def unipotentClosureFromTwist : Prop := ∀ S, unipotentTwistVanishing S → SourceHypotheses.UnipotentClosureVanishing S

end PureShimura2.HasPairedFlagTransfer
