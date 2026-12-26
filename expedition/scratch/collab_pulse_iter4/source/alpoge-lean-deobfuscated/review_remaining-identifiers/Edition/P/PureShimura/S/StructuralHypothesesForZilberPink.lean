/- Reading edition
Packages assumed statements as propositions, including commuting of congruence elements
with endomorphisms, integrality of idempotents, regular elements in ideals, finite order
twists and primes matching field automorphisms.
-/

import P.PureShimura.G.GeometricStabilizerLieReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex NumberField PureShimura2.GeometricPointStabilizers
open Transfer4 (RulePiece queryKey)
open E (ComplexSubfield UniformResiduesBelowDepth toPadicSquareMatrix)
open PureShimura2.Lie (isAutomorphismMatrix monoElt)

def CongruenceElementsCommuteWithEndos : Prop := ∀ (D : Datum2) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ UniformResiduesBelowDepth D l M, ∀ ω ∈ W.boundedIntegralGeneratorData D, α * ω = ω * α
def IdempotentEndoIsIntegral : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* SquareMatrix m ℚ) (l : ℕ) [Fact l.Prime] (ε : SquareMatrix m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = queryKey A) → ε ∈ Submodule.span ℚ_[l] (toPadicSquareMatrix '' Set.range ω) → ε * ε = ε → EntriesBounded2 1 ε
def isotropicDecay : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (h Z : Vec2 n ℚ_[l]) (𝔰 : centralizerSet n ℚ_[l]) (T lam : SquareMatrix n ℚ_[l]) (e : ℕ), 0 < e →
  integerAdjointEigenspaceSum L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → isAutomorphismMatrix L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, hHeightAux4 L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ lieNormalizer L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    EntriesBounded2 C (g * T * g⁻¹)
def IdealsHaveRegularSpanningSet : Prop := ForAllMinimalIdeals fun {n} L K _ I => ∃ h ∈ I, integerAdjointEigenspaceSum L h = ⊤ ∧ ∃ s : Finset (Vec2 n K), (∀ a ∈ s, a ∈ I ∧ integerAdjointEigenspaceSum L a = ⊤ ∧
  ∀ b, monoElt L K h b = 0 → monoElt L K a b = 0) ∧ ∀ b ∈ I, monoElt L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def IdealsHaveFiniteOrderTwist : Prop := ForAllMinimalIdeals fun {n} L K _ I => ∀ (A : SquareMatrix n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ integerAdjointEigenspaceSum L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, isAutomorphismMatrix L T ∧ IsOfFinOrder T ∧ (∀ v ∈ integerAdjointEigenspaceSum L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def ComponentBoundsAssembly : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (isPrimrecApproximation l)), (∀ τ : isPrimrecApproximation l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : ComplexSubfield) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* isPrimrecApproximation l), ↑s ⊆ Set.range j
def NormalizerConjugation : Prop := ∀ n (L : LieLattice2 n), ∀ x ∈ periodPoints2 L, ∀ s : SquareMatrix n ℂ, sᵀ * killingMatrix2 L ℂ * s = killingMatrix2 L ℂ → Commute s (ad L ℂ (permutationTags x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def ReductionPlaceStatement : Prop := ∀ (L : ComplexSubfield) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : RulePiece p), PadicFrobeniusLift.tailComplementSum v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def PrimeMatchingFromHypotheses : Prop := E.BoundedFrobeniusPrime → PadicFrobeniusLift.CoordinateDenominatorBound → ReductionPlaceStatement
def ExistsTrivializingField : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y (M : ℕ), C.Support2 k y → 0 < M → ∃ k' : ComplexSubfield, k ≤ k' ∧ C.Support2 k' y ∧
  ∀ u, E.absoluteGaloisGroup C k' y u → sameValueAt M (u M) 1
def BoundedDiagonalTorsion : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → E.IsConjugateAtLevel D U → ∃ V x 𝔱, D.IsAdmissibleExtension V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.subspaceSlice V y ∧ D.IsAdmissibleExtension 𝔱 x ∧ D.lieCenter 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end PureShimura2.E7
