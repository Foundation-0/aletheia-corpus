/- Reading edition
States the intermediate propositions of the argument, such as semisimplicity of Frobenius
data, commuting fixed vectors, polynomially bounded θ elements, general position of
subspaces, weight-space images and level reduction.
-/

import P.PureShimura.H.HeckeTubeRelationAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2)

variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
def ExpansionTermIndex (P : CoordinateFamily e) (b : SquareMatrix e.s.N e.K) (γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, IsUnit h ∧ isWeightTriangular e.H e.μ h ∧ CombinedMaskIndex P h b) ∧ b.map e.σ = b ∧ γ ∈ levelCongruenceSet D p 3 ∧
    HasBoundedDuplicationModel e.v.σ P (P.rightMulA γ) ∧ ∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ
def tripleNormLimit {n : ℕ} {F : Type} [Field F] (g : SquareMatrix n F) : Prop := (minpoly F g).Separable
def weightAt (P : CoordinateFamily e) (γ η : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (j : SquareMatrix e.s.N e.K) : Prop := HasLocalProductExpansion P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def alpha_coroot {n : ℕ} (p : ℕ) (a : Vec2 n ℚ) : Vec2 n (HasBoundedProjectiveCoords p) := fun i _ => (a i : ℚ_[_])
def fixedVectorsCommuteAt (D : Datum2) (q : {q : Nat.Primes // q.1 ≠ p}) (η : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def scaledPowersIntegral {n : ℕ} (N : ℕ) (η : SquareMatrix n (HasBoundedProjectiveCoords p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, congruentModAwayFromP 1 ((d : HasBoundedProjectiveCoords p) • ((N : HasBoundedProjectiveCoords p) • η) ^ k) 0
def ThetaBaseExistence : Prop := forAllLargePrimeData fun {_ C _ _} e _ => ∀ y u, SourceHypotheses.Good C e.v y → C.GaloisCompatibleData e.v.σ y y u →
  ∃ E b γ, HasTaggedMatrixLimit u γ ∧ ExpansionTermIndex (⟨y, 1, E⟩ : CoordinateFamily e) b γ
def RationalImageAndCanonicalHeightBound : Prop := forAllLargePrimeData fun {_ _ p _} e c => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → slashAction2 P γ ∧
  (∀ η j, HasLocalProductExpansion P η j → (∀ η' j', HasLocalProductExpansion P η' j' → HasLocalProductExpansion P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ weightAt P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) → ∃ j, HasLocalProductExpansion P η j
def FrobeniusComponentsSemisimple : Prop := forAllLargePrimeData fun e _ => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → ∀ q, tripleNormLimit (γ.map (· q))
def FrobeniusTwistSemisimple : Prop := forAllLargePrimeData fun e _ => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → tripleNormLimit b ∧ ∀ η j, weightAt P γ η j → tripleNormLimit j
def thetaChar (D : Datum2) (t : Vec2 D.n ℤ) (θ : SquareMatrix D.n ℚ) (N : ℕ) : Prop := normProduct.IsBoundedIsogeny D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (matrixCentralizer t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0
def ThetaWithPolyHeightExists : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : Vec2 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, thetaChar D t θ N
def AuxiliaryPrimeStatement : Prop := forAllLargePrimeData fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : CoordinateFamily e) b γ u, 2 < q.1.1 → ExpansionTermIndex P b γ →
  C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ → SourceHypotheses.Condition D q.1.1 P.y → sameValueAt q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) ∧ η * γ = γ * η ∧ fixedVectorsCommuteAt D q η) ∧ ∀ t θ N, Nat.Coprime N p → thetaChar D t θ N →
    ad D.L ℝ P.y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 → SourceHypotheses.weightedSimplex q.1.1 u t → ∃ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) ∧ η * γ = γ * η ∧ fixedVectorsCommuteAt D q η ∧
      η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) ∧ scaledPowersIntegral ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, hasDenominatorBound ((q.1.1 * N) ^ j) η
def ConditionalRationalTorsionBound : Prop := ForAllPrimes fun e _ => ∀ (b : SquareMatrix e.s.N e.K) (s : Finset (SquareMatrix e.s.N e.K)), b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → tripleNormLimit b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring ∧ tripleNormLimit j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.DiagonalTorsion ⊤ ϱ ∧ e.isFixedTorusConjugate ϱ b ∧ ∀ j ∈ s, e.isFixedTorusConjugate ϱ j
structure FrobeniusStepData (Y : ℕ → CoordinateFamily e → SquareMatrix e.s.N e.K → CoordinateFamily e → Prop) (c : ℕ) (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (P : CoordinateFamily e) (b : SquareMatrix e.s.N e.K)
    (γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (ϱ : SquareMatrix e.s.N ℂ) (N f : ℕ) (h₁ : SquareMatrix e.s.N e.K) (Q Z : CoordinateFamily e) (Δ : IsUniformizerLike Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.modularRelationBound Λ e.μ b h₁
  on : Z.a ∈ levelCongruenceSet D p 3 ∧ ∃ ev g, Δ.On2 (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, FieldInequalityAt Z c x h ∧ Lie.isAutomorphismMatrix e.H.L h
  fix : ∀ η j, weightAt P γ η j → e.isFixedTorusConjugate ϱ j → Eq (Z.rightMulA η) (Z.survives j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ Transfer4.coordWeight c p ∧ ∀ i, ∃ u u', C.GaloisCompatibleData (e.v.σ ^ (f * i)) Z.y Z.y u ∧ HasTaggedMatrixLimit u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def FrobeniusStepStatement : Prop := forAllLargePrimeData fun {_ _ p _} e c => ∀ c₀ Y, TransitionSystem e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), ExpansionTermIndex P b γ → e.modularRelationBound Λ e.μ b 1 → e.DiagonalTorsion Λ ϱ →
  e.isFixedTorusConjugate ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, FrobeniusStepData Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def HomogeneousHeightComparison : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ (Z : CoordinateFamily e) c x h η j q, FieldInequalityAt Z c x h → Lie.isAutomorphismMatrix e.H.L h → η ∈ e.hImageMem4 →
  j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → Eq (Z.rightMulA η) (Z.survives j) →
  fixedVectorsCommuteAt D q η → ∃ 𝔱 δ d, isAdmissibleTorusPoint D 𝔱 Z.y ∧ isFixedTorusConjugate D 𝔱 δ ∧ Nat.Coprime d p ∧ normProduct.IsBoundedIsogeny D D d δ ∧ auxWidth p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * normProduct.ratMatrixToComplex δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.hImageMem4, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ alpha_coroot p a = alpha_coroot p a) ∧
    ∀ ϱ, e.DiagonalTorsion ⊤ ϱ → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.isFixedTorusConjugate ϱ j'

def compatibleVectors (D : Datum2) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y : Vec2 D.n ℝ) : Set (Vec2 D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.subspaceSlice U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (permutationTags '' (project2 U : Set (Vec2 D.n ℝ)))}
def genericFiberImageIsWeightSpace (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (P : CoordinateFamily e) : Prop :=
  P.E.mulVec '' compatibleVectors D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def GeneralPosition2 (D : Datum2) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y : Vec2 D.n ℝ) : Prop := D.IsAdmissibleExtension U y ∧ matrixCentralizer t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def AuxFieldAndModelExists (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → ∀ (g : DominatesLogIterates D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).Support2 k y →
  (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : Environment D (S.C D) p), e.toDominatesLogIterates = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → SourceHypotheses.Good (S.C D) e.v y ∧ ∀ (P : CoordinateFamily e) b γ, P.y = y → ExpansionTermIndex P b γ →
        ∃ E b' Λ, ExpansionTermIndex (⟨y, 1, E⟩ : CoordinateFamily e) b' γ ∧ genericFiberImageIsWeightSpace U t Λ (⟨y, 1, E⟩ : CoordinateFamily e)
def FrobeniusLevelReduction : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ U t Λ (P : CoordinateFamily e) b γ η j ϱ, GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P → ExpansionTermIndex P b γ → weightAt P γ η j →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → (∀ a ∈ U, η *ᵥ alpha_coroot p a ∈ Submodule.span (HasBoundedProjectiveCoords p) (alpha_coroot p '' (U : Set (Vec2 D.n ℚ)))) →
  e.DiagonalTorsion ⊤ ϱ → e.isFixedTorusConjugate ϱ b → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) ∧ ∃ rhoPrime, e.DiagonalTorsion Λ rhoPrime ∧ ∀ g, e.isFixedTorusConjugate ϱ g → e.isFixedTorusConjugate rhoPrime g
def HeightBounded (C : D.ThetaFamilyData) (v : RulePiece p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) ∧ ∀ α, normProduct.IsBoundedIsogeny D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, Transfer4.digitIndex C v (normProduct.translateWitt α y) * (v.ν (D.idx5 (normProduct.ratMatrixToComplex α) y') ^ k * Transfer4.digitIndex C v y') ≤
    p ^ a * (Transfer4.digitIndex C v (normProduct.translateWitt α y') * (v.ν (D.idx5 (normProduct.ratMatrixToComplex α) y) ^ k * Transfer4.digitIndex C v y))
def DigitBoundsExist : Prop := forAllLargePrimeData fun {_ C _ _} e _ => ∀ j, ∃ a, HeightBounded C e.v j a
def ResidueBox (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : RulePiece p) j, c < p →
  HeightBounded (S.C D) v j ((j * p + 2) ^ c)
def EigenDecomposition : Prop := forAllLargePrimeData fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → TransitionSystem e c₀ Y →
  GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P →
  ExpansionTermIndex P b γ → (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) → FrobeniusStepData Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → HeightBounded C e.v (2 * N) a →
  ∃ x ∈ D.subspaceSlice U P.y, ∃ (w : ℕ → IntGL D.n) (w' : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (E : EnvironmentMatrix e), w' ∈ levelCongruenceSet D p 3 ∧ HasTaggedMatrixLimit (fun M => (w M).1) w' ∧
    SingleStepContraction (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, logT p M → (w M ∈ D.level2 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        Transfer4.ForwardStep C e.v E' M P.y (act2 (w M) x) ∧ Transfer4.ForwardStep C e.v E' M (act2 (w M) x) P.y

end PureShimura2.LatticeModel
