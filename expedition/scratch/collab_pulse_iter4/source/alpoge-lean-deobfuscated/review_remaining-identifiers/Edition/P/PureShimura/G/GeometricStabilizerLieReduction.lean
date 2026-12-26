/- Reading edition
Defines weight spaces, centralizers, minimal ideals and reduction data for integral Lie
structures, and states the chain of ℓ-adic reduction, conjugation bound and auxiliary
polynomial statements yielding the ℓ-adic Lie span containment.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex Filter Topology Classical
open Transfer4 (RulePiece queryKey Lower2 Eqv logT ForwardStep)
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E (ComplexSubfield absoluteGaloisGroup UniformResiduesBelowDepth FormAlgebra toPadicSquareMatrix IsMinimalFlat boundedIntegralGeneratorData)
open PureShimura2.Lie (isAutomorphismMatrix monoElt)
open PureShimura2.Top (IsVariableOrZero boundedSubspaceWithPrime)
variable (S : Scheme2)

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]
abbrev centralizerSet (n : ℕ) (K : Type) [Field K] := Submodule K (Vec2 n K)
def wt (h : Vec2 n K) (i : ℤ) : centralizerSet n K := Module.End.eigenspace (ad L K h).mulVecLin i
def integerAdjointEigenspaceSum (h : Vec2 n K) : centralizerSet n K := ⨆ i, wt L h i
def lieNormalizer (V : centralizerSet n K) : centralizerSet n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def SupportingConsequences (I : centralizerSet n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ lieNormalizer L V = ⊤) I
def center2 (I : centralizerSet n K) (a : Vec2 n K) : Set (Vec2 n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure IsOptimalLieSubalgebra (I subalg : centralizerSet n K) (a h : Vec2 n K) (hPrime7 : centralizerSet n K) : Prop where
  inducedMap : h ∈ I ∧ integerAdjointEigenspaceSum L h = ⊤ ∧ hPrime7 ≤ I ⊓ wt L h 0 ∧ hPrime7 ≠ I ∧ Lie.Sub L hPrime7
  le : subalg ≤ hPrime7 ⊔ ⨆ i > 0, wt L h i ∧ hPrime7 ≤ subalg ⊔ Submodule.span K (center2 L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ hPrime7, (∀ b' ∈ hPrime7, b ⬝ᵥ killingMatrix2 L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ center2 L I a ↔ b ∈ hPrime7 ∧ monoElt L K a b = 0) ∧
    center2 L I a ⊆ Submodule.span K {s ∈ center2 L I a | integerAdjointEigenspaceSum L s = ⊤}
def Pair (I : centralizerSet n K) (a : Vec2 n K) (hPrime7 : centralizerSet n K) : Prop := ∃ x ∈ center2 L I a, ¬ I ≤ integerAdjointEigenspaceSum L x ∧ ∃ 𝔰 ≤ I ⊓ integerAdjointEigenspaceSum L x, hPrime7 ≤ lieNormalizer L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def ForAllMinimalIdeals (P : ∀ {n : ℕ} (_ : LieLattice2 n) (K : Type) [Field K], centralizerSet n K → Prop) : Prop := ∀ n (L : LieLattice2 n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (periodPoints2 L).Nonempty → SupportingConsequences L I → P L K I
def ReductionDataExists : Prop := ForAllMinimalIdeals fun L K _ I => ∀ subalg < I, ∀ a ∈ subalg, Lie.Sub L subalg → subalg ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ subalg, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h hPrime7, IsOptimalLieSubalgebra L I subalg a h hPrime7
def CharpolyMatchesInCentralizer : Prop := ForAllMinimalIdeals fun {n} L K _ I => ∀ subalg a h hPrime7, IsOptimalLieSubalgebra L I subalg a h hPrime7 → ∀ b ∈ subalg, ∃ x ∈ center2 L I a, ∀ (m : ℕ)
  (ρ : Vec2 n K →ₗ[K] SquareMatrix m K), (∀ u v, ρ (monoElt L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def ContainsNilpotentOrbitImages (D : Datum2) (y : Vec2 D.n ℝ) {K : Type} [Field K] (ε : SquareMatrix D.n K) (subalg : centralizerSet D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • permutationTags y))) ∈ subalg
def HasExactLevel (D : Datum2) {K : Type} [Field K] (ε : SquareMatrix D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  SupportingConsequences D.L (LinearMap.range ε.mulVecLin)
abbrev isPrimrecApproximation (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def PairExistsUnderReduction : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (ε : SquareMatrix D.n (isPrimrecApproximation l)) subalg a h hPrime7, ∀ y ∈ D.X, isIrreducibleDatum D →
  (¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) → HasExactLevel D ε → IsOptimalLieSubalgebra D.L (LinearMap.range ε.mulVecLin) subalg a h hPrime7 → ContainsNilpotentOrbitImages D y ε subalg →
  Pair D.L (LinearMap.range ε.mulVecLin) a hPrime7

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def indexMap2 (x : Vec2 n ℚ) : Vec2 n ℚ_[l] := fun i => x i
def toPadicMatrix {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def matrixImageSpan (ε : SquareMatrix n (isPrimrecApproximation l)) (V : Set (Vec2 n ℚ_[l])) : centralizerSet n (isPrimrecApproximation l) :=
  Submodule.span (isPrimrecApproximation l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (isPrimrecApproximation l) ∘ a)}
def hHeightAux4 (L : LieLattice2 n) (g : SquareMatrix n ℚ_[l]) : Prop := isAutomorphismMatrix L g ∧ EntriesBounded2 1 g ∧ EntriesBounded2 1 g⁻¹
def ApproxPreserves (𝔥 : centralizerSet n ℚ_[l]) (m : ℕ) (g : SquareMatrix n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : Datum2) (M : ℕ) (ε : SquareMatrix D.n ℚ_[l])
def boundedTwistedSet : Set (SquareMatrix D.n ℚ) := {α ∈ UniformResiduesBelowDepth D l M | EntriesBounded2 1 (ε + (1 - ε) * toPadicSquareMatrix α) ∧ EntriesBounded2 1 (ε + (1 - ε) * toPadicSquareMatrix α⁻¹)}
def HasBoundedDenominators (A : Set (SquareMatrix n ℚ)) : Prop := ∃ j, ∀ α ∈ A, Lower2 (l ^ j) α
def GeneralPosition2 (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | reindexRat α y = y} ∧
  ∀ U, D.IsMinimalLie U y → U ≠ ⊥ → U ≠ ⊤ → HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | U.map α.mulVecLin = U}
def CommutesWithGenerators (g : SquareMatrix D.n ℚ_[l]) : Prop := ∀ ω ∈ W.boundedIntegralGeneratorData D, g * toPadicSquareMatrix ω = toPadicSquareMatrix ω * g
def Place2 : Prop := HasExactLevel D ε ∧ EntriesBounded2 1 ε
def UniformConjugationBound : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, EntriesBounded2 R g.1) →
  (∀ g ∈ 𝒞, isAutomorphismMatrix D.L g.1 ∧ CommutesWithGenerators D g.1 ∧ EntriesBounded2 1 ((1 - ε) * g.1)) → ∃ β ∈ boundedTwistedSet D M ε, ∀ g ∈ 𝒞, EntriesBounded2 c (toPadicSquareMatrix β * g.1 * toPadicSquareMatrix β⁻¹)
def IteratedContraction : Prop := ∃ h, ε *ᵥ h = h ∧ integerAdjointEigenspaceSum D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → monoElt D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.boundedIntegralGeneratorData D, ∃ s, integerAdjointEigenspaceSum D.L s = ⊤ ∧ monoElt D.L ℚ_[l] h s = 0 ∧ (∀ b', monoElt D.L ℚ_[l] h b' = 0 → monoElt D.L ℚ_[l] s b' = 0) ∧ v = toPadicSquareMatrix ω *ᵥ s}
end
def IsIrreducibleClosed (D : Datum2) (M : ℕ) (W : Set (Vec2 D.n ℝ)) : Prop := Siegel2.F.Subvariety2 D.X {f | ∃ k, D.IsAutomorphicForm M k f} W
def ForAllAdmissibleData (P : ∀ (D : Datum2) (l : ℕ) [Fact l.Prime], ℕ → SquareMatrix D.n ℚ_[l] → Prop) : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] M ε,
  isIrreducibleDatum D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → Place2 D ε → P D l M ε
def LogarithmExistence : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (g : SquareMatrix n ℚ_[l]), (periodPoints2 L).Nonempty → hHeightAux4 L g → (∃ a, BoxInputIndex L g a) ∧
  ∀ a, BoxInputIndex L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', BoxInputIndex L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (FormAlgebra (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def PadicPackingAndCentralizerCovering : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (𝔥 : centralizerSet n ℚ_[l]) (T : SquareMatrix n ℚ_[l]), (periodPoints2 L).Nonempty → isAutomorphismMatrix L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ lieNormalizer L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (SquareMatrix n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, hHeightAux4 L g ∧ FormAlgebra r g 1 ∧ ∀ g' ∈ s, ApproxPreserves 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (SquareMatrix n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, hHeightAux4 L g → g * T = T * g → ∃ g' ∈ s, hHeightAux4 L g' ∧ ApproxPreserves 𝔥 m (g'⁻¹ * g)
def CartanDecompositionBound : Prop := FiniteGrowthAlgebra.everyAtom fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, isAutomorphismMatrix H.L g →
  ∃ a b, ∃ t ∈ FiniteGrowthAlgebra.T H (⊤ : Subring K), isAutomorphismMatrix H.L a ∧ isAutomorphismMatrix H.L b ∧ g = a * t * b ∧ EntriesBounded2 c a ∧ EntriesBounded2 c b
def ConjugationBoundOfFrame : Prop := ForAllAdmissibleData fun D _ _ M ε => IsVariableOrZero D ∨ (∃ D₀ ι X, IsVariableOrZero D₀ ∧ AdmissibleExtension D₀ D ι 1 X) → IteratedContraction D ε → UniformConjugationBound D M ε
def LatticeIndexBound : Prop := ∀ (D : Datum2) M 𝒲 τ, isIrreducibleDatum D → 0 < M → 3 ∣ M → LinearGroup.approxClosure D M 𝒲 → 𝒲.Nonempty → D.EquivariantBasisChanges D τ → (∃ x ∈ D.X, reindexRat τ x = x) →
  ¬ IsOfFinOrder τ → reindexRat τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def BoundedStabilizersOfSubvarieties : Prop := ForAllAdmissibleData fun D l _ M ε => ∀ j 𝒲, LinearGroup.approxClosure D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | reindexRat α '' 𝒲 ⊆ 𝒲}
def BoundedLevelDescent : Prop := ForAllAdmissibleData fun D l _ M ε => ∀ y j W, GeneralPosition2 D M ε y → IsIrreducibleClosed D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | ∃ j' W', IsIrreducibleClosed D (M * l ^ (j + 1 + j')) W' ∧ orbitSet (D.level2 (M * l ^ (j + 1))) W' = W ∧ reindexRat α '' W' ⊆ W}
def ComponentBoundsTransfer : Prop := ForAllAdmissibleData fun D l _ M ε => UniformConjugationBound D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (SquareMatrix D.n ℚ)), GeneralPosition2 D M ε y →
  IsIrreducibleClosed D (M * l ^ (j + 1)) W → IsIrreducibleClosed D (M * l ^ (j + 1 + j')) W' → orbitSet (D.level2 (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ boundedTwistedSet D M ε ∧ reindexRat α '' W' ⊆ W ∧ ∀ β ∈ A, Lower2 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ Siegel2.F.dim D.X {f | ∃ k, D.IsAutomorphicForm (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → hControl4 (modularFormSet D (D.level2 (M * l ^ (j + 1))) (k + C')) W m)
def NilpotentFlowVanishingBound : Prop := ForAllAdmissibleData fun D l _ M ε => ∀ (Z : Vec2 D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.CoordinateRankEmbedding D 3 w₀ z Δ → UniformConjugationBound D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), GeneralPosition2 D M ε y → D.IsAutomorphicForm 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ UniformResiduesBelowDepth D l M, ‖s‖ ≤ l ^ B → FormAlgebra 1 (toPadicSquareMatrix α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (reindexRat α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure LimitWitness {D₀ : Datum2} (U₀ : RationalSubspace D₀.n) (y : Vec2 D₀.n ℝ) (k : ComplexSubfield) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : RulePiece p) (E : ℕ) (x : Vec2 D₀.n ℝ)
    (w : ℕ → IntGL D₀.n) (𝔱 : RationalSubspace D₀.n) (W : SquareMatrix D₀.n ℚ_[l]) : Prop where
  chartData2 : boundedSubspaceWithPrime D₀ U₀ ∧ hasBoundedRepresentationData D₀ ∧ D₀.partner y = U₀ ∧ Minimal (fun V => D₀.IsMinimalLie V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).Support2 k y ∧ (S.C D₀).Support2 k x ∧ D₀.IsAdmissibleExtension 𝔱 x ∧ D₀.lieCenter 𝔱 = 𝔱
  hIgnore : ∀ j, w j ∈ D₀.level2 3 ∧ sameValueAt (l ^ j) (w j).1 (w (j + 1)).1 ∧ ForwardStep (S.C D₀) v E ((15 * l ^ j) ^ 3) (act2 (w (3 * j)) x) y
  lim : Tendsto (fun j => toPadicSquareMatrix (queryKey (w j).1)) atTop (𝓝 W)
def LocalSetupExists : Prop := ∀ (D₀ : Datum2) U₀ y k (l : ℕ) [Fact l.Prime] (ε : SquareMatrix D₀.n (isPrimrecApproximation l)), boundedSubspaceWithPrime D₀ U₀ → hasBoundedRepresentationData D₀ → D₀.partner y = U₀ →
  Minimal (fun V => D₀.IsMinimalLie V y ∧ V ≠ ⊥) U₀ → (S.C D₀).Support2 k y → HasExactLevel D₀ ε → let targetSpace := matrixImageSpan ε (lAdicLieSpan l (S.C D₀) k y)
  ∃ k' p, ∃ v : RulePiece p, ∃ E x w, ∃ (𝔱 : RationalSubspace D₀.n) (W : SquareMatrix D₀.n ℚ_[l]) (subalg : _), ∃ a ∈ targetSpace ⊓ matrixImageSpan ε (W.mulVec '' (indexMap2 '' (𝔱 : Set _))), LimitWitness S U₀ y k' v E x w 𝔱 W ∧
    lAdicLieSpan l (S.C D₀) k' y = lAdicLieSpan l (S.C D₀) k y ∧ targetSpace ≠ ⊥ ∧ targetSpace ≤ subalg ∧ subalg ≤ LinearMap.range ε.mulVecLin ⊓ lieNormalizer D₀.L targetSpace ∧
    Lie.Sub D₀.L subalg ∧ ContainsNilpotentOrbitImages D₀ y ε subalg ∧ ∀ b ∈ subalg, (spectrum (isPrimrecApproximation l) (ad D₀.L _ b)).ncard ≤ (spectrum (isPrimrecApproximation l) (ad D₀.L _ a)).ncard
structure TangentSymplecticCorrespondence {D₀ D : Datum2} (ι : SymplecticGrowth D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : centralizerSet D₀.n ℚ_[l]) (𝔱 : RationalSubspace D₀.n) (W : SquareMatrix D₀.n ℚ_[l])
    (ε : SquareMatrix D.n ℚ_[l]) (t : SquareMatrix D.n ℚ) (W' : SquareMatrix D.n ℚ_[l]) (𝔥 𝔰 : centralizerSet D.n ℚ_[l]) (h Z : Vec2 D.n ℚ_[l]) : Prop where
  quarterMin : isIrreducibleDatum D ∧ (∃ X, AdmissibleExtension D₀ D ι 1 X) ∧ Place2 D ε ∧ ∀ a, matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, boundedIntegralGeneratorData D ⊤ z ∧ v = queryKey z *ᵥ ι *ᵥ matrixCentralizer x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ CommutesWithGenerators (l := l) D (toPadicSquareMatrix t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ hHeightAux4 D.L W' ∧ CommutesWithGenerators D W' ∧ W' * toPadicMatrix ι = toPadicMatrix ι * W
  cast_val_of_dvd : (∃ ε', Place2 D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, ∃ a ∈ 𝔩, b = ε' *ᵥ toPadicSquareMatrix ω *ᵥ toPadicMatrix ι *ᵥ a}) ∧
    𝔥.map (W' * toPadicSquareMatrix t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * toPadicSquareMatrix t * W'⁻¹) *ᵥ a - a ∉ lieNormalizer D.L 𝔥
  hProps3 : integerAdjointEigenspaceSum D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * toPadicSquareMatrix t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ toPadicMatrix ι *ᵥ a ∈ wt D.L h 0 ⊓ lieNormalizer D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def EndomorphismAlgebraBasis : Prop := ∀ (D : Datum2) U₀ U y, isIrreducibleDatum D → Top.CoordDual D U₀ → Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U₀ → D.partner y = U₀ →
  D.IsMinimalLie U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (SquareMatrix D.n ℚ), ↑F₄ ⊆ W.boundedIntegralGeneratorData D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → Vec2 D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.boundedIntegralGeneratorData D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def ForAllPeriodSetups (P : ∀ {D₀ : Datum2}, Vec2 D₀.n ℝ → ComplexSubfield → ∀ (l : ℕ) [Fact l.Prime], ℕ → Vec2 D₀.n ℝ → (ℕ → IntGL D₀.n) → RationalSubspace D₀.n → SquareMatrix D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : Datum2) U₀ y k (l : ℕ) [Fact l.Prime] p (v : RulePiece p) E x w 𝔱 W, LimitWitness S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def LocalLogApproximationAndSeparation : Prop := ForAllPeriodSetups S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : SquareMatrix D₀.n (isPrimrecApproximation l)) subalg a h₀ hPrime7, HasExactLevel D₀ ε₀ → let targetSpace := matrixImageSpan ε₀ (lAdicLieSpan l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ targetSpace ⊓ matrixImageSpan ε₀ (W.mulVec '' (indexMap2 '' (𝔱 : Set _))) → targetSpace ≠ ⊥ → targetSpace ≠ I → targetSpace ≤ subalg → targetSpace ≤ lieNormalizer D₀.L targetSpace → IsOptimalLieSubalgebra D₀.L I subalg a h₀ hPrime7 → Pair D₀.L I a hPrime7 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, TangentSymplecticCorrespondence (D := D) ι (lAdicLieSpan l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ IteratedContraction D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ boundedTwistedSet D M ε, GeneralPosition2 D M ε (reindexRat (α * ι) y)
section
variable {D₀ D : Datum2} (ι : SymplecticGrowth D₀ D) (k : ComplexSubfield) (y x : Vec2 D₀.n ℝ) (Γ : Subgroup (IntGL D.n)) (N M : ℕ) (A : Finset (SymplecticGrowth D₀ D))
def IsModularWeight : Prop := ∀ u, absoluteGaloisGroup (S.C D) k (reindexRat ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, sameValueAt N (u N * γ.1) (γ'.1 * u N)
def KernelTestBounds : Set (Vec2 D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.level2 3, ∃ u u₀, absoluteGaloisGroup (S.C D₀) k y u ∧ absoluteGaloisGroup (S.C D₀) k x u₀ ∧
  sameValueAt (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = reindexRat α (act2 γ₀ x)}
end
def AuxiliaryPolynomialExists4 : Prop := ∀ D₀ D (ι : SymplecticGrowth D₀ D), IsVariableOrZero D₀ → hasBoundedRepresentationData D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : RulePiece p) (E d : ℕ),
  IsAdmissibleIsogenyFamily Γ M (insert ι A) D.n X → GradingRep D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).Support2 k b ∧ (S.C D₀).HasIntegralHeightBound k b X) →
  (S.C D).Support2 k (reindexRat ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → ForwardStep (S.C D₀) v E (M ^ 3) x y →
  IsModularWeight S ι k y Γ N → absoluteConstsBounded D Γ (KernelTestBounds S k y x M A) d → d * X ^ c < Γ.relIndex (D.level2 3) →
  ∃ (w : ℕ) (f : Vec2 D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.IsAutomorphicForm 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (reindexRat α y) = 0
def LargeLevelParameterChoice : Prop := ForAllPeriodSetups S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  TangentSymplecticCorrespondence (D := D) ι (lAdicLieSpan l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).Support2 k' (reindexRat ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ boundedTwistedSet D M₀ ε,
    IsAdmissibleIsogenyFamily Γ (15 * l ^ j) (insert ι A) D.n X ∧ GradingRep D Γ N ∧ N ∣ 15 * l ^ j ∧ IsModularWeight S ι k' y Γ N ∧
    absoluteConstsBounded D Γ (KernelTestBounds S k' y (act2 (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.level2 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ UniformResiduesBelowDepth D l M₀, ‖s‖ ≤ l ^ B → FormAlgebra 1 (toPadicSquareMatrix α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.level2 3, ∃ β ∈ A, α * α₀ * ι = queryKey γ.1 * β
def LieSpanFullOrReducible : Prop := ∀ (D₀ : Datum2) U₀ y k (l : ℕ) [Fact l.Prime] (ε : SquareMatrix D₀.n (isPrimrecApproximation l)), boundedSubspaceWithPrime D₀ U₀ → hasBoundedRepresentationData D₀ → D₀.partner y = U₀ →
  Minimal (fun V => D₀.IsMinimalLie V y ∧ V ≠ ⊥) U₀ → (S.C D₀).Support2 k y → HasExactLevel D₀ ε → let targetSpace := matrixImageSpan ε (lAdicLieSpan l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  targetSpace = I ∨ ∃ subalg a h hPrime7, targetSpace ≤ subalg ∧ subalg ≤ lieNormalizer D₀.L targetSpace ∧ a ∈ targetSpace ∧ ContainsNilpotentOrbitImages D₀ y ε subalg ∧ IsOptimalLieSubalgebra D₀.L I subalg a h hPrime7 ∧ ¬ Pair D₀.L I a hPrime7
def ReductionImpliesDichotomy : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → LocalSetupExists S → ReductionDataExists → LocalLogApproximationAndSeparation S → ConjugationBoundOfFrame → LargeLevelParameterChoice S → AuxiliaryPolynomialExists4 S → NilpotentFlowVanishingBound → LieSpanFullOrReducible S
def LAdicSpanAssembly2 : Prop := Ext S → TorusDecompositionFacts → LogarithmExistence → PairExistsUnderReduction → LieSpanFullOrReducible S → LAdicLieSpanContains S
end PureShimura2.GeometricPointStabilizers
