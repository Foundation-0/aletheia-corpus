/- Reading edition
Defines Galois-twisted correspondences between points with congruence data, product data,
theta bases and Siegel models, and states the axioms and conditional reductions linking
them toward finiteness and transport results.
-/

import P.PureShimura.M.ModularFormCountingAndCharts
import P.PureShimura.A.ArithmeticQuotientAxiomChain
import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.Siegel.L.LieDomainGaloisTransportCriteria
import P.Siegel.D.DyadicThetaDependenceHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Complex MvPolynomial PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm relImage)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)

structure GaloisCorrespondence2 (D : Datum2) where
  GaloisCompatibleData : D.CombinedMaskIndex
  wf : ∀ σ y y' u, GaloisCompatibleData σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ sameValueAt 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      sameValueAt N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, GaloisCompatibleData (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.level2 3, y' = act2 γ y ∧ ∀ N, 0 < N → sameValueAt N (u N) γ.1
  inv : ∀ σ y y' u, GaloisCompatibleData σ y y' u → ∃ u', GaloisCompatibleData σ.symm y' y u' ∧ ∀ N, 0 < N → sameValueAt N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', GaloisCompatibleData σ y y' u → GaloisCompatibleData σ' y' y'' u' → GaloisCompatibleData (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → GaloisCompatibleData σ y y' u → ∀ x ∈ D.X, ∃ x' v, GaloisCompatibleData σ x x' v ∧ sameValueAt M (v M) (u M)
section
variable {D D' E : Datum2} {n n' : ℕ}
def correspondenceOfDatum (C : D.ThetaFamilyData) : GaloisCorrespondence2 D := ⟨C.GaloisCompatibleData, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def GaloisCorrespondence2.IsConjugateAtLevel (T : GaloisCorrespondence2 D) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (N : ℕ) (x x' : Vec2 D.n ℝ) : Prop :=
  ∃ v, T.GaloisCompatibleData σ x x' v ∧ sameValueAt N (v N) (u N)
def GaloisCorrespondence2.MapsIntoAtAllLevels (T : GaloisCorrespondence2 D) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (B S : Set (Vec2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.IsConjugateAtLevel σ u N x x'
def approxClosure (D : Datum2) (M : ℕ) (W : Set (Vec2 D.n ℝ)) : Prop := Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet (D.level2 M) W = W
def LocalPowers (T : GaloisCorrespondence2 D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.GaloisCompatibleData σ y y' u → ∀ W, approxClosure D M W → approxClosure D M (relImage (T.IsConjugateAtLevel σ u M) W)
structure LocalCompatibility2 (D : Datum2) (u u' : ℕ → SquareMatrix D.n ℤ) : Prop where
  action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N') ∧ sameValueAt N (u' N) (u' N')
  monoElt : ∀ N, 0 < N → ∀ a, sameValueAt N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    sameValueAt N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → sameValueAt N (u' N * u N) 1 ∧ sameValueAt N (u N * u' N) 1
def shareChannel (u : ℕ → SquareMatrix n ℤ) (a a' : Vec2 n ℚ) : Prop := ∃ (d : ℕ) (A A' : Vec2 n ℤ), 0 < d ∧ matrixCentralizer A = (d : ℚ) • a ∧
  matrixCentralizer A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def congruentIntertwinerOn (u : ℕ → SquareMatrix n ℤ) (u₁ : ℕ → SquareMatrix n' ℤ) (U : RationalSubspace n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def bounded_generated_field_properties (D : Datum2) {R : Type} [CommRing R] (a b : Vec2 D.n R) : R := a ⬝ᵥ killingMatrix2 D.L R *ᵥ b
def IsKilledByAd (D : Datum2) (y : Vec2 D.n ℝ) (a : Vec2 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0
def IsAdjointIntertwiner (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def UniformPowerComparison (D D' : Datum2) (U : RationalSubspace D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : Vec2 D.n ℝ) (y₁ : Vec2 D'.n ℝ) : Prop :=
  D.IsMinimalLie U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ (ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def prob {R : Type} (x : Vec2 D.n R) (x' : Vec2 D'.n R) : Vec2 E.n R := Sum.elim x x' ∘ e.symm
def shiftedVertexProduct {R : Type} [Zero R] (A : SquareMatrix D.n R) (B : SquareMatrix D'.n R) : SquareMatrix E.n R := reindex e e (fromBlocks A 0 0 B)
def IsProductDatum : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (prob e x x') = shiftedVertexProduct e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', prob e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = prob e D.y₀ D'.y₀
def IsProductTriple (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D') (P : GaloisCorrespondence2 E) : Prop := ∀ σ z z' w, P.GaloisCompatibleData σ z z' w ↔ ∃ x y u x' y' u',
  T.GaloisCompatibleData σ x y u ∧ T'.GaloisCompatibleData σ x' y' u' ∧ z = prob e x x' ∧ z' = prob e y y' ∧ ∀ N, 0 < N → sameValueAt N (w N) (shiftedVertexProduct e (u N) (u' N))
def stateAt {κ κ' : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (θ' : Vec2 D'.n ℝ → κ' → ℂ) (z : Vec2 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def IsMatrixGraph (U : RationalSubspace D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : RationalSubspace E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = prob e x (α *ᵥ x)
def Pair (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D') : Prop :=
  ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : GaloisCorrespondence2 E), IsProductDatum e ∧ IsProductTriple e T T' P ∧ LocalPowers P
end

def IntegralScalingHeightBound : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : Datum2) u u', LocalCompatibility2 D u u' → ∀ U U', IsModularlyIntertwined u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', IsModularlyIntertwined u V V' → IsModularlyIntertwined u (U ⊓ V) (U' ⊓ V') ∧ IsModularlyIntertwined u (U ⊔ V) (U' ⊔ V')) ∧ IsModularlyIntertwined u (D.shiftDerivation U) (D.shiftDerivation U') ∧
  IsModularlyIntertwined u' (D.lieCenter U') (D.lieCenter U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → IsModularlyIntertwined u' U' U ∧
    ∀ N v N', D.IsCellProjection U N v → D.PrimePowerOrbitLocalSpec U' N' → ∃ v', D.IsCellProjection U' N v' ∧ ∀ M, 0 < M → sameValueAt M (u M * v) (v' * u M))
def Transfer4 : Prop := ∀ (D : Datum2) u u', LocalCompatibility2 D u u' → (∀ a a', shareChannel u a a' → shareChannel u' a' a ∧ (∀ c : ℚ, shareChannel u (c • a) (c • a')) ∧
    (∀ b b', shareChannel u b b' → shareChannel u (a + b) (a' + b') ∧ shareChannel u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ bounded_generated_field_properties D a b = bounded_generated_field_properties D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', IsModularlyIntertwined u U U' → a ∈ U → a' ∈ U') ∧ IsRationallyIntertwined u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = matrixCentralizer A → ∃ A', a' = matrixCentralizer A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : RationalSubspace D.n, (∀ a ∈ U, ∃ a' ∈ U', shareChannel u a a') → IsModularlyIntertwined u U U') ∧
  (∀ a B, IsRationallyIntertwined u u (ad D.L ℚ a) B → ∃ a', shareChannel u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), IsRationallyIntertwined u u α β → IsRationallyIntertwined u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def MatrixTransportAxioms : Prop := ∀ (D D' : Datum2) u u' v v' α, LocalCompatibility2 D u u' → LocalCompatibility2 D' v v' →
  (∀ β, IsRationallyIntertwined u v α β → β.rank = α.rank ∧ (IsAdjointIntertwiner D D' α → IsAdjointIntertwiner D D' β)) ∧ ∀ U U' β, congruentIntertwinerOn u v U α β → IsModularlyIntertwined u U U' →
    (IsModularlyIntertwined u' U' U → IsModularlyIntertwined v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ IsModularlyIntertwined v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, shareChannel u a a ∧ ∃ b, shareChannel v (α *ᵥ a) b) →
      ∃ β₁, IsRationallyIntertwined u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def FrobeniusNorm : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ y y' u, T.GaloisCompatibleData σ y y' u → (∃ u', LocalCompatibility2 D u u' ∧ T.GaloisCompatibleData σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.IsConjugateAtLevel σ u N x x' ↔ T.IsConjugateAtLevel σ.symm u' N x' x) ∧
  (∀ γ ∈ D.level2 3, ∀ y'' u'', T.GaloisCompatibleData σ (act2 γ y) y'' u'' → ∃ β ∈ D.level2 3, y'' = act2 β y' ∧
    ∀ N, 0 < N → sameValueAt N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.level2 3, T.GaloisCompatibleData σ y (act2 γ y') (fun N => γ.1 * u N) ∧ T.GaloisCompatibleData σ (act2 γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.IsConjugateAtLevel σ u M x x' → (∀ N, N ∣ M → T.IsConjugateAtLevel σ u N x x') ∧
    ∀ z z', T.IsConjugateAtLevel σ u M z z' → (z ∈ orbitSet (D.level2 M) {x} ↔ z' ∈ orbitSet (D.level2 M) {x'})

def CorrespondencePreservesClosedSets : Prop := ForAllThetaBases fun D M _ _ θ => ∀ (T : GaloisCorrespondence2 D) σ y y' u, LocalPowers T → T.GaloisCompatibleData σ y y' u → ∀ W, Siegel2.F.Closed2 D.X (coordForm θ) W →
  Siegel2.F.Closed2 D.X (coordForm θ) (relImage (T.IsConjugateAtLevel σ u M) W) ∧ (∀ x x', T.IsConjugateAtLevel σ u M x x' → (x ∈ W ↔ x' ∈ relImage (T.IsConjugateAtLevel σ u M) W)) ∧
    (Siegel2.F.Subvariety2 D.X (coordForm θ) W → Siegel2.F.Subvariety2 D.X (coordForm θ) (relImage (T.IsConjugateAtLevel σ u M) W)) ∧
    Siegel2.F.chains2 D.X (coordForm θ) (relImage (T.IsConjugateAtLevel σ u M) W) = Siegel2.F.chains2 D.X (coordForm θ) W
def PointMorphisms : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), LocalPowers (correspondenceOfDatum C)
def DiagonalAbsoluteValueEstimates : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ x' x u U y B, LocalPowers T → T.GaloisCompatibleData σ x' x u → D.TorsionMatrixCompatibility U y → x' ∈ B → B ⊆ D.X → D.IsAnalyticallyIrreducible B →
  (∀ b ∈ B, ∃ z ∈ orbitSet (D.level2 3) (D.subspaceSlice U y), T.IsConjugateAtLevel σ u 3 b z) →
    ∃ γ ∈ D.level2 3, x ∈ act2 γ '' D.subspaceSlice U y ∧ T.MapsIntoAtAllLevels σ u B (act2 γ '' D.subspaceSlice U y)
def ValuativeCertificate : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ x' x u U U' B, T.GaloisCompatibleData σ x' x u → D.IsMinimalLie U x → D.GeneralPosition2 (D.subspaceSlice U x) x →
  x' ∈ B → T.MapsIntoAtAllLevels σ u B (D.subspaceSlice U x) → D.IsMinimalLie U' x' → D.IsMonotoneSubadditive B U' → IsModularlyIntertwined u U' U
def growthStatement : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ y' y u₀ U y₀, LocalPowers T → T.GaloisCompatibleData σ y' y u₀ → D.IsMinimalLie U y₀ → ∃ U' x' x u,
  D.IsMinimalLie U' x' ∧ D.GeneralPosition2 (D.subspaceSlice U y₀) x ∧ T.GaloisCompatibleData σ x' x u ∧ IsModularlyIntertwined u U' U ∧
    relImage (flip (T.IsConjugateAtLevel σ u₀ 3)) (orbitSet (D.level2 3) (D.subspaceSlice U y₀)) ⊆ orbitSet (D.level2 3) (D.subspaceSlice U' x')
def MinimalLieDomainGaloisTransport : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ y y' u U, LocalPowers T → T.GaloisCompatibleData σ y y' u → D.IsMinimalLie U y → ∃ U', D.IsMinimalLie U' y' ∧
  IsModularlyIntertwined u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.hFinMod U' y' = D.hFinMod U y ∧
    ∀ x ∈ D.subspaceSlice U y, ∃ x' ∈ D.subspaceSlice U' y', ∃ v, T.GaloisCompatibleData σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.level2 3,
      act2 γ '' D.subspaceSlice U' y' = D.subspaceSlice U' y' ∧ sameValueAt N (v N) (γ.1 * u N)

def ProductDatumExists : Prop := ∀ D D' : Datum2, ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), IsProductDatum e
def ForAllThetaCoordinateModels (P : ∀ D D' E : Datum2, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, IsProductDatum e → P D D' E e
def productCompat : Prop := ForAllThetaCoordinateModels fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.level2 M ↔ ∃ a ∈ D.level2 M, ∃ b ∈ D'.level2 M, γ.1 = shiftedVertexProduct e a.1 b.1)) ∧
  (∀ (a : IntGL D.n) (b : IntGL D'.n), ∃ γ : IntGL E.n, γ.1 = shiftedVertexProduct e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (prob e x x') = prob e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.idx5 (shiftedVertexProduct e g g') (prob e x x') = D.idx5 g x * D'.idx5 g' x'
def BoundedEntries : Prop := ForAllThetaCoordinateModels fun D D' E e => ∀ (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D'), ∃ P : GaloisCorrespondence2 E, IsProductTriple e T T' P
def ProductClosedSetsViaThetaProducts : Prop := ForAllThetaCoordinateModels fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯
  (θ' : Vec2 D'.n ℝ → κ' → ℂ) blockFamily2, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' blockFamily2 → ∀ W, approxClosure E M W ↔ Siegel2.F.Closed2 E.X (coordForm (stateAt e θ θ')) W
def hasSizeBound : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData), Pair (correspondenceOfDatum C) (correspondenceOfDatum C')
def LeafIsExpOrbit : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → ∀ x, x ∈ D.subspaceSlice U y ↔ ∃ Y ∈ project2 U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def LinearLeafMapIntoTarget : Prop := ∀ (D D' : Datum2) U α y y₁, UniformPowerComparison D D' U α y y₁ → ∀ x ∈ D.subspaceSlice U y, y₁ + realMatrix α *ᵥ (x - y) ∈ D'.X
def ProductCompatibility3 : Prop := ForAllThetaCoordinateModels fun D D' E e => (∀ U α, ∃ G, IsMatrixGraph e U α G) ∧
  (∀ G : RationalSubspace E.n, (∀ x', prob e 0 x' ∈ G → x' = 0) → ∃ U α, IsMatrixGraph e U α G) ∧ ∀ U α G, IsMatrixGraph e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', prob e x x' ∈ project2 G ↔ x ∈ project2 U ∧ x' = realMatrix α *ᵥ x) ∧
    ∀ y y₁, E.IsMinimalLie G (prob e y y₁) ↔ UniformPowerComparison D D' U α y y₁
def PairedLeafTransport : Prop := ∀ (D D' : Datum2) (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D') σ U α y y' u y₁ yFirst v, Pair T T' → UniformPowerComparison D D' U α y y₁ →
  T.GaloisCompatibleData σ y y' u → T'.GaloisCompatibleData σ y₁ yFirst v → ∃ U' β, UniformPowerComparison D D' U' β y' yFirst ∧ IsModularlyIntertwined u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ congruentIntertwinerOn u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.subspaceSlice U y, ∃ x' ∈ D.subspaceSlice U' y',
      T.IsConjugateAtLevel σ u N x x' ∧ T'.IsConjugateAtLevel σ v N (y₁ + realMatrix α *ᵥ (x - y)) (yFirst + realMatrix β *ᵥ (x' - y'))
def BoundedSymplecticDiagonalization : Prop := ∀ D : Datum2, (∃ U, IsCompl U (D.lieCenter U) ∧ (∀ a, a ∈ D.lieCenter U ↔ ∀ x ∈ D.X, IsKilledByAd D x a) ∧
    ∀ y ∈ D.X, D.IsMinimalLie U y ∧ y ∈ project2 U ∧ ∀ V, D.IsMinimalLie V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.lieCenter (D.partner y) ↔ IsKilledByAd D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ bounded_generated_field_properties D z z → z = 0) ∧ ∀ U, D.shiftDerivation U = U → ∀ a ∈ project2 U, ∀ z ∈ project2 (D.lieCenter U), bounded_generated_field_properties D a z = 0
def IsogenyImageLevelCompatibility : Prop := ∀ (D D' : Datum2) β, D.EquivariantBasisChanges D' β → (realMatrix β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.level2 M', ∃ γ' ∈ D'.level2 M, castMap2 γ' * β = β * castMap2 γ
def Uniform2 {D D' : Datum2} (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D') (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (v : ℕ → SquareMatrix D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.IsConjugateAtLevel σ u M' x x' → T'.IsConjugateAtLevel σ v M (realMatrix α *ᵥ x) (realMatrix β *ᵥ x')
def ProjectiveHeightLaws : Prop := ∀ (D D' : Datum2) (T : GaloisCorrespondence2 D) (T' : GaloisCorrespondence2 D') σ α y y' y'' u v, Pair T T' → D.EquivariantBasisChanges D' α → T.GaloisCompatibleData σ y y' u →
  T'.GaloisCompatibleData σ (realMatrix α *ᵥ y) y'' v → ∃ β, D.EquivariantBasisChanges D' β ∧ IsRationallyIntertwined u v α β ∧ y'' = realMatrix β *ᵥ y' ∧ Uniform2 T T' σ u v α β

def RootMultiplicativeSeparation : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def SpecialPointFixingAutomorphism : Prop := ∀ (D : Datum2), ∀ y ∈ D.X, ∀ a, IsKilledByAd D y a → ∃ (α : SquareMatrix D.n ℚ) (Q : Polynomial ℚ), D.EquivariantBasisChanges D α ∧ realMatrix α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def ChartVariationExists : Prop := ∀ (D : Datum2) (T : GaloisCorrespondence2 D) σ y y' u a, Pair T T → T.GaloisCompatibleData σ y y' u → IsKilledByAd D y a → ∃ a', IsKilledByAd D y' a' ∧ shareChannel u a a'
def chartJetDet {D : Datum2} (c : ThetaCoordinateChange D) (f : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def WronskianNonvanishing : Prop := ForAllThetaBases fun D _ κ _ θ => ∀ c : ThetaCoordinateChange D, ∀ y ∈ D.X, c.N = D.hFinMod ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, chartJetDet c (fun i x => θ x (I i)) y ≠ 0
def WronskianGaloisEquivariance : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (c : ThetaCoordinateChange D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → Vec2 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.GaloisCompatibleData σ y y' u → (∀ i, D.IsAutomorphicForm M w (F i) ∧ D.IsAutomorphicForm M w (F' i)) →
  (∀ x x', C.IsConjugateAtLevel σ u M x x' → NonzeroScalarProportional (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (chartJetDet c (F ∘ I) y) * chartJetDet c (F' ∘ J) y' = σ (chartJetDet c (F ∘ J) y) * chartJetDet c (F' ∘ I) y'
def SL : Prop := ∀ (D : Datum2) α, D.EquivariantBasisChanges D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.IsAutomorphicForm M k f →
    D.IsAutomorphicForm M' k fun x => f (realMatrix α *ᵥ x) / D.idx5 (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : ThetaCoordinateChange D, ∀ y ∈ D.X,
  D.idx5 (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (realMatrix α *ᵥ c.pt v)) (c.cd y) ∧ (realMatrix α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (realMatrix α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def GaloisEquivarianceOfCharpoly : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ α β y y' u, D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → realMatrix α *ᵥ y = y → realMatrix β *ᵥ y' = y' →
  C.GaloisCompatibleData σ y y' u → Uniform2 (correspondenceOfDatum C) (correspondenceOfDatum C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def GeneralFrobAndReductionSpec : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u a a', C.GaloisCompatibleData σ y y' u → IsKilledByAd D y a → shareChannel u a a' →
  σ (I * (bounded_generated_field_properties D y (countable_algebraicClosure_rat a) : ℝ)) = I * (bounded_generated_field_properties D y' (countable_algebraicClosure_rat a') : ℝ)
def InertiaFinitenessReduction : Prop := FrobeniusNorm → K → Transfer4 → BoundedSymplecticDiagonalization → hasSizeBound → ChartVariationExists → GeneralFrobAndReductionSpec → F.InertiaFiniteness
def GaloisTransportReduction : Prop := F.SpecialLieStructure → F.SubvarietyBasicProperties → F.MinimalLieDomainProperties → F.BlockLieProducts → F.SpecialPointCountabilityAndDensity → F.hTwoLeC → FrobeniusNorm → K → PointMorphisms → MinimalLieDomainGaloisTransport → F.InertiaFiniteness → GaloisTransportOfLieDomains
def PairedTransportReduction : Prop := F.MinimalLieDomainProperties → FrobeniusNorm → K → Transfer4 → MatrixTransportAxioms → BoundedSymplecticDiagonalization → LinearLeafMapIntoTarget → hasSizeBound → PairedLeafTransport → ChartVariationExists → GeneralFrobAndReductionSpec → GaloisTransportOfHomomorphisms
def PositiveFormRigidityReduction : Prop := IntegralScalingHeightBound → FrobeniusNorm → Transfer4 → BoundedSymplecticDiagonalization → hasSizeBound → ChartVariationExists → StabilizerFixesCentralizerModLevel
def SelfCorrespondencePreservesLeafSpace : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y u U, C.GaloisCompatibleData σ y y u → D.IsMinimalLie U y → IsModularlyIntertwined u U U
def CorrespondenceCommutesWithCentralizer : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u, C.GaloisCompatibleData σ y y' u → ∀ z : SquareMatrix D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → sameValueAt N (u N * z) (z * u N)
def SchemeSpecializationReduction : Prop := Siegel2.F.GaloisTransitivity → Siegel2.F.ProductExpansionNormBounds → F.CanonicalHeights2 → F.BlockLieProducts → F.LieDomainTransportByIsomorphism → F.SpecialPointCountabilityAndDensity → F.FiniteCompatibleSubspacesAtLevel → F.LevelThreeSpecialSetDescription → HasLocalProductExpansion.HolomorphicFunctionAxioms → AdaptedPolynomialBasis → ThetaAlgebraicityFromTorsion → GaloisTransportOfLieDomains → LevelThreeSpecialSetSpec
def positiveRepresentationTraceBounds : Prop := ForAllThetaCoordinateModels fun D D' E e => ∀ (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) M U α G y y₁, 0 < M → 3 ∣ M → UniformPowerComparison D D' U α y y₁ →
  IsMatrixGraph e U α G → Siegel2.F.Subvariety2 E.X (coordForm (stateAt e (C.θ M) (C'.θ M))) (orbitSet (E.level2 M) (E.subspaceSlice G (prob e y y₁))) ∧ (D.IsSpecialPoint y → D'.IsSpecialPoint y₁ →
    Siegel2.F.idealDefinedOver (stateAt e (C.θ M) (C'.θ M)) Siegel2.F.AlgNumbers (orbitSet (E.level2 M) (E.subspaceSlice G (prob e y y₁))))

def SpannedByBounded {n : ℕ} (U : RationalSubspace n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}
def commutatorPreimage (D : Datum2) (U V : RationalSubspace D.n) : RationalSubspace D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def RationalSlTwoFrame (D : Datum2) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y : Vec2 D.n ℝ) : Prop := matrixCentralizer t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ matrixCentralizer t = 0 → IsKilledByAd D y a
def DominatingRationalVectorExists : Prop := ∀ D : Datum2, ∃ t : Vec2 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer t)) x
def HeightSizeComparisons : Prop := ∀ (D : Datum2) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer t)) x) → D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v →
  ∃ y₁ ∈ D.subspaceSlice U y, RationalSlTwoFrame D U (v *ᵥ t) y₁
def BlockStatementFamily : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U X, SpannedByBounded U X → (∀ y, D.TorsionMatrixCompatibility U y → ∃ N ≤ (X + 2) ^ c, D.PrimePowerOrbitLocalSpec U N) ∧
  ∀ V, SpannedByBounded V X → SpannedByBounded (U ⊓ V) ((X + 2) ^ c) ∧ SpannedByBounded (commutatorPreimage D U V) ((X + 2) ^ c)
def IntertwinerEntryBound : Prop := ∀ (D : Datum2) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : SquareMatrix D.n ℤ) (ν : ℝ), D.IntegralChangeOfBasis P c x → D.IntegralChangeOfBasis P' c x' →
  (Siegel2.intMatrixToReal2 A)ᵀ * D.twistedKillingForm x' = D.twistedKillingForm x * Siegel2.intMatrixToReal2 B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def hMulLe17 : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y u U t y₁, C.GaloisCompatibleData σ y y u → D.IsMinimalLie U y → y₁ ∈ D.subspaceSlice U y → RationalSlTwoFrame D U t y₁ →
  ∃ t' x v, x ∈ D.subspaceSlice U y ∧ C.GaloisCompatibleData σ y₁ x v ∧ RationalSlTwoFrame D U t' x ∧ bounded_generated_field_properties D t' t' = bounded_generated_field_properties D t t
def hBetaLe5 : Prop := ∀ (D : Datum2) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.IntegralChangeOfBasis P c y → D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U X →
  ∃ S : Finset (Vec2 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.subspaceSlice U y, ∀ γ ∈ D.level2 3, RationalSlTwoFrame D U t x → |bounded_generated_field_properties D t t| ≤ Y →
    D.IntegralChangeOfBasis P' c (act2 γ x) → act2 γ x ∈ S
def ValuationMatrixBounds : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y, C.Support2 k y → (∀ γ ∈ D.level2 3, C.Support2 k (act2 γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.GaloisCompatibleData σ y y u) ∧ ∀ x (S : Finset (Vec2 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.GaloisCompatibleData σ x x' v) →
      ∃ k₁, C.Support2 k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def StepDescentProperty : Prop := ∀ D : Datum2, (∀ U t y x, D.IsMinimalLie U y → U ≤ D.partner y → U ≠ ⊥ → x ∈ D.subspaceSlice U y → RationalSlTwoFrame D U t x → D.partner x < D.partner y) ∧
  ∀ y ∈ D.X, (∃ N, D.KernelTestBounds y N) ∧ ∀ N, D.KernelTestBounds y N → (∀ γ ∈ D.level2 3, D.KernelTestBounds (act2 γ y) N) ∧
    ∃ U, D.IsAdmissibleExtension U y ∧ D.hFinMod U y = D.sd y ∧ D.PrimePowerOrbitLocalSpec U N
def relationAxioms : Prop := ∀ D : Datum2, ∃ k : ℕ, ∀ U y x X N₁, D.TorsionMatrixCompatibility U y → U ≤ D.partner y → x ∈ D.subspaceSlice U y → D.PrimePowerOrbitLocalSpec U X → D.KernelTestBounds x N₁ →
  ∃ N, D.KernelTestBounds y N ∧ N ≤ (X + N₁ + 2) ^ k
def uniformDescentFromAuxiliaryBounds : Prop := AdaptedPolynomialBasis → QuadraticProjectionBound → F.CanonicalHeights2 → F.LieDomainTransportByIsomorphism → FrobeniusNorm → DominatingRationalVectorExists → HeightSizeComparisons → hMulLe17 → hBetaLe5 → ValuationMatrixBounds → StepDescentProperty → relationAxioms → ∀ S, uniformDimensionDescent S
def LevelThreeDescriptionReduction : Prop := Siegel2.ThetaAndLieBounds.ValuationBoundStatement → F.LevelThreeSpecialSetDescription → StepDescentProperty → TorsionBoundReduction

def IsSiegelModel {g : ℕ} (D : Datum2) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) (π : Siegel2.CoordinateFamily g → Vec2 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, Siegel2.IsInfinitesimallySymplectic A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = matrixCentralizer b) ↔ ∃ B, ρ a = Siegel2.intToRat B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (Siegel2.siegelProof g) D.X ∧
  ∀ τ ∈ Siegel2.siegelProof g, Siegel2.hcLe2 τ = (2 : ℝ) • ∑ i, π τ i • Siegel2.toR (ρ (Pi.single i 1))
def ForAllPeriodSetups (P : ∀ (g : ℕ) (D : Datum2), (Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) → (Siegel2.CoordinateFamily g → Vec2 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, IsSiegelModel D ρ π → P g D ρ π
def SiegelModelExists : Prop := ∀ g, ∃ (D : Datum2) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ), ∃ π, IsSiegelModel D ρ π
def ArithmeticElementsLiftToSiegel : Prop := ForAllPeriodSetups fun g D ρ _ => ∀ γ, IsAut2 D.L D.y₀ γ → ∃ β : Siegel2.SubFamily g, ∀ a, ρ (castMap2 γ *ᵥ a) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * ρ a
def IsSiegelCorrespondence {g : ℕ} {D : Datum2} (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) (π : Siegel2.CoordinateFamily g → Vec2 D.n ℝ) (T : GaloisCorrespondence2 D) : Prop := ∀ σ x x' u,
  T.GaloisCompatibleData σ x x' u ↔ sameValueAt 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : Siegel2.SubFamily g, Siegel2.GaloisCompatibleData σ τ τ' v ∧ x = π τ ∧ x' = π (Siegel2.act2 β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, Siegel2.intToRat A = ρ (matrixCentralizer a) → Siegel2.intToRat B = ρ (matrixCentralizer (u N *ᵥ a)) → Siegel2.CongruentMod N (β.1 * v N * A) (B * (β.1 * v N))
def GaloisConjugationStatement : Prop := ForAllPeriodSetups fun _ D ρ π => ∃ T : GaloisCorrespondence2 D, IsSiegelCorrespondence ρ π T ∧ ∀ σ τ τ' v, Siegel2.GaloisCompatibleData σ τ τ' v → Siegel2.CongruentMod 3 (v 3) 1 →
  ∃ u, T.GaloisCompatibleData σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, Siegel2.intToRat A = ρ (matrixCentralizer a) → Siegel2.intToRat B = ρ (matrixCentralizer (u N *ᵥ a)) →
    Siegel2.CongruentMod N (v N * A) (B * v N)
structure GrowthHypothesis (D : Datum2) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) : Prop where
  coordForm : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.IsAutomorphicForm M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, NonzeroScalarProportional (θ y) (θ y') → y' ∈ orbitSet (D.level2 M) {y}
  theta_tangent_eq_zero_of_proportional : ∀ y, D.LocalModelGrowth y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  boundedCoannihilator : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ orbitSet (D.level2 M') K
def boundedThetaComparisonData : Prop := ∀ (D : Datum2) M M' k (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ), GrowthHypothesis D M M' k θ →
  ∀ W, approxClosure D M W → Siegel2.F.Closed2 D.X (coordForm θ) W
def ThetaBaseProducts : Prop := ForAllThetaCoordinateModels fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : Vec2 D.n ℝ → κ → ℂ)
  (θ' : Vec2 D'.n ℝ → κ' → ℂ), GrowthHypothesis D M M' k θ → GrowthHypothesis D' M M' k' θ' → GrowthHypothesis E M M' (k * k')
    (stateAt e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def CorrespondenceActsOnThetaBases : Prop := ForAllPeriodSetups fun _ D ρ π => ∀ T, IsSiegelCorrespondence ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : Vec2 D.n ℝ → Fin r → ℂ),
  GrowthHypothesis D M M' k θ ∧ ∀ σ y y' u, T.GaloisCompatibleData σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.IsConjugateAtLevel σ u M' x x' → NonzeroScalarProportional (fun i => σ (θ x i)) (A *ᵥ θ x')
def HasPermutationExpansion : Prop := ForAllPeriodSetups fun _ _ ρ π => ∀ T, IsSiegelCorrespondence ρ π T → ∀ (D : Datum2) (C : D.ThetaFamilyData), Pair (correspondenceOfDatum C) T
def SiegelPairingReduction : Prop := FrobeniusNorm → K → MatrixTransportAxioms → PairedLeafTransport → SiegelModelExists → GaloisConjugationStatement → HasPermutationExpansion → GaloisTransportOfRealizations
end PureShimura2.LinearGroup
