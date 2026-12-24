/- Reading edition
Defines geometric, arithmetic and analytic hypotheses and combines uniform level bounds,
height alternatives, dimension descent and projective transfer to derive the Zilber–Pink
statement.
-/

import P.PureShimura.A.ArithmeticPeriodDomainDatum
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
open Datum2

namespace Datum2
variable (D : Datum2)
def IntegralChangeOfBasis (P : IntGL D.n) (c : ℝ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, Siegel2.LaurentPoly c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.twistedKillingForm y * P.1.map (Int.cast : ℤ → ℝ)) χ
def pointSpecialClosure (y : Vec2 D.n ℝ) : Set (Vec2 D.n ℝ) := orbitSet (D.level2 3) (D.subspaceSlice (D.partner y) y)
def HasSpecialLevel (S : Set (Vec2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.IsAdmissibleExtension U y ∧ D.PrimePowerOrbitLocalSpec U N ∧ S = orbitSet (D.level2 3) (D.subspaceSlice U y)
def KernelTestBounds (y : Vec2 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.IsAdmissibleExtension U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.partner y) ∧ D.PrimePowerOrbitLocalSpec U N
abbrev SpecialSet2 := IsSpecialSet D.L D.y₀ (D.level2 3)
variable {D} (C : D.ThetaFamilyData)
def ThetaFamilyData.Support2 (k : IntermediateField ℚ ℂ) (y : Vec2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def ThetaFamilyData.HasIntegralHeightBound (k : IntermediateField ℚ ℂ) (y : Vec2 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end Datum2
def ForAllThetaBases (P : ∀ (D : Datum2) (_ : ℕ) (κ : Type) [Fintype κ], (Vec2 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : Datum2) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def AdaptedPolynomialBasis : Prop := ∀ D : Datum2, ∃ (c : ℝ) (PP : Finset (IntGL D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ P ∈ PP, D.IntegralChangeOfBasis P c (act2 γ y)
def UniformGenusBound : Prop := ∀ (D : Datum2) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧ ∀ y, D.IntegralChangeOfBasis P c y → ∃ a ∈ 𝒞, y ∈ a.set
def QuadraticProjectionBound : Prop := ∀ (D : Datum2) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.IntegralChangeOfBasis P c y → D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U N →
  ∃ v : SquareMatrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, matrixCentralizer (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - matrixCentralizer (v *ᵥ a)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0
def ThetaBaseExistence : Prop := ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : Vec2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def CharacterizationStatement : Prop := ForAllThetaBases fun D M _ _ θ => ∀ W, Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) W ↔
  Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet (D.level2 M) W = W
def AnalyticUniformization : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ y c₀, D.LocalModelGrowth y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.TorsionMatrixCompatibility U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.subspaceSlice U (y 0)) ∧ ∀ a b,
    HasTranscendenceDegreeAtMost a (fun t => D.co D.y₀ (y t)) → HasTranscendenceDegreeAtMost b (fun t => Siegel2.F.embed2 θ c₀ (y t)) → D.hFinMod U (y 0) + 1 ≤ a + b
def PrimeFiltrationFamily : Prop := ForAllThetaBases fun D M _ _ θ => ∀ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W →
  ∃ (B : Set (Vec2 D.n ℝ)) (h : Vec2 D.n ℝ → ℂ) (U : RationalSubspace D.n), B ⊆ W ∧ h ∈ Siegel2.F.coordForm θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orbitSet (D.level2 M) B) ∧
    (∀ f f', D.IsHolomorphicAtIdentity f → D.IsHolomorphicAtIdentity f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.IsMinimalLie U y ∧ B ⊆ D.subspaceSlice U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntGL D.n),
      (∀ i, γ i ∈ D.level2 M ∧ ∀ y ∈ B, act2 (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def CountingImpliesAnalyticArc : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ (a : D.NilpotentConeData) V (ε : ℝ), Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Vec2 D.n ℝ)) (v : Vec2 D.n ℝ → SquareMatrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
      D.LocalModelGrowth y ∧ Siegel2.IsHolomorphicAtIdentity (partitionEntropy w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)
def ThetaAlgebraicityFromTorsion : Prop := ForAllThetaBases fun D M _ _ θ => ∀ U y, D.TorsionMatrixCompatibility U y →
  Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) (orbitSet (D.level2 M) (D.subspaceSlice U y)) ∧
    Siegel2.F.dim D.X (Siegel2.F.coordForm θ) (orbitSet (D.level2 M) (D.subspaceSlice U y)) = D.hFinMod U y
def GaloisTransportOfLieDomains : Prop := ∀ (S : Scheme2) (D : Datum2) σ y y' u, (S.C D).GaloisCompatibleData σ y y' u → D.sd y' = D.sd y ∧
  IsModularlyIntertwined u (D.partner y) (D.partner y') ∧ ∀ U, D.IsMinimalLie U y → ∃ U', D.IsMinimalLie U' y' ∧ IsModularlyIntertwined u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.hFinMod U' y' = D.hFinMod U y ∧
    ∀ x ∈ D.subspaceSlice U y, ∃ x' ∈ D.subspaceSlice U' y', ∃ v, (S.C D).GaloisCompatibleData σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.level2 3,
      act2 γ '' D.subspaceSlice U' y' = D.subspaceSlice U' y' ∧ sameValueAt N (v N) (γ.1 * u N)
def GaloisTransportOfHomomorphisms : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) σ α y y' y'' u u'', D.Hom D' α → C.GaloisCompatibleData σ y y' u →
  C'.GaloisCompatibleData σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ IsRationallyIntertwined u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : Datum2) {g : ℕ} (U : RationalSubspace D.n) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) (y : Vec2 D.n ℝ) (τ : Siegel2.CoordinateFamily g) : Prop :=
  D.IsMinimalLie U y ∧ τ ∈ Siegel2.siegelProof g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, Siegel2.IsInfinitesimallySymplectic (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : Vec2 D.n ℝ →ₗ[ℝ] Siegel2.MatrixFamily g ℝ, (∀ x, r (countable_algebraicClosure_rat x) = Siegel2.toR (ρ x)) ∧
      ∀ x ∈ project2 U, Siegel2.hcLe2 τ * r x - r x * Siegel2.hcLe2 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def GaloisTransportOfRealizations : Prop := ∀ (S : Scheme2) (D : Datum2) (g : ℕ) U ρ σ y y' u (τ τ' : Siegel2.CoordinateFamily g) v, Real D U ρ y τ →
  (S.C D).GaloisCompatibleData σ y y' u → Siegel2.GaloisCompatibleData σ τ τ' v → Siegel2.CongruentMod 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ IsModularlyIntertwined u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : Siegel2.MatrixFamily g ℤ), matrixCentralizer a ∈ U → matrixCentralizer b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → Siegel2.intToRat A = (d : ℚ) • ρ (matrixCentralizer a) → Siegel2.intToRat B = (d : ℚ) • ρ' (matrixCentralizer b) →
        Siegel2.CongruentMod N (v N * A) (B * v N)
def StabilizerFixesCentralizerModLevel : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y u, C.GaloisCompatibleData σ y y u → ∀ a, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def LevelThreeSpecialSetSpec : Prop := ∀ (S : Scheme2) (D : Datum2), Siegel2.F.Spec D.X ((S.C D).θ 3) D.SpecialSet2 D.pointSpecialClosure D.HasSpecialLevel ((S.C D).ζ 3)
def AdaptedValuationEstimates : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  Siegel2.F.largeCountForcesFamily D.X θ D.pointSpecialClosure D.HasSpecialLevel
def ProjectiveTransfer : Prop := (∀ D : Datum2, ∃ (r : ℕ) (θ : Vec2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  Siegel2.F.OptFinite2 D.X (Siegel2.F.coordForm θ) D.SpecialSet2) → ZilberPink2
def uniformKernelLevelBound (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  ∃ N, D.KernelTestBounds y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def uniformHeightOrSubspace (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k N, (S.C D).Support2 k y → D.KernelTestBounds y N →
  (S.C D).HasIntegralHeightBound k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RationalSubspace D.n) (X : ℕ), U ≠ ⊥ ∧
    D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.PrimePowerOrbitLocalSpec U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def uniformDimensionDescent (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k U X, (S.C D).Support2 k y → D.IsMinimalLie U y → U ≤ D.partner y → U ≠ ⊥ →
  D.PrimePowerOrbitLocalSpec U X → ∃ y₁ k₁, (S.C D).Support2 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.partner y₁) < Module.finrank ℚ (D.partner y) ∧ ∀ N₁, D.KernelTestBounds y₁ N₁ → ∃ N, D.KernelTestBounds y N ∧ N ≤ (X + N₁ + 2) ^ c
def torsionLevelFromThreeBounds (S : Scheme2) : Prop := ∀ D : Datum2, Siegel2.F.polyComplexityBound D.X ((S.C D).θ 3) D.pointSpecialClosure D.HasSpecialLevel ⊥
def TorsionBoundReduction : Prop := ∀ S, uniformKernelLevelBound S → uniformHeightOrSubspace S → uniformDimensionDescent S → torsionLevelFromThreeBounds S
def UniformDedekindZetaZeroFreeRegion : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : Scheme2 → Prop) (t : Siegel2.F.OptimalFinitenessFromBounds) (sys : ∃ S, W S) (spec : LevelThreeSpecialSetSpec) (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (st : ProjectiveTransfer)
    (exists_scheme_bound_of_orthogonality : ∀ S, W S → uniformKernelLevelBound S) (ht : ∀ S, W S → uniformKernelLevelBound S → uniformHeightOrSubspace S) (lt : ∀ S, uniformDimensionDescent S) (hcLe2 : TorsionBoundReduction) : ZilberPink2 := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (hcLe2 S (exists_scheme_bound_of_orthogonality S w) (ht S w (exists_scheme_bound_of_orthogonality S w)) (lt S) D) (relfinrank_bounds_of_orbit_card D _ _ _ b)⟩

end PureShimura2
