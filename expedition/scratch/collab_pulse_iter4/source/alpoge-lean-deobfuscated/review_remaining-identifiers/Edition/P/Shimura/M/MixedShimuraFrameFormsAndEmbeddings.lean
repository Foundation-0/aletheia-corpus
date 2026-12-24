/- Reading edition
Defines weighted holomorphic frame functions and embedding compatibility, then formulates
conditions relating period domains, arithmetic actions, closed sets and subvarieties.
-/

import P.Shimura.E.ExpansionContextSpecialStructure

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ)
structure IsWeightedFrameForm (k : ℕ) (χ : Vec2 n ℚ) (f : Frame2 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsAdaptedFrame2 D μ₀ μ B}
  wt : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ∀ g : SquareMatrix (complexDimension2 D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ inducedMap D.L D.w ℂ 2, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * f B
  tagCoordMap : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def polynomialGrowthFunctions : Set (Vec2 n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (Vec2 n ℚ)) (f : Vec2 n ℚ → Frame2 D μ₀ → ℂ),
  (∀ χ ∈ s, IsWeightedFrameForm D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : Vec2 n ℂ) : SquareMatrix n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def ActionCompatibilityData.trivialValue2 : ActionCompatibilityData n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, inducedMap] }
structure CoordinateRankEmbedding {g : ℕ} (r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) where
  ρ : Vec2 n ℚ →ₗ[ℚ] Siegel2.MatrixFamily (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : Vec2 n ℂ → B.P r
  hyPolar : MixedShimura2.Special2.depth4 𝔲 ∧ ∀ A, A ∈ MixedShimura2.modular_uniform_below_budget g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  monoElt : ∀ x, MixedShimura2.IsParabolicInfinitesimal (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -MixedShimura2.lowerRightBlock2 g r ∧
    ∀ x ∈ inducedMap D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ inducedMap D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ hermitianDomain2 D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ permutationTags x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    MixedShimura2.inducedMap x.1 = (2 * I) • ∑ i, μ i • MixedShimura2.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → Vec2 n ℚ) i => ∑ j, ρ (v j) (MixedShimura2.e3 g r (.inl i)) (MixedShimura2.e3 g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ inducedMap D.L D.w ℚ 1} Set.univ
  localShiftPoint : ∀ s ∈ inducedMap D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
def CoordinateRankEmbedding.hLabelCoord (U : RationalSubspace n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = MixedShimura2.castBlock (e.ρ x) ∧ z = LinearGroup.prob B.e a (e.α *ᵥ x)})
def CoordinateRankEmbedding.IsLevelCompatible (M : ℕ) (Γ : Subgroup (IntGL n)) : Prop := IsArithmeticSubgroup D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ B.D.level2 M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x) ∧
  ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, (e.σ μ' ∈ levelOrbit M {e.σ μ} ↔ Eqv D.trivialValue2 Γ μ μ') ∧
    (e.σ μ' ∈ levelOrbit M (pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def forAllPeriodPoints (Q : ∀ (n : ℕ), ActionCompatibilityData n → Vec2 n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ periodPoints2 D → Q n D μ₀
def forAllCoordinateEmbeddings (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r), CoordinateRankEmbedding D μ₀ r B 𝔲 → Prop) : Prop :=
  forAllPeriodPoints fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def ForAllEmbeddedDomainCoordinates (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (_ : Vec2 n ℂ) (κ : Type) [Fintype κ], (Vec2 n ℂ → κ → ℂ) → Subgroup (IntGL n) → Prop) : Prop :=
  ForAllProductCoordinates fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : CoordinateRankEmbedding D μ₀ r B 𝔲) Γ, μ₀ ∈ periodPoints2 D → e.IsLevelCompatible M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def existsWeightZeroQuotient : Prop := ∀ n (D : ActionCompatibilityData n) J₀, IsHodgeGenerator D J₀ → ∃ (D' : Datum2) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ inducedMap D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ inducedMap D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = realMatrix α *ᵥ J₀ ∧ Set.BijOn (realMatrix α).mulVec (connectedComponentIn {J | IsHodgeGenerator D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | IsHodgeGenerator D J} J₀, ∀ z ∈ inducedMap D.L D.w ℚ 0, α *ᵥ z = 0 → countable_algebraicClosure_rat z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (J - J₀) = 0
def coordinateEmbeddingExists : Prop := forAllPeriodPoints fun _ D μ₀ => ∃ g r, ∃ (B : MixedDatum g), ∃ 𝔲, Nonempty (CoordinateRankEmbedding D μ₀ r B 𝔲)
def embeddingDomainCorrespondence : Prop := forAllCoordinateEmbeddings fun _ D μ₀ g _ _ 𝔲 e => hFinMod (e.hLabelCoord ⊤) (e.σ μ₀) = complexDimension2 D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : RationalSubspace _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ domain2 D μ₀ U, IsAdmissibleExtension (e.hLabelCoord U) (e.σ μ) ∧
    (D.u ≤ U → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ (e.hLabelCoord U).1) ∧ pairedLocus (e.hLabelCoord U) (e.σ μ) = e.σ '' domain2 D μ₀ U) ∧
  ∀ l, ∀ μ ∈ hermitianDomain2 D μ₀, IsAdmissibleExtension l (e.σ μ) → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 → ∃ U : RationalSubspace _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    domain2 D μ₀ U = {μ' ∈ hermitianDomain2 D μ₀ | e.σ μ' ∈ pairedLocus l (e.σ μ)}
def convexFrameParametrization : Prop := forAllPeriodPoints fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (Ω : Set (Vec2 (complexDimension2 D μ₀) ℂ)) (Φ : Vec2 (complexDimension2 D μ₀) ℂ → Vec2 n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (hermitianDomain2 D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, IsAdaptedFrame2 D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, IsAdaptedFrame2 D μ₀ μ F → IsAdaptedFrame2 D μ₀ μ' F → μ = μ'
def domainAutomorphismProperties : Prop := forAllPeriodPoints fun n D μ₀ => (∀ a b, IsAut2 D μ₀ a → IsAut2 D μ₀ b → IsAut2 D μ₀ (a * b) ∧ IsAut2 D μ₀ a⁻¹) ∧
  (∀ μ ∈ hermitianDomain2 D μ₀, (∀ s ∈ inducedMap D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ hermitianDomain2 D μ₀) ∧
    (∃ a s, IsAut2 D μ₀ a ∧ s ∈ inducedMap D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', IsArithmeticSubgroup D μ₀ Γ → IsArithmeticSubgroup D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', IsArithmeticSubgroup D μ₀ Λ ∧
    ∀ γ : IntGL n, IsAut2 D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def formClosureAndSeparation : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ, IsArithmeticSubgroup D μ₀ Γ →
  (∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W ↔ Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W ∧ MixedShimura2.hull2 (Eqv D Γ) W = W) ∧
  ∀ μ ∈ hermitianDomain2 D μ₀, ∀ T ⊆ hermitianDomain2 D μ₀, T.Finite → μ ∉ MixedShimura2.hull2 (Eqv D Γ) T → ∃ F ∈ forms2 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def compatibleLevelsExist : Prop := forAllCoordinateEmbeddings fun _ _ _ _ _ _ _ e => Siegel2.EventuallyOnPositiveMultiples fun M => ∃ Γ, e.IsLevelCompatible M Γ
def CoordinateClosedImpliesGrowthClosed : Prop := ForAllEmbeddedDomainCoordinates fun _ D μ₀ _ _ Θ _ => ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm Θ) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W
def invariantCoordinateExtension : Prop := ∀ (G : FunctionalTranscendence.ActionDatum) (m : Type) [Fintype m] (U : FunctionalTranscendence.Uniform2 G m) P (Λ : Subgroup (FunctionalTranscendence.SubFamily G)) (φ : FunctionalTranscendence.Point3 G → ℂ), FunctionalTranscendence.IsDefiningPrime U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (FunctionalTranscendence.act5 γ v) = φ v) → FunctionalTranscendence.ShiftChainCondition U φ →
    ∃ U' : FunctionalTranscendence.Uniform2 G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', FunctionalTranscendence.IsDefiningPrime U' P'
def FormClosedImpliesCoordinateClosed : Prop := ForAllEmbeddedDomainCoordinates fun _ D μ₀ _ _ Θ Γ => ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm Θ) W
def distinguishedSetsAreSubvarieties : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ S, IsArithmeticSubgroup D μ₀ Γ → IsSpecialSet D μ₀ Γ S → Siegel2.F.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) S
def mixedShimuraReduction : Prop := ThetaBaseExistence → frameTransportUnderBasisChange → SpecialSubvarietyAxioms → FamilyCriterionAndCountableCover → coordinateEmbeddingExists → embeddingDomainCorrespondence → domainAutomorphismProperties → formClosureAndSeparation → compatibleLevelsExist → CoordinateClosedImpliesGrowthClosed → FormClosedImpliesCoordinateClosed → distinguishedSetsAreSubvarieties → (∀ S, SchemeSpecializationData S) → ConclusionFromSpecialSet
end MixedShimura3
