/- Reading edition
Defines product special sets via the shifted product embedding and rational period maps,
then states that closedness, optimality and dimension transfer through products, feeding
qualitative and faithful component bound reductions.
-/

import P.SpecialSubvarieties.Z.ZilberPinkReductionStatements
import P.MixedShimura.O.OptimalCountingInputStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar)
open ZilberPink3 (CoordinateRelationDegreeBound)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open Siegel2.F (coordForm)

section
variable {g r j : ℕ} {B : MixedDatum g} {B' : MixedDatum (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def shiftedVertexProduct (p : Fin j → B.P r) : B'.P (r * j) := (MixedShimura2.periodMatrix3.shiftedVertexProduct j fun i => (p i).1, PureShimuraBounds2.U.shiftedVertexProduct e fun i => (p i).2)
def down2 (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ levelOrbit M {p i}) ∧ shiftedVertexProduct e p ∈ W}
def isProductSpecial (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, IsAdmissibleExtension l (shiftedVertexProduct e p) ∧ pairedLocus l (shiftedVertexProduct e p) ⊆ Set.range (shiftedVertexProduct e) ∧ Z = down2 e M (pairedLocus l (shiftedVertexProduct e p))
def productSpecialClosure (p : Fin j → B.P r) : Set (Fin j → B.P r) := down2 e M (pairedLocus (specialHull ⊥ (shiftedVertexProduct e p)) (shiftedVertexProduct e p))
end
def ForAllPowerOfTwoBlocks (Q : ∀ (g r j : ℕ) (B : MixedDatum g) (B' : MixedDatum (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, PureShimuraBounds2.U.PowerOfTwoConstraints e → Q g r j B B' e
structure RationalPeriodMap {g : ℕ} (B : MixedDatum g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) : Prop where
  level2 : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, MixedShimura2.Good g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, Siegel2.F.ImportedModel (B.X r) (stateAt (MixedShimura2.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, Siegel2.NonzeroScalarProportional (stateAt (MixedShimura2.co M) θ x) (stateAt (MixedShimura2.co M) θ z) ↔ z ∈ levelOrbit M {x}
  alg : ∀ (l : B.L r) x, TorsionMatrixCompatibility l x → Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) ∧
    Siegel2.F.dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) = hFinMod l x
def RationalPeriodMapEventually : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ r (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → RationalPeriodMap B r M θ
def RationalPeriodMapAtLevel : Prop := ∀ g M, ZilberPink3.logT 7 g M → ∀ r (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → RationalPeriodMap B r M θ
def BlockDiagonalCompat : Prop := ForAllPowerOfTwoBlocks fun g r j B B' e => Function.Injective (shiftedVertexProduct (r := r) e) ∧ (∀ p, shiftedVertexProduct e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, IsAdmissibleExtension k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (shiftedVertexProduct (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, TorsionMatrixCompatibility l (shiftedVertexProduct e p) → ∃ k, TorsionMatrixCompatibility k (p i) ∧ pairedLocus k (p i) = {z | shiftedVertexProduct e (Function.update p i z) ∈ pairedLocus l (shiftedVertexProduct e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), TorsionMatrixCompatibility l x → (∀ i, p i ∈ pairedLocus l x) →
    hFinMod (specialHull ⊥ (shiftedVertexProduct e p)) (shiftedVertexProduct e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, hFinMod (l ⊓ specialHull ⊥ (p i)) (p i)
def ProductClosedTransfer : Prop := ForAllPowerOfTwoBlocks fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  RationalPeriodMap B r M θ → RationalPeriodMap B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, stateAt (MixedShimura2.co M) θ (p i) (c i)
  (∀ Z, Siegel2.F.Closed2 X (coordForm Θ) Z → Siegel2.F.Closed2 (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) (levelOrbit M' (shiftedVertexProduct e '' Z))) ∧
  ∀ W ⊆ levelOrbit M' (shiftedVertexProduct e '' X), Siegel2.F.Subvariety2 (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) W → Siegel2.F.Subvariety2 X (coordForm Θ) (down2 e M W) ∧
    Siegel2.F.dim X (coordForm Θ) (down2 e M W) = Siegel2.F.dim (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) W
def ProductOptimalTransfer : Prop := ForAllPowerOfTwoBlocks fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  RationalPeriodMap B r M θ → RationalPeriodMap B' (r * j) M' θ' → PowerOfTwoConstraints (B.X r) (stateAt (MixedShimura2.co M) θ) (SpecialSet2 M ⊥) (uniformAuxiliaryCoordinateData M ⊥) j ((g + r) ^ 2 + B.E.n) (isProductSpecial e M) (productSpecialClosure e M) ∧
  ∀ Z W, Siegel2.F.Closed2 (Set.univ.pi fun _ => B.X r) (coordForm fun p (c : Fin j → _) => ∏ i, stateAt (MixedShimura2.co M) θ (p i) (c i)) Z →
    Siegel2.F.Optimal2 (Set.univ.pi fun _ => B.X r) (coordForm fun p (c : Fin j → _) => ∏ i, stateAt (MixedShimura2.co M) θ (p i) (c i)) (isProductSpecial e M) Z W →
      ∃ W', Siegel2.F.Optimal2 (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) (SpecialSet2 M' ⊥) (levelOrbit M' (shiftedVertexProduct e '' Z)) W' ∧ W = down2 e M W'
def ProductTransferReduction : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → BlockDiagonalCompat → ProductClosedTransfer → ProductOptimalTransfer
def optimalBoundsExist (S : Scheme2) : Prop := ∀ g r M (B : MixedDatum g), RationalPeriodMap B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ optimalBoundsOfDegree (B.X r) (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) (SpecialSet2 M ⊥) c
def OptimalBoundsReduction : Prop := RationalPeriodMapEventually → ProductOptimalTransfer → KeyVanishingStatement → IterationCountBound → ∀ S, SpecialSetConclusion S → optimalBoundsExist S

def ForAllRationalPeriodMaps (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) (_ : CoordinateRankEmbedding D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (IntGL n) → Prop) : Prop :=
  forAllCoordinateEmbeddings fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, RationalPeriodMap B r M θ → e.IsLevelCompatible M Γ → Q n D μ₀ g r B 𝔲 e M _ (stateAt (MixedShimura2.co M) θ) Γ
def ComponentBoundsFromOptimal : Prop := ForAllRationalPeriodMaps fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), ScaleAtLeast65536 b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → CutOutCorrespondence e Θ M Γ c → optimalBoundsOfDegree (B.X r) Θ (SpecialSet2 M ⊥) c' → HasComponentBounds D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def UniformBoundsExist : Prop := ForAllRationalPeriodMaps fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ CutOutCorrespondence e Θ M Γ c
def QualitativeReduction : Prop := ThetaBaseExistence → coordinateEmbeddingExists → compatibleLevelsExist → RationalPeriodMapEventually → ComponentBoundsFromOptimal → ComponentBoundsTransfer → UniformBoundsExist → ∀ S, optimalBoundsExist S → QualitativeComponentBoundsForm
def FaithfulActionFromPeriods : Prop := RationalPeriodMapAtLevel → ComponentBoundsFromOptimal → ComponentBoundsTransfer → MixedShimura2.periodMatrix3.TrivialUnipotentOptimal → ∀ F, MonotoneWithAckermannLowerBound F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 10 R) → PureEmbeddingExists F → CompatibleLevelSubgroup F → PureEmbeddingBounds F → FaithfulActionComponentBoundsForm
end ShimuraComponentBounds
