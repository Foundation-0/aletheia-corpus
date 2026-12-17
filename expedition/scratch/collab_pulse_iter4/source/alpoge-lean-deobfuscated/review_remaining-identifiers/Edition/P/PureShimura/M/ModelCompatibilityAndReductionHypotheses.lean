/- Reading edition
Defines a compatibility structure linking an abstract function field model with a concrete
theta model, and packages the form characterization, auxiliary, gradient and descent
statements feeding the main reduction.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.G.GoodReductionIntermediateStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix PureShimura2.normProduct CompatibleTransport
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)

structure Compat {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel) (ε : m.κ ≃ Fin (C.r 3)) (W : CompatibleTransport D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ normalizationMatrix.IsScaledLinearChange C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = ModPFrobenius.algToOmega T c
  ev : ∀ x a z, W.consistentBlockSum (o.pr x) a z ↔ matrixSubring2.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  algRoot : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def ForAllCompatibleModels (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} (_ : TorsionExponents T D) (m : T.termModel) (_ : m.κ ≃ Fin (C.r 3)) (W : CompatibleTransport D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (N : ℕ), (W.FieldOfDefinition H N → W.FieldOfDefinition H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, Compat o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def FormCharacterization : Prop := ForAllCompatibleModels fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.extendedDegree j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.normalization4 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.extendedDegree j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, IsPositiveMultipleOfThree M →
    isBoundedMeasurable2.GradingRep (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.extendedDegree j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def FirstAuxIndex : Prop := ForAllCompatibleModels fun o m ε W _ _ _ _ F => ProjectionConclusion (F · |>.loc) ∧ ProjectionConclusion (F · |>.den) ∧ ProjectionConclusion (F · |>.pull) ∧ ProjectionConclusion (F · |>.val) ∧ ProjectionConclusion (F · |>.spliceComm) ∧
  ProjectionConclusion (F · |>.grading_rep) ∧ ProjectionConclusion (F · |>.reg) ∧ ProjectionConclusion (F · |>.periodPoints2) ∧ ProjectionConclusion (F · |>.sep) ∧ ProjectionConclusion (F · |>.free) ∧ ProjectionConclusion (F · |>.norm2) ∧ W.shareChannel o m ε.symm
def SecondAuxIndex : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) T (o : TorsionExponents T D) m, Is o 1 C 3 m → ∃ K₀ : TriBits, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : CompatibleTransport D C s K) ψ l
  (H : Transfer4.WeightedLieData s.N l) N, Compat o m ε W ψ → K₀ ≤ K → ProjectionConclusion (FieldOfDefinition.act (W := W) (H := H) (N := N)) ∧ ProjectionConclusion (FieldOfDefinition.exists_finite_valuation_conditions (W := W) (H := H) (N := N))
def EtaleReductionAndChartTransfer : Prop := ForAllCompatibleModels fun {D _ _ _ _} o m _ W _ _ _ N F => ProjectionConclusion (F · |>.fin) → ProjectionConclusion (F · |>.gen) → ProjectionConclusion (F · |>.levelSubgroupEtaleReduction_holds) ∧
  ∀ (V : ValuationSubring ℂ) M A, IsPositiveMultipleOfThree M → V.valuation N = 1 → isBoundedMeasurable2.GradingRep (D' := D) o 1 M A → m.EtaleIdentityChart V A → W.EtaleIdentityChart V.toSubring M
def hFamily7 : Prop := ForAllCompatibleModels fun {D _ _ _ _} o m _ W _ _ H N _ => W.FieldOfDefinition H N → ∀ p (v : Place2 p), ModPFrobenius.TaggedIndex m v.V p → ¬ p ∣ N → ProjectionConclusion (GoodPrimeData.zeta_statement (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → isBoundedMeasurable2.GradingRep (D' := D) o 1 M A → IsPositiveMultipleOfThree M → m.EtaleIdentityChart v.V A) → ProjectionConclusion (GoodPrimeData.witnessRelation (W := W) (N := N) (v := v)))
def hFamilyBound2 : Prop := matrixSubring2.ForAllModels2 fun {T D} o m => ∀ (C : D.ThetaFamilyData) ε, Is o 1 C 3 m → normalizationMatrix.IsScaledLinearChange C o m ε → ∀ (N : ℕ) (K₁ : TriBits), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : TriBits) (W : CompatibleTransport D C s K) (ψ : W.F ≃+* T.F),
    normalizationMatrix.IsWeightLabelMatch s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ Compat o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.FieldOfDefinition H N₀ → W.FieldOfDefinition H N₀, ProjectionConclusion (F · |>.fin) ∧ ProjectionConclusion (F · |>.gen) ∧ ProjectionConclusion (F · |>.cast_val_of_dvd) ∧
        ProjectionConclusion (F · |>.intervalProjection2) ∧ ProjectionConclusion (F · |>.bounded_of_bounded_mul) ∧ ProjectionConclusion (F · |>.fr) ∧ ProjectionConclusion (F · |>.arithmetic_action_preserves_curve) ∧ ProjectionConclusion (F · |>.hk)
def mainReductionStatement : Prop := isBoundedMeasurable2.FullModelReductionAbove → isBoundedMeasurable2.KummerInertiaRootGeneration → isBoundedMeasurable2.vanishingCriterion → isBoundedMeasurable2.ModelProjectionProperties → isBoundedMeasurable2.Level3GaloisActionLift → ModPFrobenius.totalVGram → Lattice3.integral_closure_graded_description → Lattice3.CoprimeSimilitudeZpowersSpec → Lattice3.SpecialPointGaloisTriviality → Lattice3.BoundedWeightEigenbasis → heckeOperatorAxioms → renamingAwayTransfer → FormCharacterization → FirstAuxIndex → SecondAuxIndex →
  EtaleReductionAndChartTransfer → hFamily7 → hFamilyBound2 → ∀ S, GoodReductionAndHeckeBounds S → firstStageValue S

end PureShimura2.extendLie
