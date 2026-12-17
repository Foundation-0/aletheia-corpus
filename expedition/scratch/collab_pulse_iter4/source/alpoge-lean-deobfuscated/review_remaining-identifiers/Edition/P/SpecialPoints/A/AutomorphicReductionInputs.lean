/- Reading edition
Introduces a stronger Ackermann growth hypothesis, a canonical source choice of theta
data, an infimum of witnesses in extended naturals, and the hypotheses packaged into the
automorphic reduction statements.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 PureShimura2.Datum2 Matrix

def hFirstFamily : ℕ → ℕ := ack 13
structure StrongGrowth (F : ℕ → ℕ) : Prop extends MonotoneWithAckermannLowerBound F where
  hAtZero3 : ∀ R, hFirstFamily R ≤ F R
def SourceSlot {D : Datum2} (C : D.ThetaFamilyData) : Prop := ∃ h : existsAdmissibleThetaChoice hFirstFamily, C = h.choose.C D
theorem SourceSlot.rankStructure {D D' : Datum2} {C : D.ThetaFamilyData} {C' : D'.ThetaFamilyData} (h : SourceSlot C) (h' : SourceSlot C') : ∃ S, ExplicitInequalities2 hFirstFamily S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem exists_choice_with_source (h : existsAdmissibleThetaChoice hFirstFamily) : ∃ S, ExplicitInequalities2 hFirstFamily S ∧ ∀ D, SourceSlot (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def leastWitness (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem leastWitness_le {P : ℕ → Prop} {R : ℕ} (h : P R) : leastWitness P ≤ R := iInf₂_le R h
theorem of_leastWitness_le {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : leastWitness P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ leastWitness P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def forAllGenerators (P : ∀ D : Datum2, D.ThetaFamilyData → ℕ → ℕ → Prop) : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M R, isBoundedDatum D R → SourceSlot C → logT M R → P D C M R
def ArithmeticFormBounds : Prop := forAllGenerators fun D C M R => PureShimuraBounds2.F.GaussianFiltrationData D M (C.θ M) (F R) (countingSlotDegree D.n (F R))
def eventualGaussianFiltration : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, PureShimuraBounds2.F.GaussianFiltrationData D M (C.θ M) b (countingSlotDegree D.n b)
def sourceThreeBounds : Prop := forAllGenerators fun _ C _ R => kernelLevelBound C (F R) ∧ heightOrSubspaceAlt C (F R) ∧ dimensionDescentStep C (F R)
def sourceTorsionLevel : Prop := forAllGenerators fun D C M R => PureShimuraBounds2.F.polyTorsionLevelBound D M (C.θ M) (F R)
def torsionLevelOfIterate : Prop := ∀ F, StrongGrowth F → sourceThreeBounds F → sourceTorsionLevel (hxPolar F)
def PeriodCoordinatesSatisfyDomain : Prop := forAllGenerators fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ImportedModel D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds2.F.AuxiliaryBounds D (C.θ M) θ' ζ' a
def transferAcrossDomain : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ J' ∈ hermitianDomain2 L J, (∀ Γ s c, (Index2 L J Γ s → Index2 L J' Γ s) ∧
  (HasComponentBounds L J' Γ c → HasComponentBounds L J Γ c)) ∧ ∀ M R r (θ' : Fin r → Frame2 L J' → ℂ) ζ c k, ImportedModel L J' θ' M R ζ → UniformCoordinateBounds L J' θ' M ζ c k →
    ∃ θ : Fin r → Frame2 L J → ℂ, ImportedModel L J θ M R ζ ∧ UniformCoordinateBounds L J θ M ζ c k
structure ReductionInputs : Prop where
  inducedMap : StrongGrowth F ∧ ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R
  hFinMod : existsAdmissibleThetaChoice hFirstFamily
  hyPos : approxPoint F
  chartData2 : ArithmeticFormBounds F
  hcLe2 : sourceTorsionLevel F
def AutomorphicZilberPinkReduction : Prop := PureShimuraBounds2.F.SpecialStructureSpec → PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds → transferAcrossDomain → ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → CombinedExplicitBoundsForm ∧ BoundedCoordinatesExist
def nonuniformReduction : Prop := PureShimuraBounds2.F.SpecialStructureSpec → PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds → PureShimuraBounds2.F.sourceTorsionLevel → PureShimuraBounds2.F.PeriodCoordinatesSatisfyDomain → (∃ S, PureShimura2.torsionLevelFromThreeBounds S) → eventualGaussianFiltration → UniformPointCoordinateBounds

end PureShimuraBounds2
