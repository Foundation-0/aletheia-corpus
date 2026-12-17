/- Reading edition
Defines and bundles quantitative hypotheses on filtration heights, reduction errors, ideal
representatives, short generators, coordinate comparisons, and approximation by auxiliary
filtrations.
-/

module
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

def Ext.galoisConjugateBasis {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ)

def discretizeHeightBound : Prop := ∀ (x : PartitionPath CoordSlot) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.IsFinitelyAdapted →
  h.isFiniteBasic (((h.W.F x).discretize δ θ hδ).truncate2 a) ∧
    h.negativeDegreeIntegral (((h.W.F x).discretize δ θ hδ).truncate2 a) ≤ supportedSet * (norm2 (h.W.F x) + δ)

def goodReductionBound : Prop := ∀ {k : ℕ} (E : h.ExpansionData k), ∃ reductionDefect : Place2 L → ℝ, (∀ p, 0 ≤ reductionDefect p) ∧
  (∀ s : Finset (Place2 L), ∑ p ∈ s, reductionDefect p * h.logPrimeWeight p ≤
    2 * E.degree2 * (∑ v, h.negativeDegreeIntegral (E.z v) + supportedSet * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2))) ∧
  ∀ (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k), E.IsReduction p E' →
    (∀ (q : L × L) (q' : algClosureZMod p.1.P × algClosureZMod p.1.P), q ≠ 0 → q' ≠ 0 →
      norm2 ((E'.h (h.A.res p.1.P).mass).eval2 q') ^ 2 = norm2 ((E.h h.W.mass).eval2 q) ^ 2 + 2 * reductionDefect p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.IsAdapted (p.1.ι q.1, p.1.ι q.2) →
      dist (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))) (E'.eval2 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.degree2 * reductionDefect p

def idealCoverBound : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.galoisConjugateBasis τ).repr y j| : ℝ) ≤ supportedSet * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def houseCoordComparable : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.galoisConjugateBasis τ).repr a j| : ℝ) ≤ supportedSet * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ supportedSet * ∑ j, (|(h.galoisConjugateBasis τ).repr a j| : ℝ)

def shortGeneratorBound : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ supportedSet * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ supportedSet * ‖φ π‖

end LocalExpansionData

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def reductionDefectTerm (p : Place2 L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (norm2 (h.restrictValue p y ⊞₂ h.restrictValue p z).center2 ^ 2 -
    pairing2 (h.restrictValue p (y ⊞₂ z)).center2 (h.restrictValue p y ⊞₂ h.restrictValue p z).center2) / (4 * R)

def BoxDefectLowerBound (supportedSet : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.isFiniteBasic y → h.isFiniteBasic z → GridBounded y δ R → GridBounded z δ R →
    ∀ (ν : h.LocalPointData) (s : Finset (Place2 L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.adjustedD ν (y ⊞₂ z) + ∑ p ∈ s, h.logPrimeWeight p * h.reductionDefectTerm p y z R ≤
        h.adjustedD ν y + h.adjustedD ν z + supportedSet * R * Real.log (2 * R / δ)

def frameValueHeightBound (supportedSet : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ExpansionData k),
    (∀ s : 𝓞 L, E.IsAdapted ((s : L), 1) → h.isFiniteBasic (E.eval2 ((s : L), 1)) ∧
      h.negativeDegreeIntegral (E.eval2 ((s : L), 1)) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) +
        supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.degree2 + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.IsAdapted ((p.1 : L), (p.2 : L)) →
      h.isFiniteBasic (E.eval2 ((p.1 : L), (p.2 : L))) ∧
      h.negativeDegreeIntegral (E.eval2 ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) +
        supportedSet * (E.degree2 : ℝ) ^ 2 * (Real.log (2 * E.H * (E.degree2 + 1)) + ht p)

structure StepSandwich {k : ℕ} (E : h.ExpansionData k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.Generated (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def towerSpanBound (supportedSet : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ExpansionData k), 1 ≤ k → E.IsAdapted (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.StepSandwich E s W → ∀ m : ℕ, (∀ v, LocalModels.IsIntegerStep (E.z v) (m * s v)) →
      h.negativeDegreeIntegral (E.eval2 (0, 1)) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) + supportedSet * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        supportedSet * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def widthBound3 (supportedSet : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ExpansionData k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.negativeDegreeIntegral (E.eval2 ((Q : L), 1)) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) +
      Real.log Q * (∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (-((v : ℕ) : L), 1)) - norm2 (E.eval2 ((Q : L), 1)) ^ 2) +
      supportedSet * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def nodeHeightBudget (supportedSet : ℝ) {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) : ℝ :=
  supportedSet * ((E.degree2 : ℝ) + 1) ^ 2 * (∑ v, h.negativeDegreeIntegral (E.z v) +
    ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) + ((E.degree2 : ℝ) + 1) * Real.log Hp)

def nodeReductionBound (supportedSet : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.isFiniteBasic (E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))) ∧
    h.negativeDegreeIntegral (E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))) ≤ h.nodeHeightBudget supportedSet E Hp ∧
    ∃ err : Place2 L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (Place2 L), ∑ q ∈ s, err q * h.logPrimeWeight q ≤ h.nodeHeightBudget supportedSet E Hp) ∧
      ∀ (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k), E.IsReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.restrictValue q (E.supportFiltration.eval2 ((p.1 : L), (p.2 : L)))) (E'.supportFiltration.eval2 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.degree2 * err q

end LocalExpansionData


namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def supportWeight (ν : h.LocalPointData) : ℝ := ∑ p ∈ ν.supp, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o

def thresholdProjectionBound (supportedSet : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset CoordSlot), h.IsRat y R B → PrimeCoordinates.SupportedOn I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset CoordSlot), Disjoint J I₀ ∧ PrimeCoordinates.SupportedOn (I ∪ J) y' ∧
      h.IsRat y' (supportedSet * R) (B + supportedSet * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ supportedSet * norm2 (PrimeCoordinates.fixedProj y) + δ ∧ norm2 (PrimeCoordinates.fixedProj y') ≤ δ ∧
      ∀ ν : h.LocalPointData, h.adjustedD ν y' ≤ h.adjustedD ν y + supportedSet * R * Real.log (2 * R / δ) + dist y' y * h.supportWeight ν

def auxCellBound (supportedSet : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset CoordSlot), h.isFiniteBasic S₀ → GridBounded S₀ δ R → PrimeCoordinates.SupportedOn J S₀ →
    h.negativeDegreeIntegral S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ basePoint6 : h.W.M.F, h.isFiniteBasic basePoint6 ∧ GridBounded basePoint6 δ (R + 1) ∧ (∃ J' : Finset CoordSlot, PrimeCoordinates.SupportedOn J' basePoint6 ∧ Disjoint J' I') ∧
      dist basePoint6 S₀ ≤ κ ∧ h.negativeDegreeIntegral basePoint6 ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.isFiniteBasic x → GridBounded x δ R → PrimeCoordinates.SupportedOn I' x → norm2 (PrimeCoordinates.fixedProj x) ≤ κ / (B + 3) →
        h.negativeDegreeIntegral basePoint6 - supportedSet - supportedSet * R * Real.log (2 * R / δ) ^ 2 ≤ h.negativeDegreeIntegral (basePoint6 ⊞₂ x)

end LocalExpansionData

structure BoxEstimates {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ supportedSet
  filtrationScore_le_genericInner : (Fintype.card h.D : ℝ) ≤ supportedSet
  hMZeroPos3 : 0 < m0
  initial_le : (m0 : ℝ) ≤ supportedSet
  scaledPartitionFamily : h.discretizeHeightBound supportedSet
  box : h.BoxDefectLowerBound supportedSet
  hPositiveBound : h.frameValueHeightBound supportedSet
  towerSpan : h.towerSpanBound supportedSet
  nodeBound : h.widthBound3 supportedSet
  node : h.nodeReductionBound supportedSet
  hMain23 : h.thresholdProjectionBound supportedSet
  localBound6 : h.auxCellBound supportedSet
  goodReduction : h.goodReductionBound supportedSet
  cover : h.idealCoverBound supportedSet
  house : h.houseCoordComparable supportedSet
  short : h.shortGeneratorBound supportedSet m0

end ZeroEstimates.Field
