/- Reading edition
Packages the expected properties of valued models over a component skeleton, such as
skeleton combinatorics, Gauss norms, coordinate behaviour, factorisation, slope estimates,
degree sums and transport under automorphisms, into one bundled hypothesis.
-/

import P.Arithmetic.D.DegenerationBoundsForCurveFamilies

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

def holdsForAllPlaces (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    FunctionFieldBase L t → ∀ (X : Frame Ω F) (b : NormalizedPlace L t), p L Ω F X b.1

structure NodalConfiguration.ComponentEquiv {L : Type} [Field L] (S S' : NodalConfiguration L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def NodalConfiguration.ComponentEquiv.mapBranch {L : Type} [Field L] {S S' : NodalConfiguration L} (I : S.ComponentEquiv S') (β : S.ComponentPlace) : S'.ComponentPlace :=
  ⟨I.π β.1, β.2.mapPlace ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def NodalConfiguration.val {L : Type} [Field L] (S : NodalConfiguration L) (i : S.ι) : ℕ := (S.nodeSupport2.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace GaussianRayAgreement
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (b : Valuation Ω ℝ≥0)

def IsAdmissibleScale (β : S.ComponentPlace) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.nodeSupport2 → M.v (S.other4 β).1 (M.par β) < b ξ)

def One (β : S.ComponentPlace) (u : F) : Prop := (∀ x, M.Over x β → x.order3 u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.other4 β} : Set S.ComponentPlace), M.v β'.1 u = 1 ∧ β'.2.OrderAtLeast3 1 (M.red β'.1 u - 1)

def IsMidValuation (β : S.ComponentPlace) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  IsGaussValuation2 b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.CoordPolynomial β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : SemilinearFieldIso Ω F' F) : GaussianRayAgreement Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.mapPlace j)
  par β := j.σ.symm (M.par β)

end GaussianRayAgreement

structure IsPreModel (b : Valuation Ω ℝ≥0) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) : Prop extends IsReductionModel b M.toReductionData5 where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.other4 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.order3 a = β.2.order3 (M.red β.1 (c • a)) +
      if β ∈ S.nodeSupport2 then (S.other4 β).2.order3 (M.red (S.other4 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.CoordPolynomial β ∧ β.2.order3 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.nodeSupport2 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.other4 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoordPolynomial β, w a ≤ 1

theorem IsAdaptedModel.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (h : IsAdaptedModel X b M) :
    IsPreModel b M :=
  ⟨h.toIsReductionModel, h.slope, h.par, h.centre⟩

def holdsForAllPreModels (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S → Prop) : Prop :=
  holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X b => ∀ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsPreModel b M → p L Ω F X b S M

def SkeletonAxioms : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L),
  (∀ i, S.d i = 2 * genus2 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.indicatorDivisor i P = if ⟨i, P⟩ ∈ S.nodeSupport2 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.order3 (S.gen β) = (S.X β.1).K β.2 + S.indicatorDivisor β.1 β.2) ∧
  (∀ β ∈ S.nodeSupport2, S.val (S.other4 β).1 = 2 → S.proximity2 β ∈ S.nodeSupport2 ∧ S.proximity2 β ≠ β ∧ S.proximity2 (S.proximity2 β) = β ∧
    ∀ γ ∈ S.nodeSupport2, γ.1 = (S.other4 β).1 ↔ γ = S.other4 β ∨ γ = S.other4 (S.proximity2 β)) ∧
  (S.IsStableDegreeData → ∀ β ∈ S.nodeSupport2, (β ∈ S.positiveDegreeBranches ↔ S.other4 β ∉ S.positiveDegreeBranches) ∧
    (β ∈ S.positiveDegreeBranches → S.val (S.other4 β).1 = 2 ∧ S.proximity2 β ∈ S.positiveDegreeBranches)) ∧
  (∀ n E q, (∀ β ∈ S.nodeSupport2, E β.1 β.2 = 0) → (q ∈ S.gluedDifferentials n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.indicatorDivisor i + E i)) ∧ ∀ β ∈ S.nodeSupport2,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.other4 β).2.val (q (S.other4 β).1 * S.gen (S.other4 β) ^ n))) ∧
  ∀ (S' : NodalConfiguration L) (I : S.ComponentEquiv S'), Function.Bijective I.mapBranch ∧ ((∀ β, I.mapBranch (S.other4 β) = S'.other4 (I.mapBranch β)) →
    (∀ β, I.mapBranch β ∈ S'.nodeSupport2 ↔ β ∈ S.nodeSupport2) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      genus2 L (S'.K (I.π i)) = genus2 L (S.K i))

def GaussNormOfLaurentSums : Prop := holdsForAllPlaces fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def VertexGaussValuationProperties : Prop := holdsForAllPreModels fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    IsGaussValuation2 b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ IsGaussValuation2 b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def BranchCoordinateProperties : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.IsAdmissibleScale b β (x.val (M.par β)) ∧ x.order3 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.IsAdmissibleScale b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.nodeSupport2 → 0 < M.branchLength β ∧ M.branchLength (S.other4 β) = M.branchLength β)

def BranchFactorization : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.nodeSupport2 → k = 0) ∧ (∀ ξ ∈ m.support, M.IsAdmissibleScale b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.order3 a = m (x.val (M.par β))

def UniformRepresentability : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.CoordPolynomial β) ∧
  ∀ a ∈ M.CoordPolynomial β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.CoordPolynomial β, ∃ a'' ∈ M.CoordPolynomial β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.other4 β) * a''

def BranchValuationDichotomy : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.CoordPolynomial β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.other4 β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.other4 β)) < 1)

def UniformShiftedDegreeBounds : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.IsAdmissibleScale b β c →
  ∃ m, M.IsMidValuation b β c m ∧ ∀ c' m', b c' = b c → M.IsMidValuation b β c' m' → m' = m

def SlopeEstimate : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, ∀ a, (∀ x, M.Over x β → x.OrderAtLeast3 0 a) →
  M.v β.1 a = 1 → size2 (M.v (S.other4 β).1 a) ≤ β.2.order3 (M.red β.1 a) * M.branchLength β ∧
    ∀ c m, M.IsAdmissibleScale b β c → M.IsMidValuation b β c m → size2 (m a) ≤ β.2.order3 (M.red β.1 a) * size2 (b c)

def SumComponentDegrees : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * genus2 Ω F - 2

def AdaptedModelExistence : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X b _ M => IsAdaptedModel X b M

def ModelTransport : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IsCurveFunctionField Ω F']
  (j : SemilinearFieldIso Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → IsPreModel (b.comap j.τ.toRingHom) (M.move j)

def ModelTransportUnique : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' →
  ∀ (j : SemilinearFieldIso Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.ComponentEquiv S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.mapBranch (S.other4 β) = S'.other4 (I.mapBranch β)) ∧
    (∀ x β, M'.Over (x.mapPlace j) (I.mapBranch β) ↔ M.Over x β) ∧ (∀ β, M'.branchLength (I.mapBranch β) = M.branchLength β) ∧
    Function.Bijective I.mapBranch ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.mapBranch β).2.order3 (M'.red (I.mapBranch β).1 (j.σ f)) = β.2.order3 (M.red β.1 f)

def JetGeneratorAntisymmetry : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.nodeSupport2, M.gen X (S.other4 β) = -M.gen X β ∧
  β.2.OrderAtLeast3 1 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β - 1)

def IntegralPluricanonicalLifting : Prop := forAllImportedModels fun _ _ _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.gluedDifferentials n 0,
  ∃ q ∈ X.R n 0, gaussSupNorm X n b q ≤ 1 ∧ M.reduceQuotientByDerivPow X n q = y

def BranchChainOrderBounds : Prop := forAllImportedModels fun L _ _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, 0 < M.branchLengthPairSum β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.differentialNorm X n β.1 q = 1 →
    (∀ P : Place5 L (S.K β.1), ⟨β.1, P⟩ ∉ S.nodeSupport2 → P.OrderAtLeast3 (-(n * (S.X β.1).K P)) (M.reduceQuotientByDerivPow X n q β.1)) ∧
    size2 (M.differentialNorm X n (S.proximity2 β).1 q) ≤ β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) * M.branchLengthPairSum β ∧
    size2 (gaussSupNorm X n b q) ≤ β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) * M.branchLengthPairSum β

structure ModelProperties : Prop where
  skel : SkeletonAxioms
  gaussSum : GaussNormOfLaurentSums
  vertex : VertexGaussValuationProperties
  coord : BranchCoordinateProperties
  factor : BranchFactorization
  split : UniformRepresentability
  inside : BranchValuationDichotomy
  middle : UniformShiftedDegreeBounds
  stepBound8 : SlopeEstimate
  degree : SumComponentDegrees
  fill : AdaptedModelExistence
  move : ModelTransport
  action : ModelTransportUnique
  jetData : JetGeneratorAntisymmetry
  map_inl3 : IntegralPluricanonicalLifting
  chains : BranchChainOrderBounds

end ArithmeticCore.ValuedFunctionFields
