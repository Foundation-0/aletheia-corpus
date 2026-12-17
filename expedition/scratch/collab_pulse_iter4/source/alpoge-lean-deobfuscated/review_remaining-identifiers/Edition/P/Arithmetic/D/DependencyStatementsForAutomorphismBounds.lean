/- Reading edition
States the intermediate propositions of the proof, covering eigenvalue ages, quotient
genus formulas, order bounds, gap sequences, reduction compatibility and valuation
estimates, together with the implications linking them.
-/

import P.Arithmetic.A.AutomorphismEigenAgesAndReductionData

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def EigenspaceStatement : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), IsCyclicOperator e ζ T W → ∑ j ∈ range e, eigenspaceDim ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ eigenAge e ζ T W ∧
      (Submodule.span L (Set.range v) = W → eigenAge e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        nontrivialEigenDim e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def EigenAgeKernelImageSplit : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), IsCyclicOperator e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → IsCyclicOperator e ζ T (W ⊓ LinearMap.ker f) ∧ IsCyclicOperator e ζ T' (W.map f) ∧
    ∀ j, eigenspaceDim ζ T W j = eigenspaceDim ζ T (W ⊓ LinearMap.ker f) j + eigenspaceDim ζ T' (W.map f) j

def EigenDimDirectSum : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, eigenspaceDim ζ T (⨆ i, W i) j = ∑ i, eigenspaceDim ζ T (W i) j

def CyclicGradedAgeBound : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), IsCyclicOperator e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * eigenAge e ζ T (⨆ i, W i)

def PermutationEigenspaceBound : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), IsCyclicOperator e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, eigenAge e ζ T (⨆ i, W i) = ∑ i with σ i = i, eigenAge e ζ T (W i) + B ∧
    nontrivialEigenDim e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, nontrivialEigenDim e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def PermutationEigenBound : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (proximity2 : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ proximity2 β ∈ E ∧ proximity2 β ≠ β ∧ proximity2 (proximity2 β) = β ∧ proximity2 (π β) = π (proximity2 β)) →
    nontrivialEigenDim e ζ (LinearMap.funLeft L L π.symm) (edgeSpan L E proximity2) ≤
      4 * eigenAge e ζ (LinearMap.funLeft L L π.symm) (edgeSpan L E proximity2) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ proximity2 β).card : ℝ) ≤ 8 * eigenAge e ζ (LinearMap.funLeft L L π.symm) (edgeSpan L E proximity2)

def HasBoundedFibers : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def GapSequenceResidueBound : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def DifferentialTransportCompat : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [IsCurveFunctionField L K]
  [IsCurveFunctionField L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : Place5 L K) (P' : Place5 L K'), P' = P.mapPlace ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.order3 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.order3 q + 2 * X.K P) ∧
    ∀ q, P.OrderAtLeast3 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.uniformizer5 / X'.D P'.uniformizer5) ^ 2) = P.val (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2)

def PullbackActionLaws : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K),
  (∀ P : Place5 L K, act2 1 P = P ∧ localMultiplier 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, act2 (φ * ψ) P = act2 φ (act2 ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, act2 (φ ^ n) = (act2 φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (act2 φ) ∧
    (∀ P f, (act2 φ P).order3 (φ f) = P.order3 f ∧ (act2 φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < orbitLength φ P ∧ orbitLength φ P ∣ orderOf φ) ∧
    ∀ P, act2 φ P = P → (∀ f, f ≠ 0 → P.order3 (φ f / f) = 0 ∧ P.val (φ f / f) = localMultiplier φ P ^ P.order3 f) ∧
      (∀ q, q ≠ 0 → P.order3 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = localMultiplier φ P ^ (P.order3 q + 2 * X.K P + 2)) ∧
      (act2 ψ P = P → localMultiplier (φ * ψ) P = localMultiplier φ P * localMultiplier ψ P)

def FixedPointRotationPrimitive : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K)
  (P : Place5 L K), IsOfFinOrder φ → act2 φ P = P → IsPrimitiveRoot (localMultiplier φ P) (orderOf φ)

def QuotientGenusFormula : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (Place5 L K)), (∀ P, P ∈ Z ↔ orbitLength φ P ≠ orderOf φ) ∧
    2 * (genus2 L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / orbitLength φ P : ℕ) : ℤ) - 1)

def OrbitRigidityStatement : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, orbitLength φ Q < orderOf φ → orbitLength φ Q ≤ 2 * genus2 L K + 2 ∧
    ∀ P, act2 φ P = P → P ≠ Q → orbitLength φ Q ≤ 2 * genus2 L K + 1

def RiemannHurwitzFormula : Prop := forAllMainAssembly fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (Place5 L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * orbitLength φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * orbitLength φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ orbitLength φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → act2 φ P = P → P ∈ R

def OrderLeSixteenDegree : Prop := forAllMainAssembly fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def FixedPointOrderBound : Prop := forAllMainAssembly fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → act2 φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = orbitLength φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def ValuationGapSet : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (P : Place5 L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.order3 (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.order3 q = j

def QuadraticDifferentialEigenSetup : Prop := forAllMainAssembly fun L K _ _ _ X E φ e ζ d s => IsCyclicOperator e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + genus2 L K ∧ ((2 : ℤ) • X.K + E).indexWeight + s = 2 * d ∧
  ∀ j, eigenspaceDim ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def EigenMultiplicityBound : Prop := forAllMainAssembly fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * eigenspaceDim ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def EigenvalueAgeBound : Prop := forAllMainAssembly fun _ _ _ _ _ X E φ e ζ d _ =>
  nontrivialEigenDim e ζ (pull X φ) (X.R 2 E) ≤ 2000 * eigenAge e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ eigenAge e ζ (pull X φ) (X.R 2 E))

def GapSequenceExists : Prop := forAllMainAssembly fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + genus2 L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (genus2 L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.order3 q + 2 * X.K P + 2 = j

def InterpolationWeightBound : Prop := forAllMainAssembly fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), act2 φ P = P → localMultiplier φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.order3 q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ eigenAge e ζ (pull X φ) (X.R 2 E)

def FixedPointWeightBound : Prop := forAllMainAssembly fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → act2 φ P = P →
  localMultiplier φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + eigenAge e ζ (pull X φ) (X.R 2 E) ∨
    (genus2 L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + eigenAge e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ orbitLength φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ orbitLength φ Q = 2)

def SchemeSetting2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K)
  (P Q : Place5 L K), genus2 L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (act2 φ P = P → act2 φ Q = Q → localMultiplier φ P * localMultiplier φ Q = 1) ∧ (act2 φ P = Q → act2 φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) = 1 ∧
    Q.val (y * (Q.uniformizer5 / X.D Q.uniformizer5) ^ 2) = 1

def ResidueNormalizedSectionExists : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K) (E : Divisor2 L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).indexWeight → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) = 1

def GroupActionBasicProps : Prop := ForallCyclicGraphData fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.other4 β) = S.other4 ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2) ∧ (G.π β ∈ S.positiveDegreeBranches ↔ β ∈ S.positiveDegreeBranches)) ∧
  (∀ β ∈ S.positiveDegreeBranches, S.proximity2 (G.π β) = G.π (S.proximity2 β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.ActsLocallyBy k i φ) ∧
  (∀ k i φ, G.ActsLocallyBy k i φ → (∀ ψ, G.ActsLocallyBy k i ψ → ψ = φ) ∧ (∀ m, G.ActsLocallyBy (k * m) i (φ ^ m)) ∧
    (0 < S.d i → CyclicCoverData (S.X i) (S.indicatorDivisor i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.Invariant2 i) → G.Φ = 1)

def GlobalOperatorProps : Prop := ForallCyclicGraphData fun L _ S G e ζ _ => IsCyclicOperator e ζ G.T (S.gluedDifferentials 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ componentSubmodule S i, G.T q ∈ componentSubmodule S (G.σ i)) ∧
  (∀ i φ, G.ActsLocallyBy 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.gluedDifferentials 2 0, ∀ β ∈ S.nodeSupport2,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def Reduction2 : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L), S.IsStableDegreeData → ∃ f : (∀ i, S.K i) →ₗ[L] (S.ComponentPlace → L),
  (∀ q ∈ S.gluedDifferentials 2 0, ∀ β, f q β = if β ∈ S.positiveDegreeBranches then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.gluedDifferentials 2 0 ⊓ LinearMap.ker f = ⨆ i, componentSubmodule S i ∧ (S.gluedDifferentials 2 0).map f = edgeSpan L S.positiveDegreeBranches S.proximity2 ∧
  ∀ i, S.d i = 0 → componentSubmodule S i = ⊥

def GlobalEigenvalueBound : Prop := ForallCyclicGraphData fun L _ S G e ζ _ => nontrivialEigenDim e ζ G.T (S.gluedDifferentials 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.ActsLocallyBy 1 i φ → 0 < S.d i → eigenAge e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicatorDivisor i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.Invariant2 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.movedEdges.card : ℝ) ≤ 8 * G.A e ζ

def EdgeRotationProducts : Prop := ForallCyclicGraphData fun _ _ S G _ ζ lam => ∀ β ∈ S.positiveDegreeBranches,
  (∀ k φ φ', (G.π ^ k) β = β → G.ActsLocallyBy k β.1 φ → G.ActsLocallyBy k (S.proximity2 β).1 φ' →
    localMultiplier φ β.2 * localMultiplier φ' (S.proximity2 β).2 = ζ ^ (k * (lam β + lam (S.proximity2 β)))) ∧
  ∀ φ, G.π β = S.proximity2 β → G.ActsLocallyBy 2 β.1 φ → localMultiplier φ β.2 = ζ ^ (lam β + lam (S.proximity2 β))

def IsShortOffDiagonal : Prop := ForallCyclicGraphData fun _ _ S G e _ lam => ∀ β ∈ S.positiveDegreeBranches,
  (G.Invariant2 β.1 → G.Invariant2 (S.proximity2 β).1 → 1 ≤ edgeWeight2 S e lam β) ∧ (G.Invariant2 (S.proximity2 β).1 → G.π β = β) ∧
  (β ∉ G.movedEdges → (G.Invariant2 β.1 ∨ S.d β.1 < 5000) → (G.Invariant2 (S.proximity2 β).1 ∨ S.d (S.proximity2 β).1 < 5000) →
    1 / 10 ^ 11 ≤ edgeWeight2 S e lam β)

def MixedEdgeLowerBound : Prop := ForallCyclicGraphData fun L _ S G e ζ lam => ∀ β ∈ S.positiveDegreeBranches, ¬G.Invariant2 β.1 → G.Invariant2 (S.proximity2 β).1 →
  1 ≤ edgeWeight2 S e lam β + G.A e ζ ∨ (genus2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * edgeWeight2 S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ edgeWeight2 S e lam β ∧ ∃ β' ∈ S.positiveDegreeBranches, β'.1 = β.1 ∧ (S.proximity2 β').1 = β.1 ∧ 1 ≤ edgeWeight2 S e lam β')

def ConnectedDegreeBalance : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L), S.IsStableDegreeData → S.IsConnected2 →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.positiveDegreeBranches, β.1 ∉ s ∧ (S.proximity2 β).1 ∈ s) ∧
  (S.nodeSupport2 = ∅ → ∀ i, 0 < S.d i) ∧ (S.nodeSupport2 ≠ ∅ → ∃ β ∈ S.positiveDegreeBranches, (S.proximity2 β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.positiveDegreeBranches.card

def FreeSplitCriterion : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (l : S.ComponentPlace → ℝ) (p : ℝ), S.IsStableDegreeData →
  (∀ β ∈ S.positiveDegreeBranches, 0 ≤ l β ∧ l (S.proximity2 β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.positiveDegreeBranches, l β) / 4 ∨
    (∃ β ∈ S.positiveDegreeBranches, ((S.proximity2 β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.positiveDegreeBranches, ∃ β' ∈ S.positiveDegreeBranches, (S.proximity2 β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.proximity2 β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      FractionalMatchingBound S l p

def LargeDegreeFractionalMatching : Prop := ForallCyclicGraphData fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.nodeSupport2 ≠ ∅ ∨ G.Φ ≠ 1) →
  FractionalMatchingBound S (edgeWeight2 S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.positiveDegreeBranches, 1 / 10 ^ 11 ≤ edgeWeight2 S e lam β)

def FixingLevelExists : Prop := forAllReductionModels fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', IsReductionInvariant C b M N'

def ShiftChainExistsAndApprox : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N N' : FiniteIntermediateField L t) (b : NormalizedPlace L t), (∃ e u ζ γ, CyclicInertiaData N N' b e u ζ γ) ∧ ∀ e u ζ γ, CyclicInertiaData N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → size2 (b.1 c) = n * size2 (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def EquivariantReduction : Prop := forAllReductionModels fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b →
  ∃ G : GraphAutomorphism S, (∀ k, IterateCompatible M (galoisTransport C (γ ^ k)) G k) ∧ ∀ β, M.branchLength (G.π β) = M.branchLength β

def ReductionRotationMatch : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : SemilinearFieldIso Ω F F) (G : GraphAutomorphism S) (k : ℕ),
  IterateCompatible M j G k → ∀ β ∈ S.nodeSupport2, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.other4 β) = S.other4 β →
  G.ActsLocallyBy k β.1 φ → G.ActsLocallyBy k (S.other4 β).1 φ' → M.par β * M.par (S.other4 β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → localMultiplier φ β.2 * localMultiplier φ' (S.other4 β).2 = η

def ReductionEquivariantLinear : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : SemilinearFieldIso Ω F F) (G : GraphAutomorphism S), IterateCompatible M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.differentialNorm X 2 i q ≤ 1) →
    M.reduceQuotientByDerivPow X 2 (j.σ q) = G.T (M.reduceQuotientByDerivPow X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.differentialNorm X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.reduceQuotientByDerivPow X 2 (a • q) = η • M.reduceQuotientByDerivPow X 2 q

def OrthonormalBasisReduces : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → IsOrthonormal2 b (gaussSupNorm X 2 b) q → (∀ j i, M.differentialNorm X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.reduceQuotientByDerivPow X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.reduceQuotientByDerivPow X 2 (q j)) = S.gluedDifferentials 2 0

def LengthDataFromReduction : Prop := forAllReductionModels fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : GraphAutomorphism S), IsReductionInvariant C b M N' →
  CyclicInertiaData C.N N' b e u ζ γ → (∀ k, IterateCompatible M (galoisTransport C (γ ^ k)) G k) → (∀ β, M.branchLength (G.π β) = M.branchLength β) →
  (∀ β ∈ S.nodeSupport2, ∃ c ∈ N'.1, M.par β * M.par (S.other4 β) = algebraMap Ω F c) →
    (∃ lam, CyclicGraphData S G e ζ lam ∧ ∀ β ∈ S.positiveDegreeBranches, M.branchLengthPairSum β = edgeWeight2 S e lam β * b.positiveOrderInf C.N) ∧
      (S.nodeSupport2 = ∅ → G.Φ = 1 → C.Good b)

def AgeEqualsValuationSum : Prop := forAllReductionModels fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : GraphAutomorphism S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), CyclicInertiaData C.N N' b e u ζ γ → IterateCompatible M (galoisTransport C γ) G 1 → IsCyclicOperator e ζ G.T (S.gluedDifferentials 2 0) → IsAdaptedBasis C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.positiveOrderInf C.N = ∑ j, size2 (b.1 (c j)) ∧
    nontrivialEigenDim e ζ G.T (S.gluedDifferentials 2 0) = (univ.filter fun j => size2 (b.1 (c j)) ≠ 0).card

def ValuationSumBounds : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus2 Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), IsAdaptedBasis C b q c → (∀ p ≤ 0, admitsChainWeightBound L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => size2 (b.1 (c j)) ≠ 0).card * b.positiveOrderInf C.N ≤ 2000 * ∑ j, size2 (b.1 (c j)) ∧
    (¬C.Good b → (∀ p ≤ b.positiveOrderInf C.N - ∑ j, size2 (b.1 (c j)), admitsChainWeightBound L C.X b.1 p) ∧
      2 * b.positiveOrderInf C.N ≤ ∑ j, size2 (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def AdaptedBasisExists2 : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * genus2 Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), IsAdaptedBasis C b q c

def SuccessiveMinimaDropBound : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  IsAdaptedBasis C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => size2 (b.1 (c j)) ≠ 0).card * b.positiveOrderInf C.N

def CanonMeanValue : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ N : FiniteIntermediateField L t,
  IsAdmissiblePlaceFunction (heightCorrection N) ∧ mean2 (heightCorrection N) = N.degreeDefect

def DerivationCompatibility : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ N : FiniteIntermediateField L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def UniformizerDerivativeProps : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, size2 (b.1 w) = b.positiveOrderInf N → d w ≠ 0 ∧ size2 (b.1 (d w)) = -heightCorrection N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def DerivationLocalBound : Prop := forAllDerivationFamilies fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : NormalizedPlace L t, ∀ w ∈ C.N.1,
  size2 (b.1 w) = b.positiveOrderInf C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.Good b then 1 else w) / d₀ w * derivationResidueSum C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (derivationResidueSum C.X (a i) q - d i w / d₀ w * derivationResidueSum C.X a₀ q) ≤ C.ν 2 b q

def DerivationWronskianSetup : Prop := forAllDerivationFamilies fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => IsPairingNondegenerate C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → derivationResidueSum C.X a₀ q ∈ C.N.1 ∧ ∀ i, derivationResidueSum C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = derivationResidueSum C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ wronskianDet C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, wronskianDet C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * wronskianDet C.X a₀ a e

def WronskianHeightBound : Prop := forAllDerivationFamilies fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  IsAdaptedBasis C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    wronskianDefect C a₀ a e b ≤ (if C.Good b then 0 else b.positiveOrderInf C.N) - ∑ j, size2 (b.1 (c j))

def LargeGenusHeightBound : Prop := forAllDerivationFamilies fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ genus2 Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, admitsChainWeightBound L C.X b.1 (wronskianDefect C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * wronskianDefect C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (derivationResidueSum C.X a₀ q) : ℝ) ≤
      Real.exp (heightCorrection C.N b + 10 ^ 12 * delta L C.X b.1 - wronskianDefect C a₀ a e b) * C.ν 2 b q

def KernelHeightBound : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  FunctionFieldBase L t → ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : NormalizedPlace L t → ℝ), HasGaloisOrthonormalBasis ν W →
  W.map f = ⊤ → IsAdmissiblePlaceFunction ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    avgLogCovolume ν W - mean2 ψ ≤ avgLogCovolume ν (W ⊓ LinearMap.ker f)

def EigenAgeBasicsGoal : Prop := EigenspaceStatement
def KernelImageSplitGoal : Prop := EigenspaceStatement → EigenAgeKernelImageSplit
def DirectSumGoal : Prop := EigenDimDirectSum
def CyclicGradedGoal : Prop := EigenspaceStatement → CyclicGradedAgeBound
def BlockDataGoal : Prop := EigenspaceStatement → EigenDimDirectSum → CyclicGradedAgeBound → PermutationEigenspaceBound
def PermutationEigenImplication : Prop := EigenspaceStatement → PermutationEigenspaceBound → PermutationEigenBound
def BoundedFibersAlias : Prop := HasBoundedFibers
def GapResidueGoal : Prop := GapSequenceResidueBound
def FrameTransportImplication : Prop := FunctionFieldInputs → DifferentialTransportCompat
def GroupActionGoal : Prop := FunctionFieldInputs → DifferentialTransportCompat → PullbackActionLaws
def MonodromyGoal : Prop := FunctionFieldInputs → PullbackActionLaws → FixedPointRotationPrimitive
def QuotientGenusGoal : Prop := FunctionFieldInputs → PullbackActionLaws → QuotientGenusFormula
def InvariantSetAlgebraicityGoal : Prop := PullbackActionLaws → QuotientGenusFormula → OrbitRigidityStatement
def OrbitCountGoal : Prop := PullbackActionLaws → QuotientGenusFormula → RiemannHurwitzFormula
def OrderBoundGoal : Prop := PullbackActionLaws → OrbitRigidityStatement → RiemannHurwitzFormula → OrderLeSixteenDegree
def SignatureTwoGoal : Prop := PullbackActionLaws → OrbitRigidityStatement → RiemannHurwitzFormula → FixedPointOrderBound
def ValuationGapGoal : Prop := FunctionFieldInputs → ValuationGapSet
def EigenSetupGoal : Prop := FunctionFieldInputs → DifferentialTransportCompat → PullbackActionLaws → QuadraticDifferentialEigenSetup
def MultiplicityImplication : Prop := FunctionFieldInputs → DifferentialTransportCompat → PullbackActionLaws → QuotientGenusFormula → ValuationGapSet → QuadraticDifferentialEigenSetup → EigenMultiplicityBound
def EigenBoundReduction : Prop := EigenspaceStatement → HasBoundedFibers → OrderLeSixteenDegree → QuadraticDifferentialEigenSetup → EigenMultiplicityBound → EigenvalueAgeBound
def GapSequenceImplication : Prop := FunctionFieldInputs → ValuationGapSet → QuadraticDifferentialEigenSetup → GapSequenceExists
def InterpolationImplication : Prop := FunctionFieldInputs → EigenspaceStatement → PullbackActionLaws → ValuationGapSet → QuadraticDifferentialEigenSetup → InterpolationWeightBound
def FixedPointWeightImplication : Prop := GapSequenceResidueBound → PullbackActionLaws → FixedPointRotationPrimitive → FixedPointOrderBound → GapSequenceExists → InterpolationWeightBound → FixedPointWeightBound
def SchemeSettingImplication : Prop := FunctionFieldInputs → PullbackActionLaws → SchemeSetting2
def NormalizedSectionGoal : Prop := FunctionFieldInputs → ResidueNormalizedSectionExists
def ActionPropsGoal : Prop := FunctionFieldInputs → SkeletonAxioms → PullbackActionLaws → GroupActionBasicProps
def OperatorPropsGoal : Prop := FunctionFieldInputs → SkeletonAxioms → DifferentialTransportCompat → GroupActionBasicProps → GlobalOperatorProps
def ReductionImplication2 : Prop := FunctionFieldInputs → SkeletonAxioms → SchemeSetting2 → ResidueNormalizedSectionExists → Reduction2
def GlobalEigenImplication : Prop := SkeletonAxioms → EigenspaceStatement → EigenAgeKernelImageSplit → PermutationEigenspaceBound → PermutationEigenBound → QuadraticDifferentialEigenSetup → EigenvalueAgeBound → GroupActionBasicProps → GlobalOperatorProps →
  Reduction2 → GlobalEigenvalueBound
def EdgeRotationGoal : Prop := SkeletonAxioms → PullbackActionLaws → SchemeSetting2 → GroupActionBasicProps → EdgeRotationProducts
def ShortOffDiagonalImplication : Prop := SkeletonAxioms → PullbackActionLaws → FixedPointRotationPrimitive → OrderLeSixteenDegree → GroupActionBasicProps → EdgeRotationProducts → IsShortOffDiagonal
def MixedEdgeGoal : Prop := SkeletonAxioms → PullbackActionLaws → FixedPointWeightBound → GroupActionBasicProps → GlobalEigenvalueBound → EdgeRotationProducts → IsShortOffDiagonal → MixedEdgeLowerBound
def BlockReductionGoal : Prop := SkeletonAxioms → ConnectedDegreeBalance
def FreeSplitGoal : Prop := SkeletonAxioms → FreeSplitCriterion
def IntegralSaturationGoal : Prop := SkeletonAxioms → GroupActionBasicProps → GlobalEigenvalueBound → IsShortOffDiagonal → MixedEdgeLowerBound → ConnectedDegreeBalance → FreeSplitCriterion → LargeDegreeFractionalMatching
def FixingLevelGoal : Prop := FunctionFieldInputs → ModelProperties → FixingLevelExists
def ShiftChainGoal : Prop := NormMeanDegreeAxioms → ShiftChainExistsAndApprox
def EquivariantReductionImplication : Prop := FunctionFieldInputs → ModelProperties → EquivariantReduction
def RotationMatchGoal : Prop := FunctionFieldInputs → ModelProperties → PullbackActionLaws → ReductionRotationMatch
def EquivariantLinearGoal : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → ReductionEquivariantLinear
def HypersurfaceImplication : Prop := NormMeanDegreeAxioms → ModelProperties → Approximation3 → ReductionEquivariantLinear → OrthonormalBasisReduces
def LengthDataGoal : Prop := ModelProperties → TransitivityStatement → ShiftChainExistsAndApprox → ReductionRotationMatch → LengthDataFromReduction
def AgeValuationGoal : Prop := EigenspaceStatement → ShiftChainExistsAndApprox → ReductionEquivariantLinear → OrthonormalBasisReduces → AgeEqualsValuationSum
def ValuationSumGoal : Prop := NormMeanDegreeAxioms → ModelProperties → SplitModelsExist → DeltaQuadraticGrowth → GlobalOperatorProps → GlobalEigenvalueBound → LargeDegreeFractionalMatching → FixingLevelExists →
  ShiftChainExistsAndApprox → EquivariantReduction → LengthDataFromReduction → AgeEqualsValuationSum → ValuationSumBounds
def AdaptedBasisGoal : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → AdaptedBasisExists2
def DropBoundImplication : Prop := NormMeanDegreeAxioms → MainResults → SuccessiveMinimaDropBound
def CanonMeanGoal : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → CanonMeanValue
def SetupImplication : Prop := FunctionFieldInputs → DerivationCompatibility
def UniformizerDerivativeGoal : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → DerivationCompatibility → UniformizerDerivativeProps
def PolesGoal : Prop := NormMeanDegreeAxioms → DerivationLiftProperty → DerivationNormBound → DerivationValuationProperty → UniformizerDerivativeProps → DerivationLocalBound
def WronskianSetupImplication : Prop := FunctionFieldInputs → DerivationLiftProperty → DerivationCompatibility → DerivationWronskianSetup
def WronskianImplication : Prop := NormMeanDegreeAxioms → DerivationCompatibility → UniformizerDerivativeProps → DerivationLocalBound → DerivationWronskianSetup → WronskianHeightBound
def SectionDropGoal : Prop := NormMeanDegreeAxioms → ValuationSumBounds → AdaptedBasisExists2 → SuccessiveMinimaDropBound → UniformizerDerivativeProps → DerivationLocalBound → WronskianHeightBound → LargeGenusHeightBound
def FlatnessByDescentOfInputs : Prop := NormMeanDegreeAxioms → KernelHeightBound
def CountImplication : Prop := NormMeanDegreeAxioms → MainResults → DeltaQuadraticGrowth → HeightGrowthBounds → WittWeightAtLeast → CanonMeanValue → DerivationLocalBound → DerivationWronskianSetup → LargeGenusHeightBound →
  KernelHeightBound → Count2

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
