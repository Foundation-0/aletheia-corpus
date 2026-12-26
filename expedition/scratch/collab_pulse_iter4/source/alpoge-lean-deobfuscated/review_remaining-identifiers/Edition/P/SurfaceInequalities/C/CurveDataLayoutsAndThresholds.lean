/- Reading edition
Defines tangent conditions, layout parameters, Laurent coefficient data, auxiliary
determinant matrices, logarithmic volumes and threshold quantities for curve frame data,
together with an admissibility predicate for such data.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle
import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.SurfaceInequalities.E.EvaluationDeterminantsAndRelativeVolume

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def evaluationMatrix3 {r M : ℕ} (Q : Fin M → Place5 k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def IsEvaluationBound (X : Frame k K) (s w L : ℕ) : Prop := s * w * indexWeight X + s + indexWeight X ≤ L

def IsTangentCondition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem hasPointExpansion_iff_tangentCondition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → Coordinates4.Qbar)
    (u : Fin r → Fin s → Coordinates4.Qbar) : IsRegularLocalData p b u ↔ IsTangentCondition p b u := Iff.rfl

structure AuxiliaryParameters2 where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : AuxiliaryParameters2)

variable (k) in
structure LaurentFiltrations where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev GeneratorData : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev DiagramColumnIndex : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → GeneratorData S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure AuxiliaryCoordinates2 where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  xiPrime3 : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → LaurentFiltrations k S

variable (k K) in
structure AuxiliaryFrameData where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → Place5 k K
  Q' : Fin S.M' → Place5 k K
  Q₁ : Fin S.M₁ → Place5 k K

variable {S}

namespace LaurentFiltrations

variable (z : LaurentFiltrations k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : LaurentFiltrations k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def HasEntriesIn (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def coneGenerators : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (GeneratorData S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def augmentedMinorMatrix2 : Matrix (Fin (dim S.g 2)) (DiagramColumnIndex S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.coneGenerators ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def diagramColumnWeight : DiagramColumnIndex S → ℝ := Sum.elim (fun _ => 1) fun _ => (weightedMaxMinor v (z.coneGenerators ν) 1)⁻¹

def logMaxPairingNorm : ℝ := Real.log (max 1 (⨆ a, weightedCramerRatio v (z.augmentedMinorMatrix2 ν) (z.diagramColumnWeight v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (distortionFactor v z.A (ω 2) * distortionFactor v z.B (ω S.n₀) * distortionFactor v z.C (ω S.n₁) *
  distortionFactor v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * distortionFactor v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end LaurentFiltrations

namespace AuxiliaryCoordinates2

variable (z : AuxiliaryCoordinates2 k S) (v : k → ℝ)

def map (φ : k → k') : AuxiliaryCoordinates2 k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.xiPrime3 j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def HasEntriesIn (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.xiPrime3 j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).HasEntriesIn T

def localBranchBound (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).logMaxPairingNorm v ν + logSupDividedDifferenceDet v z.b z.u S.r - logSupDividedDifferenceDet v z.b z.u 1) +
  3 * ν * localContribution2 v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def cappedLocalBound : ℝ := min ((2 * S.g - 2) * logSupDividedDifferenceDet v z.b z.u S.r) (⨅ ν, z.localBranchBound v ν)

def determinantNorm : ℝ := Real.log (weightedMaxMinor v z.V (wt v z.b z.xiPrime3 S.m))

def baseVolume : ℝ := Real.log (weightedMaxMinor v z.V₁ (wt v z.b z.ξ₁ 1))

def localDetVolumeTerm : ℝ := S.m * (S.m - 1) / 2 * z.cappedLocalBound v + z.determinantNorm v - z.baseVolume v

end AuxiliaryCoordinates2

namespace AuxiliaryFrameData

variable (D : AuxiliaryFrameData k K S)

def branchCoordinates (ν : Fin S.g) : LaurentFiltrations k S := ⟨D.q ν, evaluationMatrix3 D.Q (D.G ν _), evaluationMatrix3 D.Q (D.G ν _),
  evaluationMatrix3 D.Q fun i => D.X.D (D.G ν _ i), evaluationMatrix3 D.Q (D.G ν _), evaluationMatrix3 D.Q (D.G ν _), evaluationMatrix3 D.Q (D.G ν _),
  .of fun a i => pair2 D.X D.b (D.u a) (D.G ν 2 i)⟩

def toAuxiliaryCoordinates : AuxiliaryCoordinates2 k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, evaluationMatrix3 D.Q' D.f, evaluationMatrix3 D.Q₁ D.f₁, D.branchCoordinates⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place5 k K → Place5 k' K') : AuxiliaryFrameData k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure IsWellFormed : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  genus2 : genus2 k K = S.g
  branch : GoodReductionData D.X D.b
  progressionPlaces : Set.range D.Q = progressionPlaces D.X D.b S.L ∧ Set.range D.Q' = progressionPlaces D.X D.b S.L' ∧
    Set.range D.Q₁ = progressionPlaces D.X D.b S.L₁
  vanishing_weights : IsEvaluationBound D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ IsEvaluationBound D.X S.s S.m S.L' ∧ IsEvaluationBound D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.branchCoordinates ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ auxiliaryWeights S.n₀ S.n₁, IsSectionBasis D.X w (D.G ν w)
  basis : IsSectionBasis D.X S.m D.f ∧ IsSectionBasis D.X 1 D.f₁
  unit : D.toAuxiliaryCoordinates.V.submatrix id S.σ' = 1 ∧ D.toAuxiliaryCoordinates.V₁.submatrix id S.σ₁ = 1

end AuxiliaryFrameData

structure IsNormalizedFrameData (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  genus2 : genus2 k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : GoodReductionData X b
  ne : ∀ i, b i ≠ 0
  vanishing_weights : IsEvaluationBound X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ auxiliaryWeights n₀ n₁, IsSectionBasis X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, weightedFiberMoment X z (J j) (e w i) = if i = j then 1 else 0

def LocalSpreadGain (g n₀ n₁ A : ℕ) : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => genus2 Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) → ApproximationCondition (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      PolynomialEstimates L X β ξ ((2 * g - 2) * (θ + logSupDividedDifferenceDet (fun a => β a) b u r - logSupDividedDifferenceDet (fun a => β a) b u 1) +
        3 * ν * localContribution2 (fun a => β a) q + A * δ)

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
