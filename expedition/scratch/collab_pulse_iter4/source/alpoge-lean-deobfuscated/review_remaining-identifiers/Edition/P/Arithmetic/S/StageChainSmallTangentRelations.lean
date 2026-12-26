/- Reading edition
Defines stage wiring data, admissible rescaling shapes and cut parameters, and states the
filtration, parametrization, local shape selection, basis reduction and stage chain
results that combine to produce small p-adic log-tangent relations in number fields.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements
import P.Arithmetic.E.ExplicitFactorialHeightBound
import P.Arithmetic.T.TangentSystemHeightIteration

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds BorderedMinorLinearCombination factorialBound)
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

structure RectangleRepresentation (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def RectangleRepresentation.IsAdmissible12 {ι : Type} (κ : RectangleRepresentation ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def RectangleRepresentation.kindExponent {ι : Type} [Fintype ι] (κ : RectangleRepresentation ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure Wiring (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → RectangleRepresentation (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure SystemData2 (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev SystemVarIndex (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace Wiring
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : Wiring s r φ) (z : SystemData2 s r φ R)
def eventual_base_mem (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def variableAssignment (j : Option (Fin (s + 1))) (f : φ) : SystemVarIndex s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f)) (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def AdmissibleScale (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.eventual_base_mem z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.kindExponent D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def HoldsOnWiringData (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j : Fin (s + 1),
  q ((P.eventual_base_mem z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def allEntriesSatisfy (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.variableAssignment z j f i)
def CutParameters (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧ (∀ f, (P.shape f).IsAdmissible12 W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i, P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end Wiring

def differenceChartEquations {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R) (z : SystemData2 s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def StageChainWittFiltration (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : Wiring s r φ),
  P.CutParameters W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B → m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ weightedColumnBlocks : ℕ → Option (Fin (s + 1)),
    (∀ a j, weightedColumnBlocks a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
      (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      IsWeightedWittAuxiliary p m K ρ D W θ Q → JacobianMultipleInThickening p m ρ θ g Q → Preliminaries6 p m B (T - 1) Q → P.AdmissibleScale z D W T e t →
      P.HoldsOnWiringData z (isBoundedUnit p m K w g) → isBoundedUnit p m K w g (evalWittPolynomial p K z.x (jacobian5 ρ)) →
      P.allEntriesSatisfy z (WittWeightBound p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, HasStageChain (evalSpace p K (m + 1) w k)
        (positiveFilteredSpan p K (m + 1) k (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (weightedColumnBlocks a) f).coeff 0 ^ p ^ m} * evalSpace p K (m + 1) (P.variableAssignment z (weightedColumnBlocks a) f) k) len

def StageRepresentativeParametrization : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  P.CutParameters W T θ g → 𝓛.Size2 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : IsBasis2 𝓛.γ ι (SystemVarIndex s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.Size2 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), evaluationHom2 c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * evaluationHom2 c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : SystemData2 s r φ R, P.AdmissibleScale z D W T e t ∧ P.HoldsOnWiringData z q' ∧ q' (eval z.x (jacobian5 fun i => subst c (𝓛.ρ i))) ∧
        P.allEntriesSatisfy z q ∧ (∀ j f, z.β j f = E * evaluationHom2 c x (𝒜.β j f) ∧ ∀ i, P.variableAssignment z j f i = E * evaluationHom2 c x (𝒜.z j f i)) ∧
        ∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = evaluationHom2 c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F) (q : F → Prop), P.AdmissibleScale z D W T e t → P.HoldsOnWiringData z (· ≠ 0) →
      eval z.x (jacobian5 fun i => subst c (𝓛.ρ i)) ≠ 0 → P.allEntriesSatisfy z q → ∃ x : ι → F, (∀ l, q (x l)) ∧
        evaluationHom2 c x 𝒜.D ≠ 0 ∧ (∀ j f, evaluationHom2 c x (𝒜.β j f) / evaluationHom2 c x 𝒜.D = z.β j f ∧
          ∀ i, evaluationHom2 c x (𝒜.z j f i) / evaluationHom2 c x 𝒜.D = P.variableAssignment z j f i) ∧
        ∀ i, evaluationHom2 c x (𝒜.ρ i) = differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i

def LocalRescalingShapeSelection : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι] (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) → (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * fieldConstant2 F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι) (κ₁ : FinitePlace F → RectangleRepresentation ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (integerShift w).IsAdmissible12 W ∧ (integerShift w).real = true ∧ (integerShift w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(integerShift w).e l)) ≤ 1 ∧ w (u true ^ ((integerShift w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).IsAdmissible12 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (integerShift w).kindExponent D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).kindExponent D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F * (10 * (K + 1) ^ 2 * J)

def AdelicBasisReduction : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F, w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * fieldConstant2 F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def TriangularFactorization : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

def hasSmallTangentRelation {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F) (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, HasPadicCorrection w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def StageChainFromNoRelation (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r D W T θ y g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g → 𝓛.Size2 g →
  IsTangentFrameAt 𝓛 c x V A → G g * (height2 c + fieldConstant2 F) ≤ J → ∑ l, ht (x l) ≤ K * J → ¬ hasSmallTangentRelation x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : Wiring s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧ P.CutParameters W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : SystemData2 s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧ P.AdmissibleScale z D W T e (G g) ∧
      P.HoldsOnWiringData z (· ≠ 0) ∧ P.allEntriesSatisfy z (ht · ≤ G g * J) ∧ (∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.variableAssignment z j (a w) i) ≤ 1) ∧ (∀ j (w : FinitePlace F) i, w (P.variableAssignment z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤ negativeLocalLogSum (z.β j) a b

def mainScaleExponent (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def SmallTangentRelationExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.Size2 (2 ^ 2 ^ L) → IsTangentFrameAt 𝓛 c x V A →
  (2 ^ 2 ^ mainScaleExponent K k L s : ℕ) * (height2 c + logDegreeDiscScale (2 ^ mainScaleExponent K k L s) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  hasSmallTangentRelation x V (J / k)

def HeightComparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Size2 (2 ^ 2 ^ L) →
  isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  let M := mainScaleExponent (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := importedProjectiveLevelBound d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (height2 c + logDegreeDiscScale (2 ^ M) k) ≤ ht x₀ → HasBoundedRelation g (g * height2 c) (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e)

def StageChainFiltrationAssembly : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → HighDegreeCoeffFiltration → TangentSubstitutionFiltration → RescaledChartFiltration → TriangularPivotFiltration →
  ∀ G, LayeredLineFamily G → StageChainWittFiltration G
def ParametrizationFromPolynomialBounds : Prop := PolynomialBoundProperties → StageRepresentativeParametrization
def LocalExponentSelection : Prop := ramifiedPlaceUniformizerBound → archimedeanPlacementBound → LocalRescalingShapeSelection
def BasisReductionFromIntegralScaling : Prop := IntegralScalingEstimates → AdelicBasisReduction
def StageChainConstructionAssembly : Prop := GrowthIterationProperties → PolynomialBoundProperties → IntegralScalingEstimates → QuotientHeightBound (importedProjectiveLevelBound 0 1) → LeadingMinorPivotBounds → LocalRescalingShapeSelection →
  AdelicBasisReduction → TriangularFactorization → StageChainFromNoRelation (importedProjectiveLevelBound 0 2)
def SmallParameterEstimate : Prop := heightScaleProperties → GrowthIterationProperties → PeriodRepresentation.weightedSpanLawsStatement → AuxiliaryPolynomials → (StageChainWittFiltration fun m d => importedProjectiveLevelBound (m + 2) 2 d) →
  StageRepresentativeParametrization → StageChainFromNoRelation (importedProjectiveLevelBound 0 2) → (StageChainLocalLogBound fun y => (y + 2) ^ 10 ^ 20) → SmallTangentRelationExists
def HeightIterationStep : Prop := heightScaleProperties → GrowthIterationProperties → CharZeroFieldReduction → (∀ d, SmallAuxPolynomialOrFormalTangentLifts d (importedProjectiveLevelBound d 3)) → BoundedTangentCoordinateExtension →
  charpolyCoeffHeightComparison → InvariantTangentHeightBound → SmallTangentRelationExists → HeightComparison
def TowerHeightBound : Prop := heightScaleProperties → GrowthIterationProperties → RegularStateReduction → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3)) → charpolyCoeffHeightComparison →
  HeightComparison → sourceAbcRelativeFixedDegree

end ArithmeticCore.FixedDegree2
