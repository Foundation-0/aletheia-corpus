/- Reading edition
Defines admissible named points and transfer conditions, selects nonsingular rows from
spanning families, and transfers chart regularity and ratio identities through bounded
polynomial vanishing.
-/

import P.Arithmetic.U.UniversalBoxAndCramerBounds
import P.Arithmetic.C.CharpolyTangentHeightDescent

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.Lifts3
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

def TangentEntrySizeBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size2 g →
      IsTangentFrameAt 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def SpanningColumnSelection : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def TangentEntrySizeReduction : Prop := PolynomialBoundProperties → BoundedLinearSolution → TangentEntrySizeBound

structure CoordinateNamingData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.Size2 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : IsTangentFrameAt 𝓛 c₀ x V A
  normal : ∀ b, IsTangentVectorAt2 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = normalizedColumnExchange2 𝒩.ε x V A ν
  named : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobianDet9 fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else evalParamsVars c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((normalizedColumnExchange2 𝒩.ε x V A ν).A (.inl i))
    ((normalizedColumnExchange2 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartCondition : ∀ f, (𝒩.chart2 f).IsAdmissible12 W
  chartValuesRepresented : ∀ f, (∃ p, q (nm p) = (𝒩.chart2 f).base_proof (normalizedColumnExchange2 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chart2 f).leadingMinor (normalizedColumnExchange2 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  chartRelations : ∀ f, RepresentsDifferenceQuotient q (𝒩.chart2 f).real (some (𝒩.classes.β f))
      ((𝒩.chart2 f).scaledQuotientTuple (normalizedColumnExchange2 𝒩.ε x V A ν) D W l') ∧
    ∀ i, RepresentsDifferenceQuotient q (𝒩.chart2 f).real (𝒩.classes.z f i)
        ((𝒩.chart2 f).differenceQuotientData (normalizedColumnExchange2 𝒩.ε x V A ν) i)

def JacobianUnitTransfer : Prop := PolynomialBoundProperties →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalParamsVars c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobianDet9 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalParamsVars c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalParamsVars c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def TangentSpanTransfer : Prop := PolynomialBoundProperties → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      evalParamsVars c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evalParamsVars c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ChartClassValueTransfer2 : Prop := PolynomialBoundProperties → CertificateMapCompatibility →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chart2 f).BoundedWithUnitMinors z W ∧ RepresentsDifferenceQuotient v (𝒩.chart2 f).real (some (𝒩.classes.β f))
      ((𝒩.chart2 f).scaledQuotientTuple z D W l') ∧
    ∀ i, RepresentsDifferenceQuotient v (𝒩.chart2 f).real (𝒩.classes.z f i) ((𝒩.chart2 f).differenceQuotientData z i)

def chartExpressionValues {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := normalizedColumnExchange2 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = boxCoord z k) ∨ y = aeval x (jacobianDet9 fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalParamsVars c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : GaussianRayAgreement σ s 𝓛.s r, κ.BoundedWithUnitMinors z W ∧ (y = κ.base_proof z ∨ (∃ i, y = κ.leadingMinor z i) ∨
      y = (κ.scaledQuotientTuple z D W l').1 / (κ.scaledQuotientTuple z D W l').2.1 ∨ ∃ i, y =
          (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1))}

def ChartPointCountSizeBound : Prop := PolynomialBoundProperties → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  let P := chartExpressionValues 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ agreementSizeBound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def LiftedEquationsRegular : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → (∀ i, Bounded2 g (combinedRelations 𝓛 γ' i)) ∧
    IsRegularSystemAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (combinedRelations 𝓛 γ' i)) x

def SpecializationSizeTransfer : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (inject : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), ModelRelationsHold 𝓜 I → q ∘ co = x →
  CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evalParamsVars (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    evalParamsVars (Sum.elim c₀ c') x (den f) * q (sym f) = evalParamsVars (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c →
      IsPoint2 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evalParamsVars (c ∘ inject) (v ∘ co) (den f)) ∧
      v (sym f) * evalParamsVars (c ∘ inject) (v ∘ co) (den f) = evalParamsVars (c ∘ inject) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (transferPolynomialSizeBound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evalParamsVars (Sum.elim c₀ c') x h = 0 → evalParamsVars (c ∘ inject) (v ∘ co) h = 0) →
    𝒩.SizeParams 𝓛 δ D W l' (c ∘ inject ∘ Sum.inl) T v

def PointSizeBoundReduction : Prop := TangentEntrySizeBound → QuotientOfSizeTransfer → CertificateMapCompatibility → CertificateSizeBounds →
    AdmissibleFiniteness →
  ChartPointCountSizeBound

def TransferCertificateReduction : Prop := PolynomialBoundProperties → BoundedVanishingExtension → JacobianUnitTransfer → TangentSpanTransfer → ChartClassValueTransfer2 →
    CertificateMapCompatibility →
  SpecializationSizeTransfer

def EncodingReductionAssembly : Prop := LiftedEquationsRegular → ChartPointCountSizeBound → SpanningColumnSelection → AdmissibleFiniteness →
    SpecializationSizeTransfer → ExplicitBoundGate →
  ColumnExchangeModelReduction2

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace SpanningColumnSelection

def combinedRows {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_range_eq_top {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (combinedRows A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end SpanningColumnSelection

open SpanningColumnSelection in
theorem exists_nonzero_minor_of_spanning_rows : SpanningColumnSelection := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, hSpan, hli⟩ := exists_linearIndependent' F (combinedRows A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (combinedRows A ν ∘ a)) := by
    rw [hSpan, span_range_eq_top A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (combinedRows A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, combinedRows]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.One
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace ChartClassValueTransfer2

private theorem bounded_mono136 (hB : PolynomialBoundProperties) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem bounded_X (hB : PolynomialBoundProperties) {τ : Type} (i : τ) :
    Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_one (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) :
    Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) :
    Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem boxCoord_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S)
    (k : Incidence ι s s' r') : boxCoord (z.map f) k = f (boxCoord z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem universalBox_map_aeval_boxCoord {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : GaussianRayData ι s s' r' S) :
    (universalBox ι s s' r').map (aeval (R := ℤ) (boxCoord z)).toRingHom = z := by
  cases z
  simp [GaussianRayData.map, universalBox, boxCoord]

private theorem box_expressions_eval_universalBox (hN : CertificateMapCompatibility) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : GaussianRayAgreement σ s s' r) {R : Type} [CommRing R] (z : GaussianRayData (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.leadingMinor z i = aeval (boxCoord z) (κ.leadingMinor (universalBox (σ ⊕ Fin r) s s' r') i)) ∧
      κ.base_proof z = aeval (boxCoord z) (κ.base_proof (universalBox (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.differenceQuotientData z i = Prod.map (aeval (boxCoord z)) (Prod.map (aeval (boxCoord z)) id)
        (κ.differenceQuotientData (universalBox (σ ⊕ Fin r) s s' r') i)) ∧
      κ.scaledQuotientTuple z D W l' = Prod.map (aeval (boxCoord z)) (Prod.map (aeval (boxCoord z)) id)
        (κ.scaledQuotientTuple (universalBox (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (boxCoord z)).toRingHom
      (universalBox (σ ⊕ Fin r) s s' r')
  rw [universalBox_map_aeval_boxCoord] at h
  exact h

open scoped Classical in
def coordNamePoly {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : GaussianRayData ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : Incidence ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, boxCoord name k = some (nm p) then X (.inr h.choose) else 0

private theorem bounded_one_coordNamePoly (hB : PolynomialBoundProperties) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : GaussianRayData ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : Incidence ι s s' r') :
    Bounded2 1 (coordNamePoly (γ := γ) name nm k) := by
  unfold coordNamePoly
  split_ifs
  exacts [bounded_X hB _, bounded_zero hB 1]

private theorem aeval_coordNamePoly_eq_boxCoord {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : GaussianRayData ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hNameInRange : ∀ k φ, boxCoord name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : Incidence ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (coordNamePoly name nm k) = boxCoord (name.map fun o => o.elim 0 u) k := by
  rw [boxCoord_map]
  unfold coordNamePoly
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : boxCoord name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hNameInRange k φ hk
      exact absurd ⟨p, hk⟩ h

variable {BoxRow γ Ξ S : Type} [CommRing S]

private theorem aeval_aeval_of_eval_eq {R : Type} [CommRing R] (θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : BoxRow → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial BoxRow ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (hVanishTransfer : BoundedVanishingTransfer G y w)
    {evalValues : BoxRow → F}
    {evalWitness : BoxRow → S} (hy : ∀ k, aeval y (θ k) = evalValues k) (hw : ∀ k, aeval w (θ k) = evalWitness k)
    {P Q : MvPolynomial BoxRow ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ)
    (h : aeval evalValues Q * o.elim 1 (y ∘ .inr) = aeval evalValues P) :
    aeval evalWitness Q * o.elim 1 (w ∘ .inr) = aeval evalWitness P := by
  have hP' := (hB BoxRow (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB BoxRow (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_one hB 1, bounded_X hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (bounded_mono136 hB (Nat.le_succ _) hn)
    exact bounded_mono136 hB (by omega) hs
  have hEvalSpec : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : BoxRow → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_aeval_of_eval_eq θ u e he, aeval_aeval_of_eval_eq θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := hVanishTransfer _ hE (by rw [hEvalSpec y evalValues hy, h, sub_self])
  rwa [hEvalSpec w evalWitness hw, sub_eq_zero] at h0

private theorem matchesClassValue_transfer (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (hVanishTransfer : BoundedVanishingTransfer G y w) {evalValues : BoxRow → F} {evalWitness : BoxRow → S} (hy : ∀ k, aeval y (θ k) = evalValues k)
    (hw : ∀ k, aeval w (θ k) = evalWitness k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hWitness : ∀ p, w (.inr p) = v (nm p)) (isReal2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial BoxRow ℤ × MvPolynomial BoxRow ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : RepresentsDifferenceQuotient q isReal2 μ (Prod.map (aeval evalValues) (Prod.map (aeval evalValues) id) Y)) :
    RepresentsDifferenceQuotient v isReal2 μ (Prod.map (aeval evalWitness) (Prod.map (aeval evalWitness) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval evalValues Y.1 = 0 := h
    have := transfer hB hG hθ hVanishTransfer hy hw h₁ (bounded_zero hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval evalWitness Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ hVanishTransfer hy hw h₁ h₂ (some p)
      (by show aeval evalValues Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval evalWitness Y.2.1 * w (.inr p) = aeval evalWitness Y.1 at this
    rwa [hWitness, hp] at this

end ChartClassValueTransfer2

open ChartClassValueTransfer2 in
theorem chart_class_value_transfer : ChartClassValueTransfer2 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v hConstantCase2 hVanishTransfer hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := hConstantCase2.chartCondition f
  obtain ⟨hKronecker, hbase, hEntryBound, hAux⟩ := certificate_size_bounds hB σ s 𝓛.s r r' D W l' (𝒩.chart2 f) hs hl
  have hG : 2 * boxPolynomialSizeBound (card σ + r) W D l' + 2 ≤ transferPolynomialSizeBound (card σ + r) g W D l' := by
    unfold transferPolynomialSizeBound
    omega
  have hθ := bounded_one_coordNamePoly (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_coordNamePoly_eq_boxCoord 𝒩.name nm hConstantCase2.named c₀ q
  rw [hConstantCase2.names] at hy
  have hw := aeval_coordNamePoly_eq_boxCoord 𝒩.name nm hConstantCase2.named c v
  obtain ⟨hDeg4, hCard4, hHt4, hSpec2⟩ := box_expressions_eval_universalBox hN (𝒩.chart2 f) (normalizedColumnExchange2 𝒩.ε x V A ν) D W l'
  obtain ⟨hDeg, hCard, hHt, hSpec⟩ := box_expressions_eval_universalBox hN (𝒩.chart2 f) z D W l'
  have unit : ∀ P, Bounded2 (boxPolynomialSizeBound (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (boxCoord (normalizedColumnExchange2 𝒩.ε x V A ν)) P → IsUnit (aeval (boxCoord z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ hVanishTransfer hy hw hP (bounded_one hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (hConstantCase2.chartValuesRepresented f).1
    rw [hCard]
    exact unit _ hbase p (hp.trans hCard4)
  · obtain ⟨p, hp⟩ := (hConstantCase2.chartValuesRepresented f).2 i
    rw [hDeg]
    exact unit _ (hKronecker i) p (hp.trans (hDeg4 i))
  · have h := (hConstantCase2.chartRelations f).1
    rw [hSpec2] at h
    rw [hSpec]
    exact matchesClassValue_transfer hB hG hθ hVanishTransfer hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (hConstantCase2.classes f).1) _ hAux.1 hAux.2 h
  · have h := (hConstantCase2.chartRelations f).2 i
    rw [hHt4] at h
    rw [hHt]
    exact matchesClassValue_transfer hB hG hθ hVanishTransfer hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((hConstantCase2.classes f).2 i) _ (hEntryBound i).1 (hEntryBound i).2 h

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end
