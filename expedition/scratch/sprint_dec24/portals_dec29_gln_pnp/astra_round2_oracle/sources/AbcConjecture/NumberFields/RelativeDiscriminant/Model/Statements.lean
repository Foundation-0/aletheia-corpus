import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.Sizes
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers AbcNumberFields.V.Taylor
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate

def TangentQuotients : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size g → At 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize (tangentSize (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize (tangentSize (card σ + r) g) (Sum.elim c₀ x) (A k l)

def SpanBasis : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def TangentQuotientsOf : Prop := BoundedLaws → Cramer → TangentQuotients

structure FitsAtPoint {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : Locus σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.Size g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : At 𝓛 c₀ x V A
  normal : ∀ b, TangentTo 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = columnsAt 𝒩.ε x V A ν
  named : ∀ k φ, slot 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobian fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else evalAt c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((columnsAt 𝒩.ε x V A ν).A (.inl i))
    ((columnsAt 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  legal : ∀ f, (𝒩.chart f).Legal W
  minors : ∀ f, (∃ p, q (nm p) = (𝒩.chart f).base (columnsAt 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chart f).pivot (columnsAt 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  represents : ∀ f, Represents q (𝒩.chart f).real (some (𝒩.classes.β f))
      ((𝒩.chart f).gain (columnsAt 𝒩.ε x V A ν) D W l') ∧
    ∀ i, Represents q (𝒩.chart f).real (𝒩.classes.z f i) ((𝒩.chart f).entry (columnsAt 𝒩.ε x V A ν) i)

def FitEquations : Prop := BoundedLaws → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalAt c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobian fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalAt c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def FitColumns : Prop := BoundedLaws → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, evalAt c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evalAt c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def FitCharts : Prop := BoundedLaws → ChartNatural → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chart f).Regular z W ∧ Represents v (𝒩.chart f).real (some (𝒩.classes.β f)) ((𝒩.chart f).gain z D W l') ∧
    ∀ i, Represents v (𝒩.chart f).real (𝒩.classes.z f i) ((𝒩.chart f).entry z i)

def pointValues {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : Locus σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := columnsAt ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = slot z k) ∨ y = aeval x (jacobian fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : Chart σ s 𝓛.s r, κ.Regular z W ∧ (y = κ.base z ∨ (∃ i, y = κ.pivot z i) ∨
      y = (κ.gain z D W l').1 / (κ.gain z D W l').2.1 ∨ ∃ i, y = (κ.entry z i).1 / (κ.entry z i).2.1))}

def PointValues : Prop := BoundedLaws → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Size g → At 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := pointValues 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ valueCount (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (valueSize (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def CombinedEtale : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.Size g → At 𝓛 c₀ x V A → (∀ i, Bounded g (combined 𝓛 γ' i)) ∧
    EtaleAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (combined 𝓛 γ' i)) x

def FitOfModel : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : Locus σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (𝓜 : Model γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (jm : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), ModelHolds 𝓜 I → q ∘ co = x →
  FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ evalAt (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    evalAt (Sum.elim c₀ c') x (den f) * q (sym f) = evalAt (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), Satisfies I c → IsPoint 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evalAt (c ∘ jm) (v ∘ co) (den f)) ∧
      v (sym f) * evalAt (c ∘ jm) (v ∘ co) (den f) = evalAt (c ∘ jm) (v ∘ co) (num f)) →
    (∀ h, Bounded (2 * (chartTransferSize (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evalAt (Sum.elim c₀ c') x h = 0 → evalAt (c ∘ jm) (v ∘ co) h = 0) →
    𝒩.Fit 𝓛 δ D W l' (c ∘ jm ∘ Sum.inl) T v

def PointValuesOf : Prop := TangentQuotients → QuotientOfPolynomials → ChartNatural → ChartSizes → LegalCharts →
  PointValues

def FitOfModelOf : Prop := BoundedLaws → InheritQuotients → FitEquations → FitColumns → FitCharts → ChartNatural →
  FitOfModel

def ChartModelFromStages : Prop := CombinedEtale → PointValues → SpanBasis → LegalCharts → FitOfModel → ChartModelBounds →
  ChartModelOf

end AbcNumberFields.Relative.Model
