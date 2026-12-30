module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.ValuesAtPoints

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers AbcNumberFields.V.Taylor
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

def valueCount (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (chartCount N s' W + 1)

def valueSize (N g W D l' : ℕ) : ℕ :=
  100 * (chartSize N W D l' + tangentSize N g + 3) * (N + 1) ^ 2 * (tangentSize N g + g + 2)

def chartModelSize (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def pointValues {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : Locus σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := columnsAt ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = slot z k) ∨ y = aeval x (jacobian fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : Chart σ s 𝓛.s r, κ.Regular z W ∧ (y = κ.base z ∨ (∃ i, y = κ.pivot z i) ∨
      y = (κ.gain z D W l').1 / (κ.gain z D W l').2.1 ∨ ∃ i, y = (κ.entry z i).1 / (κ.entry z i).2.1))}

def combined {σ : Type} {r : ℕ} (𝓛 : Locus σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def PointValues : Prop := BoundedLaws → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : Locus σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Size g → 𝓛.At x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := pointValues 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ valueCount (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (valueSize (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def CombinedEtale : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.Size g → 𝓛.At x V A → (∀ i, Bounded g (combined 𝓛 γ' i)) ∧
    EtaleAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (combined 𝓛 γ' i)) x

def FitOfModel : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : Locus σ r) (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (𝓜 : Model γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (jm : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), ModelHolds 𝓜 I → q ∘ co = x →
  FitsAtPoint 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ evalAt (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    evalAt (Sum.elim 𝓛.c c') x (den f) * q (sym f) = evalAt (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), Satisfies I c → IsPoint 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evalAt (c ∘ jm) (v ∘ co) (den f)) ∧
      v (sym f) * evalAt (c ∘ jm) (v ∘ co) (den f) = evalAt (c ∘ jm) (v ∘ co) (num f)) →
    (∀ h, Bounded (2 * (chartTransferSize (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evalAt (Sum.elim 𝓛.c c') x h = 0 → evalAt (c ∘ jm) (v ∘ co) h = 0) →
    𝒩.Fit 𝓛 δ D W l' (c ∘ jm ∘ Sum.inl) T v

def ChartModelSizes : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + valueCount N s' W ≤ chartModelSize a g ∧ valueSize N g W D l' ≤ chartModelSize a g ∧
    2 * (chartTransferSize N g W D l' + 1) * (valueCount N s' W * valueSize N g W D l' + 1) ≤ chartModelSize a g ∧
    chartCount N s' W + 3 * (N + 1) ^ 2 + 4 ≤ chartModelSize a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ chartModelSize a g ∧
    chartModelSize a g ≤ fair a g

def PointValuesOf : Prop := TangentQuotients → QuotientOfPolynomials → ChartNatural → ChartSizes → LegalCharts →
  PointValues
def FitOfModelOf : Prop := BoundedLaws → InheritQuotients → FitEquations → FitColumns → FitCharts → ChartNatural →
  FitOfModel
def ChartModelOfParts : Prop := CombinedEtale → PointValues → SpanBasis → LegalCharts → FitOfModel → ChartModelSizes →
  ChartModelOf

end AbcNumberFields.Extra.Towers.Gate
