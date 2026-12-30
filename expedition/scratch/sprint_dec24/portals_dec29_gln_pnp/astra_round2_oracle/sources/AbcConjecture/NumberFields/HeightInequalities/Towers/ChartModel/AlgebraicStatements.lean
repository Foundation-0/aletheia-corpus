module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)

def QuotientOfPolynomials : Prop := BoundedLaws → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → Bounded g P → Bounded g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def InheritQuotients : Prop := BoundedLaws → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded e (num f) ∧ Bounded e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  Inherits (2 * (g + 1) * (card Ψ * e + 1)) y w → Inherits g (Sum.elim y q) (Sum.elim w q')

def Cramer : Prop := BoundedLaws → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, Bounded g (M i j)) →
  (∀ i, Bounded g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)

def TangentQuotients : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Size g → 𝓛.At x V A →
  ∀ l, (∀ i, QuotOfSize (tangentSize (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize (tangentSize (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def ChartNatural : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : Chart σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : Columns (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.pivot (z.map f) i = f (κ.pivot z i)) ∧ κ.base (z.map f) = f (κ.base z) ∧
    (∀ i, κ.entry (z.map f) i = Prod.map f (Prod.map f id) (κ.entry z i)) ∧
    κ.gain (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.gain z D W l')

def ChartSizes : Prop := BoundedLaws → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : Chart σ s s' r), s' ≤ card σ → κ.Legal W →
  let z := genericColumns (σ ⊕ Fin r) s s' r'
  let b := chartSize (card σ + r) W D l'
  (∀ i, Bounded b (κ.pivot z i)) ∧ Bounded b (κ.base z) ∧
    (∀ i, Bounded b (κ.entry z i).1 ∧ Bounded b (κ.entry z i).2.1) ∧
    Bounded b (κ.gain z D W l').1 ∧ Bounded b (κ.gain z D W l').2.1

def LegalCharts : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : Chart σ s s' r | κ.Legal W}.Finite ∧
    Set.ncard {κ : Chart σ s s' r | κ.Legal W} ≤ chartCount (card σ + r) s' W

def SpanBasis : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def TangentQuotientsOf : Prop := BoundedLaws → Cramer → TangentQuotients

end AbcNumberFields.Extra.Towers.Gate
