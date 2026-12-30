module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.TorusNormalFields
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.FrameInequality.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def NextLocus : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.Size g → 𝓛.At x V A → (HasRelation g h fun i => x (.inl (𝓛.e i))) →
    ∃ (𝓛' : Locus σ r) (A' : _), 𝓛'.Size (G g) ∧ 𝓛'.At x V A' ∧ 𝓛'.s < 𝓛.s ∧ 𝓛'.height ≤ 𝓛.height + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → 𝓛'.ρ i = rename .inr f

def IsolatedHeight : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.Size g → 𝓛.At x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.height

def TorusViolator : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  LatticeGain x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def GainOfFrames : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, tangentJac x v (a w) ≠ 0) →
  (∀ w, tangentJac x v (b w) ≠ 0) →
    LatticeGain x' (Matrix.of v') (frameSum (tangentJac x v) (fun I s => x (I s)) a b - card σ ^ 2)

def IntoTorus : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, Bounded g (ρ i)) → Tangent ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded (2 * g) (ρ' i)) ∧ Tangent ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def TowerNumbers : Prop := ∀ g : ℕ, let Z := ((fair (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5)

def NextLocusOf : Prop := Descent.Cut → ∀ a G G', Step a G G' → NextLocus a G'
def IsolatedHeightOf : Prop := ∀ a G G', Step a G G' → Lang.RootHeight G → EtaleParameters a G → IsolatedHeight a G'
def TorusViolatorOf : Prop := ∀ a G, IsMonotoneDominating a G → (NormalFields a G fun g => 2 ^ G g) → TorusInequality a G → NextLocus a G →
  IsolatedHeight a G → TorusViolator a G
def GainOfFramesOf : Prop := Sharp.Limit.PrimePlaces → Sharp.End.RankOneDet → GainOfFrames
def FramesRatOf : Prop := PolyDominatingIterateLaws → Slow.FrameSumLe → Leaf QuotHeight → Leaf TangentQuot → GainOfFrames → IntoTorus →
  TowerNumbers → (∀ a, TorusViolator a (fair a)^[9 ^ 9]) → FramesRatTower
def IntTermsOf : Prop := FramesRatTower → IntTermsTower

end AbcNumberFields.V.Four
