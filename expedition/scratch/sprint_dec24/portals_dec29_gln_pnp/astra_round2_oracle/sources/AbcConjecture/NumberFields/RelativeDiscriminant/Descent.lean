import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.TorusDescent.Descent
import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols
import AbcConjecture.NumberFields.RelativeDiscriminant.Statement

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcVojtaHyperbolicity (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def IsState : Prop := EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsTangentBasis (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def TangentBasis : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  IsState 𝓛 c a → ∃ v, IsTangentBasis 𝓛 c a v

def EtaleArc : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  EtaleAt T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def NextState : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.Size g → IsState 𝓛 c a → HasRelation g h (a ∘ 𝓛.e) → ∃ (𝓛' : Locus (Fin d) 0) (c' : 𝓛'.γ → k),
    𝓛'.Size ((g + 2) ^ (d + 3)) ∧ IsState 𝓛' c' a ∧ 𝓛'.s + 1 = 𝓛.s ∧ height c' ≤ height c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def ZeroState : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Size g → IsState 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height c

def ArcsOrRelation : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.Size g → IsState 𝓛 c a →
  IsTangentBasis 𝓛 c a v → (∀ i, Bounded g (ξ i)) → HasRelation (G g) (G g * height c) (a ∘ 𝓛.e) ∨ HasArcs ξ a v

def StateSystem : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.Size g →
  IsState 𝓛 c a → IsTangentBasis 𝓛 c a v → (∀ i, Bounded e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (𝓛' : Locus (Fin 𝓛.s) r) (c' : 𝓛'.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ 𝓛'.s = 𝓛.s ∧ 𝓛'.Size (2 * g + 1) ∧
    height c' = height c ∧ At 𝓛' c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ x l = aeval a P

def CoefficientHeight : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (charCoeff k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded e P → ht (aeval (charCoeff k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def GainMono : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → LatticeGain (x ∘ f) (V.submatrix id f) g → LatticeGain x V g'

def StepDown : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Size (2 ^ 2 ^ L) →
  IsState 𝓛 c (charCoeff k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ excess x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ stepLog d n L : ℕ) * (height c + scaleLoss (2 ^ 2 ^ stepLog d n L) k) ≤ ht x₀ →
  HasRelation (2 ^ 2 ^ stepLog d n L) (ht x₀ / (Q + 1)) (charCoeff k d x₀ ∘ 𝓛.e)

def factor (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => level d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ stepLog d n L + 1) ^ d * factor d n s (stepLog d n L + d + 3) + 2) ^ 2 ^ 2 ^ stepLog d n L

def relativeFactor (d n : ℕ) : ℕ := 2 * factor d n d (d + n + 2)
def relativeExp (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => stepLog d n L + d + 3)^[d] (d + n + 2)

def NextStateOf : Prop := Descent.Cut → NextState
def ZeroStateOf : Prop := ∀ b G G', Four.Step b G G' → Lang.RootHeight G → EtaleParameters b G → ZeroState b G'
def ArcsOrRelationOf : Prop := EtaleArc → ∀ b G G', Four.Step b G G' → QuotHeight G → EtaleParameters b G →
  ArcsOrRelation b G'
def StepDownOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → TangentBasis → (∀ d, ArcsOrRelation d (level d 3)) → StateSystem →
  CoefficientHeight → GainMono → Symbols → TorusWith → StepDown
def DescentOf : Prop := ScaleLossLaws → NextState → (∀ d, ZeroState d (level d 3)) → CoefficientHeight → StepDown →
  ∀ d n : ℕ, RelativeAt d n (relativeFactor d n) (relativeExp d n)
def TowerBounds : Prop := PolyDominatingIterateLaws → ∀ d n : ℕ,
  relativeFactor d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  relativeExp d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end AbcNumberFields.Relative
