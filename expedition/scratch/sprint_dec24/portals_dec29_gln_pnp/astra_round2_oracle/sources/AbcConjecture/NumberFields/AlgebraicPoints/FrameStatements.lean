import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.Statements
import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Points
open MvPolynomial NumberField Module Height AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.Relative (At height HasNormalFields LatticeGain)
open AbcVojtaHyperbolicity (ht tower)
open Fintype (card)

def FramesWith (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentJac x v (a w) ≠ 0) → (∀ w, tangentJac x v (b w) ≠ 0) →
        frameSum (tangentJac x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * threshold (E g) F

def FramesTower : Prop := FramesWith fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def NormalFields (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.Size g → At 𝓛 c₀ x V A → Exceptional (Y g) (x ∘ .inl) ∨
    (HasRelation (G g) (Y g * (height c₀ + fieldError F)) fun i => x (.inl (𝓛.e i))) ∨
    HasNormalFields 𝓛 c₀ x A (G g) (Y g * (height c₀ + fieldError F))

def TraceWitness : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ ϑ₀, 𝒮.Witness ρ (algebraMap F E ∘ c) n z q t₀ ϑ₀ → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + fieldError F)) ∧
    𝒮.Spanning (algebraMap F E ∘ c) t₀ ϑ₀ (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular c t ϑ → ∀ b, 𝒮.Tangential ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.minor c t ϑ I ≠ 0 →
      (∀ j, 𝒮.logSlope c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
          w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
          w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + fieldError F))

def ComponentAtPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Size g → At 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  HasRelation (G g) (G g * height c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.Size ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * height c₀) ∧ 𝒮.Valid ρ c 𝓛.e ∧ 𝒮.Regular c t ϑ ∧ 𝒮.coord c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (ϑ₀ : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular (algebraMap F E ∘ c) t₀ ϑ₀ →
      𝒮.Spanning (algebraMap F E ∘ c) t₀ ϑ₀ (fun b k => algebraMap F E (z b k)) →
        HasRelation (G g) (G g * (height c₀ + |h|)) t ∨ 𝒮.Spanning c t ϑ z

def NextLocus : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.Size g → At 𝓛 c₀ x V A →
  (HasRelation g h fun i => x (.inl (𝓛.e i))) → ∃ (𝓛' : Locus σ r) (c' : 𝓛'.γ → F) (A' : _), 𝓛'.Size (G g) ∧
    At 𝓛' c' x V A' ∧ 𝓛'.s < 𝓛.s ∧ height c' ≤ height c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → 𝓛'.ρ i = rename .inr f

def IsolatedHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.Size g → At 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * height c₀

def InitialLocus : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, Bounded g (ρ i)) →
  (∀ l, x l ≠ 0) → Tangent ρ x v → ∃ (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size g ∧
    At 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ height c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def DescentStep : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Size g → At 𝓛 c₀ x V A → ∑ i, ht (x i) = H → LatticeGain x V (H / k) → scaleLoss (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (height c₀ + η) ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (𝓛' : Locus σ r) (c' : 𝓛'.γ → F) (A' : Matrix (Fin 𝓛'.s) (σ ⊕ Fin r) F),
      𝓛'.Size (G^[3] g) ∧ At 𝓛' c' x V A' ∧ 𝓛'.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → 𝓛'.ρ i = rename .inr f) ∧
      height c' ≤ height c₀ + G^[3] g * max (2 ^ G g * (height c₀ + η)) (H / ((Q : ℝ) + 1))

def TorusViolator : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + scaleLoss (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  LatticeGain x (Matrix.of v) ((∑ l, ht (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def GainOfFrames : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, tangentJac x v (a w) ≠ 0) →
  (∀ w, tangentJac x v (b w) ≠ 0) →
    LatticeGain x' (Matrix.of v') (frameSum (tangentJac x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def IntoTorus : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, Bounded g (ρ i)) →
  Tangent ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded (2 * g) (ρ' i)) ∧
      Tangent ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def TraceWitnessOf : Prop := BalancedDenominator → TraceWitness
def ComponentAtPointOf : Prop := EffSharp.Adjunction.RelativeLift → ∀ a G G', Step a G G' → QuotHeight G →
  EtaleParameters a G → Generator a G → InverseInRoot G → FactorHeight a G → ComponentAtPoint a G'
def NormalFieldsOf : Prop := ScaleLossLaws → Chevalley.Transfer → Chevalley.SmallSolution → TraceWitness →
  ∀ a G G', Step a G G' → ComponentAtPoint a G → GenericWitness a G → WitnessSystem a G → ValidSystem a G →
  NormalFields a G' fun g => 2 ^ G' g
def NextLocusOf : Prop := Descent.Cut → ∀ a G G', Step a G G' → NextLocus a G'
def IsolatedHeightOf : Prop := ∀ a G G', Step a G G' → Lang.RootHeight G → EtaleParameters a G → IsolatedHeight a G'
def DescentStepOf : Prop := ScaleLossLaws → ∀ a G, IsMonotoneDominating a G → (NormalFields a G fun g => 2 ^ G g) →
  Relative.TorusInequality a G → NextLocus a G → DescentStep a G
def TorusViolatorOf : Prop := ScaleLossLaws → InitialLocus → Extra.Towers.Descent.DescentRatios → ∀ a G, IsMonotoneDominating a G →
  DescentStep a G → IsolatedHeight a G → TorusViolator a G
def GainOfFramesOf : Prop := Sharp.End.RankOneDet → GainOfFrames
def FramesOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → Slow.FrameSumLe → Leaf QuotHeight → Leaf TangentQuot → GainOfFrames →
  IntoTorus → TowerNumbers → (∀ a, TorusViolator a (fair a)^[9 ^ 9]) → FramesTower

end AbcNumberFields.Points
