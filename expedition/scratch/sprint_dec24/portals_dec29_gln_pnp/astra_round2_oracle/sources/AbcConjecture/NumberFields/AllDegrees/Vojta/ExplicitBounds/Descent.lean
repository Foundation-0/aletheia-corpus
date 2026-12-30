import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open NumberField Height MvPolynomial Module AbcNumberFields.V
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.EffectiveHeightInequalities (Good jump Lift Jump From Bounded Exceptional AlgOfSize QuotOfSize Specialises Tangent tangentJac
  PairBounded CoverBounded State NextState QuotHeight TangentQuot)
open AbcNumberFields.V.EffectiveHeightInequalities.Field (Sized IsSmallSetOfBoundedSize)
open AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities (DualTo)
open AbcNumberFields.V.Gauss (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def FrameBoundWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, IsSmallSetOfBoundedSize (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : Point X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → threshold (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ frameSum (fun β => z.val (logJac X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasRelation (G g₁) (r * J) fun i => z.val (X.T i)

def SmallRelationWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (der : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, logJac der (u a) ≠ 0 ∧ AlgOfSize g y (ι (logJac der (u a)))) →
    ∃ 𝒢 : Finset X.K, IsSmallSetOfBoundedSize (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : Point X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        threshold (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          frameSum (fun β => z.val (ι (logJac der (u β)))) (fun β i => z.val (ι (u β i))) a b →
          HasRelation (G g) (r * J) fun i => z.val (X.T i)

def StepWith : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : State σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.Size g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.IsEtaleAtPoint c (x ∘ .inl) → EffectiveHeightInequalities.Violates g x v →
        threshold (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.free c (x ∘ .inl)) ∨
          HasRelation (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def Level : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : State σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.Size g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.IsEtaleAtPoint c (x ∘ .inl) → EffectiveHeightInequalities.Violates g x v →
        threshold (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def NoViolator : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent ρ x v → EffectiveHeightInequalities.Violates g x v →
      threshold (G g) F ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

def QuotFramesWith : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * threshold (G g) F

def FieldFramesWith : Prop := ∀ (g : ℕ) (P : AbcVojtaHyperbolicity.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded g P T → DualTo P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.logJacobian (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, IsSmallSetOfBoundedSize (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * threshold (G g) F

def VojtaDualWith : Prop :=
  ∀ (g : ℕ) (P : AbcVojtaHyperbolicity.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : Charts.Cover P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), DualTo P T → PairBounded g P T → CoverBounded g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + threshold (G g) F

def NormalBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, GaussHyp.Small S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v → S.NormalAt lead x → S.Exceptional (G n) x ∨
      logHeight (S.plucker v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * threshold (G n) F
end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds

namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcNumberFields.V
open AbcNumberFields.V.EffectiveHeightInequalities (Good jump Lift Jump NextState QuotHeight TangentQuot)

def baseBound (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def vojtaBound (B : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B)

def BaseOf : Prop := ThresholdLaws → ∀ B, CalcOneWith B → Good (baseBound B) ∧ CalcOneWith (baseBound B)
def FrameBoundWithOf : Prop := ScaleLossLaws → ∀ G G', Lift G G' → EffectiveHeightInequalities.Size.Laws G → EffectiveHeightInequalities.Field.ModelExistsWith G →
  ModelFrameBoundWith G → FrameBoundWith G'
def SmallRelationWithOf : Prop := ThresholdLaws → Slow.FrameSumCompare → ∀ G G', Lift G G' → EffectiveHeightInequalities.Size.Laws G →
  EffectiveHeightInequalities.Field.RationalHeightWith G → EffectiveHeightInequalities.Field.ContractionWith G → FrameBoundWith G → SmallRelationWith G'
def StepWithOf : Prop := ThresholdLaws → EffectiveHeightInequalities.Field.TangentBasis → ∀ G G', Lift G G' → EffectiveHeightInequalities.Size.Laws G → TangentQuot G →
  EffectiveHeightInequalities.Field.FibrationOfState G → EffectiveHeightInequalities.Field.PointWith G → SmallRelationWith G → StepWith G'
def LevelOf : Prop := ThresholdLaws → ∀ G G', Jump 1 G G' → NextState G → StepWith G → Level G'
def NoViolatorOf : Prop := ThresholdLaws → ∀ G G', Jump 1 G G' → Level G → NoViolator G'
def FramesWithOf : Prop := ThresholdLaws → Slow.FrameSumLe → ∀ G G', Lift G G' → QuotHeight G → TangentQuot G →
  NoViolator G → FramesWith G'
def QuotFramesWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → QuotHeight G → FramesWith G → QuotFramesWith G'
def NormalBoundWithOf : Prop := ThresholdLaws → Gauss.BlocksWithoutFree → ∀ G G', Lift G G' → QuotFramesWith G →
  EffectiveHeightInequalities.FrameVojtaInequalities.PlacesBoundWith G → EffectiveHeightInequalities.FrameVojtaInequalities.Homogenise G → NormalBoundWith G'
def GaussWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → NormalBoundWith G → GaussWith G'
def TermsWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → QuotFramesWith G → TermsWith G'
def HypersurfaceWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → EffectiveHeightInequalities.FrameVojtaInequalities.FormsHeight G → GaussWith G →
  HypersurfaceWith G'
def FieldFramesWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → EffectiveHeightInequalities.Size.Laws G → EffectiveHeightInequalities.Field.RationalHeightWith G →
  FramesWith G → FieldFramesWith G'
def VojtaDualWithOf : Prop := ThresholdLaws → Charts.SumOverPlaces → Charts.CountOverPlaces → ∀ G G', Lift G G' →
  EffectiveHeightInequalities.Size.Laws G → EffectiveHeightInequalities.Field.PointWith G → EffectiveHeightInequalities.FrameVojtaInequalities.BoundsOfCoverWith G → FieldFramesWith G → VojtaDualWith G'
def VojtaWithOf : Prop := DualExists → Bertini.DerivationExt → ∀ G, VojtaDualWith G → VojtaWith G
def BoundComputable : Prop := EffectiveHeightInequalities.JumpComputable → ∀ B, Computable B → Computable (vojtaBound B)
def AllPointsOfWith : Prop := ∀ G, VojtaWith G → VojtaAllPoints

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
