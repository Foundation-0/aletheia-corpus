import AbcConjecture.NumberFields.Vojta.Cover.Statement
import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main
import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
import AbcConjecture.NumberFields.Vojta.Charts.Statement
import AbcConjecture.NumberFields.AllDegrees.BalancedDenominator
import AbcConjecture.NumberFields.AllDegrees.Vojta.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open MvPolynomial NumberField Module Height AbcNumberFields.V UniformInequality
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.V.Types (Class HasClassForms)
open AbcNumberFields.V.Slow (Frames scale OnFamily FibreDimLT Dominates)

def scaleLoss (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + logRootDisc F

def Conclusion {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    scaleLoss B F ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalRoot c t ϑ 𝒜.W = 0 → (∀ f, evalRoot c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalRoot c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalRoot c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
    HasRelation e (r * J) fun l => t (.inl l)

def ProductFormula (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Etale I → 𝒜.HasForms I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, Conclusion 𝒜 I e δ C

def Uniformiser : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ lh u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * fieldError F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def ArchimedeanScale : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * fieldError F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def ClassChoice : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → Class Φ B s) (b' : FinitePlace F → Class Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * fieldError F) ∧
      (∀ w, (a' w).Admissible l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a' b'

def ClassFormula : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (Class Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → HasClassForms 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → Class Φ B s) (b : FinitePlace F → Class Φ B s),
      scaleLoss B' F ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 →
      (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b → HasRelation e (r * J) t

def ModelFrameBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → ModelHolds 𝓜 I → ModelComplete 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), scaleLoss B' F ≤ ρ * J →
      Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        HasRelation e (r * J) t

def Gate : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : Point X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → scaleLoss B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ frameSum (fun β => z.val (logJac X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        HasRelation e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcVojtaHyperbolicity.Pair} (𝒰 : Frames P)
def Violates (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : Point P.K F) : Prop :=
  scaleLoss B F ≤ ρ * scale P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    frameSum (fun β => z.val (P.logJacobian (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def Excluded (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * scale P z) → OnFamily I h c (fun i => z.val (𝒰.gen i)) →
    ¬ Violates 𝒰 ε ρ B z
def ExcludedBelow (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ),
    FibreDimLT I h s → Excluded 𝒰 ε I h
end Descent

def SmallRelation : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : Fibration) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : Point P.K F) (z : Point X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * scale P z₀) → Violates 𝒰 ε ρ B z₀ →
          HasRelation e (η * scale P z₀) fun i => z.val (X.T i)
def OpenPartExcluded : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  ExcludedBelow 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ), I.IsPrime → Dominates I 𝒰.gen → h ∉ I → FibreDimLT I h (s + 1) →
      ∃ h' ∉ I, Excluded 𝒰 ε I h'
def AllExcluded : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ s : ℕ, ExcludedBelow 𝒰 ε s
def FrameVojta : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * threshold B' F

def ScaleLossLaws : Prop := ∀ (F : Type) [Field F] [NumberField F], scaleLoss 1 F = fieldError F ∧
  ∀ B : ℕ, 1 ≤ scaleLoss B F ∧ threshold B F = B * scaleLoss B F ∧ ∀ B', B ≤ B' → scaleLoss B F ≤ scaleLoss B' F
def CoverOf : Prop := Cover.WeightSum → Cover.BaseExists → Cover.FormDescends → ProductFormula (· = 1) →
  ProductFormula fun _ => True
def UniformiserOf : Prop := IdealCovering → Uniformiser
def ArchimedeanScaleOf : Prop := BalancedElement → ArchimedeanScale
def ClassChoiceOf : Prop := Types.LocalSizes → Types.FiniteValues → Types.LocalClass → Uniformiser → ArchimedeanScale →
  ClassChoice
def ClassFormulaOf : Prop := ScaleLossLaws → Taylor.ClassFamily → Types.ClassCover → Types.LocalSizes →
  (ProductFormula fun _ => True) → ClassFormula
def ModelFrameBoundOf : Prop := ScaleLossLaws → Types.ModelForms → ClassFormula → Types.AdmissibleFinite → ClassChoice → ModelFrameBound
def FiniteModelFramesOf : Prop := ScaleLossLaws → FrameModel.ModelExists → ModelFrameBound → Gate
def SmallRelationOf : Prop := ScaleLossLaws → Slow.RationalHeight → Slow.CoordinateHeight → Slow.FrameSumCompare →
  Contraction → Gate → SmallRelation
def OpenPartExcludedOf : Prop := ScaleLossLaws → Slow.SpecialisedPoint → Slow.AlgebraicSpecialises →
  Slow.DependentExchange → Slow.GenericFibration → SmallRelation → OpenPartExcluded
def AllExcludedOf : Prop := ScaleLossLaws → OpenPartExcluded → AllExcluded
def FrameVojtaOf : Prop := ScaleLossLaws → Slow.RationalHeight → Slow.CoordinateHeight → Slow.FrameSumLe → AllExcluded →
  FrameVojta
def AllPointsOf : Prop := ThresholdLaws → Charts.ExistsCover → Charts.BoundsOfCover → Charts.SumOverPlaces →
  Charts.CountOverPlaces → FrameVojta → VojtaAllPoints
def AllDegreesOf : Prop := ThresholdLe → VojtaAllPoints → VojtaAllDegrees

end AbcNumberFields.DegreeFree.Vojta
