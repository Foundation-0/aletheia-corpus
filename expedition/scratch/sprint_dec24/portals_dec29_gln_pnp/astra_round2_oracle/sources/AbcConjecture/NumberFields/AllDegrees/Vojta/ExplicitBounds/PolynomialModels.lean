import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.PlaceClasses
import AbcConjecture.NumberFields.AllDegrees.Vojta.RationalFunctions

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)
open AbcNumberFields.V.Types (Class HasClassForms)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded ModelBounded QuotHeight)
open Fintype (card)

def ConclusionAt {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    scaleLoss B F ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalRoot c t ϑ 𝒜.W = 0 → (∀ f, evalRoot c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalRoot c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalRoot c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
    HasRelation e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def ProductFormulaWith (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.Etale I →
    𝒜.HasForms I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → EffectiveHeightInequalities.Gate.CoverSize g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ConclusionAt 𝒜 I e (G g) δ C r ρ

def CalcWideWith : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), scaleLoss (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), IsUnit (σ M) ∧ k < p ∧
      KillsAt p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def StagesWith : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den → (∀ l, Bounded g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    SystemPoint den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def MasterWith : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded g den → (∀ l, Bounded g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    SystemPoint den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
      Family p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def ShortMultiplesWith : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, lh (y i) ≤ Y) →
    L + Y + C * fieldError F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, lh (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lh (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * fieldError F ∧
      lh (t b) ≤ 2 * Real.log w ∧ lh (v b i) ≤ 2 * Real.log w

def StagesAlgebraWith : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (Witt p)) (num : β → MvPolynomial α (Witt p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : Extended α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → Killable p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : Extended α β μ → Witt p,
      KillsAt p n 3 k' x (extendedRel den num e E mon) (stagePlace u) (stageExponent a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def MergeWith : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldError F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lh (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lh (w f s i) ≤ ν) ∧
      (∀ f, lh (y f) ≤ ν' ∧ lh (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lh U ≤ N * J ∧ M ≠ 0 ∧
      lh M ≤ N * fieldError F ∧ lh μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + orderSum β a b / finrank ℚ F ≤ logNorm U + N * fieldError F

def ClassFormulaWith : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (Class Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, EffectiveHeightInequalities.Gate.ClassSize g' κ) → HasClassForms 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → Class Φ B s) (b : FinitePlace F → Class Φ B s),
      scaleLoss (G g') F ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 →
      (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b → HasRelation e (r * J) t

def ModelFrameBoundWith : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), scaleLoss (G g') F ≤ ρ * J →
      Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        HasRelation e (r * J) t

def ConclusionAtLifts : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Etale I → Cover.IsWeightSum E τ → Cover.IsBase 𝒜 M τ ℬ →
    ConclusionAt ℬ I e B δ C r ρ → ConclusionAt 𝒜 I e B δ C r ρ

def CalcWideWithOf : Prop := ScaleLossLaws → ∀ G G', EffectiveHeightInequalities.Lift G G' → CalcOneWith G → CalcWideWith G'
def ShortMultiplesWithOf : Prop := SmallDifferent → SmallRemainder → ∀ G G', EffectiveHeightInequalities.Lift G G' → ShortMultiplesWith G'
def StagesAlgebraWithOf : Prop := RationalSystemLocalFacts → ∀ G G', EffectiveHeightInequalities.Lift G G' → StagesAlgebraWith G'
def StagesWithOf : Prop := ScaleLossLaws → CancelPlace → ∀ G G', EffectiveHeightInequalities.Lift G G' → CalcWideWith G → StagesAlgebraWith G →
  ShortMultiplesWith G → EffectiveHeightInequalities.Gate.SpecializeBoundWith G → StagesWith G'
def MasterWithOf : Prop := ScaleLossLaws → ∀ G G', EffectiveHeightInequalities.Lift G G' → EffectiveHeightInequalities.Gate.FamilyRetractionWith G →
  EffectiveHeightInequalities.Gate.SpecializeBoundWith G → StagesWith G → MasterWith G'
def MergeWithOf : Prop := Denominators → DominantSum → CommonPlace → ∀ G G', EffectiveHeightInequalities.Lift G G' → MergeWith G'
def BoundedAssemblyReduction : Prop := ScaleLossLaws → BalancedDenominator → ∀ G G', EffectiveHeightInequalities.Lift G G' → MasterWith G → MergeWith G →
  EffectiveHeightInequalities.Gate.SystemExistsWith G → EffectiveHeightInequalities.Gate.InputExistsWith G → QuotHeight G → ProductFormulaWith G' (· = 1)
def CoverWithOf : Prop := ScaleLossLaws → ConclusionAtLifts → ∀ G G', EffectiveHeightInequalities.Lift G G' → EffectiveHeightInequalities.Gate.WeightSumWith G →
  EffectiveHeightInequalities.Gate.BaseExistsWith G → EffectiveHeightInequalities.Gate.FormDescendsWith G → ProductFormulaWith G (· = 1) →
  ProductFormulaWith G' fun _ => True
def ClassFormulaWithOf : Prop := ScaleLossLaws → ∀ G G', EffectiveHeightInequalities.Lift G G' → EffectiveHeightInequalities.Gate.ClassFamilyWith G →
  EffectiveHeightInequalities.Gate.ClassCoverWith G → EffectiveHeightInequalities.Gate.ClassCount G → (ProductFormulaWith G fun _ => True) → ClassFormulaWith G'
def ModelConstantChoice : Prop := ScaleLossLaws → ClassChoice → ∀ G G', EffectiveHeightInequalities.Lift G G' → EffectiveHeightInequalities.Gate.ModelFormsWith G →
  ClassFormulaWith G → ModelFrameBoundWith G'

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
