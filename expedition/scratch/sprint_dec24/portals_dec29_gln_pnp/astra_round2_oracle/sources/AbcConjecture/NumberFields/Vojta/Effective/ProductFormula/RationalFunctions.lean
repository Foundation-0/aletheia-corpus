module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open Fintype (card)
variable (G : ℕ → ℕ)

def CoverSize (g : ℕ) {γ ι ζ φ : Type} (𝒜 : Cover γ ι ζ φ) : Prop :=
  Bounded g 𝒜.D ∧ BoundedPoly g 𝒜.W ∧ (∀ f i, BoundedPoly g (𝒜.z f i)) ∧ ∀ f, BoundedPoly g (𝒜.β f)

def ConclusionAt {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalRoot c t ϑ 𝒜.W = 0 → (∀ f, evalRoot c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalRoot c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalRoot c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
      δ * J ≤ orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
      HasRelation e (r * J) fun l => t (.inl l)

def ProductFormulaWith (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.Etale I →
    𝒜.HasForms I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → CoverSize g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ConclusionAt 𝒜 I d e δ C r ρ

def FamilyRetractionWith : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → denBar p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  Family p K n den num e u τ γ κ k → Killable p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def StagesWith : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPoint den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * lp (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (JetTheory.Kb p),
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def MasterOWith : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPoint den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ lp (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (JetTheory.Kb p),
      Family p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def CalcOWideWith : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    lD F ≤ ρ * J → (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (lp (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → lp M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (JetTheory.Kb p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, bar p _ _ (X (u j, i))) ^ g j) s,
        ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def DescentStepWith : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (Jet K n ι)) (g : Jet K n ι) (h ℓ t w v : Fin d → Jet K n ι), g ∈ weightedDegreeLE p _ K 1 c →
  (∀ i, h i ∈ weightedDegreeLE p _ K 1 c ∧ ℓ i ∈ weightedDegreeLE p _ K 1 c ∧ t i ∈ weightedDegreeLE p _ K 1 c ∧ w i ∈ weightedDegreeLE p _ K 1 c ∧ v i ∈ weightedDegreeLE p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → Jet K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weightedDegreeLE p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * weightedDegreeLE p _ K 1 k

def ShortMultiplesOWith : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, lh (y i) ≤ Y) → L + Y + C * lD F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, lh (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lh (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * lD F ∧
      lh (t b) ≤ 2 * Real.log w ∧ lh (v b i) ≤ 2 * Real.log w

def SpecializeBoundWith : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), Bounded g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, lh (c j) ≤ L) →
    (∀ a, lh ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, lh (x l) ≤ L) → lh (evalAt c x f) ≤ G g * L

def SmallResidueWith : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ lh y ≤ lp m + G (finrank ℚ F) * lD F

def StagesAlgebraWith : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : Extended α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, Killable p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (Extended α β μ × Fin d) K,
      (∀ Q ∈ null (ι := Extended α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => uni p (fun _ : Extended α β μ × Fin d => n) K (l, q.2))
          (extendedRel (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, bar p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def MergeWith : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ), card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), lD F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lh (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lh (w f s i) ≤ ν) ∧
      (∀ f, lh (y f) ≤ ν' ∧ lh (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lh U ≤ N * J ∧ M ≠ 0 ∧
      lh M ≤ N * lD F ∧ lh μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + orderSum β a b ≤ lp (Algebra.norm ℤ U) + N * lD F

def SystemExistsWith : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : Cover γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → CoverSize g 𝒜 →
  ∃ den cof num, Bounded (G g) den ∧ Bounded (G g) cof ∧ (∀ l, Bounded (G g) (num l)) ∧ Presents 𝒜 A e den cof num

def InputExistsWith : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → Presents 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → CoverSize g 𝒜 → Bounded g den → Bounded g cof →
  (∀ l, Bounded g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (JetTheory.Kb p))
    (c : γ → WittVector p (JetTheory.Kb p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → Jet (JetTheory.Kb p) n σ) (R : Fin m → φ → Jet (JetTheory.Kb p) n ζ)
      (h : MvPolynomial σ (JetTheory.Kb p)), h ≠ 0 → h.totalDegree ≤ e → bar p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R i f ∈ weightedDegreeLE p _ _ 1 k ∧ 𝒜.Form p n c f (Q i) (R i f)) →
    ∀ (τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (Free.denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, Family p _ n (specialize c' den) (fun l => specialize c' (num l)) Free.coordinate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def CalcOWideWithOf : Prop := ∀ G G', Lift G G' → CalcOWith G → CalcOWideWith G'
def DescentStepWithOf : Prop := ∀ G G', Lift G G' → DescentStepWith G'
def StagesAlgebraWithOf : Prop := RationalSystemLocalFacts → ∀ G G', Lift G G' → DescentStepWith G → StagesAlgebraWith G'
def SpecializeBoundWithOf : Prop := ∀ G G', Lift G G' → SpecializeBoundWith G'
def LatticesWithOf : Prop := SharpDiscriminant.Core.IndependentOfNoShortDual → ∀ G G', Lift G G' →
  SmallResidueWith G' ∧ ShortMultiplesOWith G'
def StagesWithOf : Prop := Prescribed → ∀ G G', Jump 1 G G' → CalcOWideWith G → StagesAlgebraWith G →
  ShortMultiplesOWith G → SpecializeBoundWith G → StagesWith G'
def FamilyRetractionWithReduction : Prop := RationalSystemLocalFacts → ∀ G G', Lift G G' → FamilyRetractionWith G'
def MasterOWithOf : Prop := ∀ G G', Lift G G' → FamilyRetractionWith G → SpecializeBoundWith G → StagesWith G →
  MasterOWith G'
def MergeWithOf : Prop := Prescribed → CommonDenominator → ∀ G G', Lift G G' → SmallResidueWith G → MergeWith G'
def SystemExistsWithOf : Prop := ∀ G G', Lift G G' → SystemExistsWith G'
def InputExistsWithOf : Prop := RationalSystemLocalFacts → ∀ G G', Lift G G' → SpecializeBoundWith G → InputExistsWith G'
def BoundedAssemblyReduction : Prop := CommonDenominator → ∀ G G', Lift G G' → MasterOWith G → MergeWith G →
  SystemExistsWith G → InputExistsWith G → SpecializeBoundWith G → QuotHeight G → ProductFormulaWith G' (· = 1)

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
