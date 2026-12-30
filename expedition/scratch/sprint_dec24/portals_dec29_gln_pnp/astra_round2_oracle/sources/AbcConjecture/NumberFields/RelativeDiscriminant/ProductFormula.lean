import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormulaAssembly
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded QuotHeight From)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def CalcPower : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * scaleLoss (G y) F ≤ J →
    CalcOne F ι κ n s k ((k + 2) ^ G y) J

def WidePower : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), scaleLoss (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), IsUnit (σ M) ∧ k < p ∧
      KillsAt p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def StagesPower : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    SystemPoint den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def MasterPower : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    SystemPoint den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
      Family p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def ProductPower (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.Etale I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, Satisfies I c → ImplicitAt 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveHeightInequalities.Gate.CoverSize g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ VojtaExplicitBounds.ConclusionAt 𝒜 I e (G g) δ C r ρ

def MonomialFormula : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : Model γ s Φ Unit) I (𝒞 : Classes Φ η ψ ζ) (n g Q : ℕ), Valid g 𝓜 I → 𝒞.Size g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, Satisfies I c → GenericSections 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * scaleLoss (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → Satisfies I c →
    Taylor.IsPoint 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.entry v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.entry v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * orderSum (𝒞.gain v u) f₀ f₁ → HasRelation (G g) (J / (Q + 1)) t

def CalculusBelow : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  Two.HoldsBelow (fun F _ _ ι κ _ _ => CalcOne F ι κ) (Two.slopeExp n) n b (Two.calculusFactor n b)

def CalcPowerOf : Prop := CalculusBelow → Leaf CalcPower
def FieldLeaves : Prop := Leaf VojtaExplicitBounds.ShortMultiplesWith ∧ Leaf VojtaExplicitBounds.StagesAlgebraWith ∧ Leaf VojtaExplicitBounds.MergeWith
def WidePowerOf : Prop := ScaleLossLaws → ∀ a G G', Step a G G' → CalcPower G → WidePower G'
def StagesPowerOf : Prop := ScaleLossLaws → CancelPlace → ∀ a G G', Step a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  WidePower G → VojtaExplicitBounds.StagesAlgebraWith G → VojtaExplicitBounds.ShortMultiplesWith G → EffectiveHeightInequalities.Gate.SpecializeBoundWith G → StagesPower a G'
def MasterPowerOf : Prop := ScaleLossLaws → ∀ a G G', Step a G G' → EffectiveHeightInequalities.Gate.FamilyRetractionWith G →
  EffectiveHeightInequalities.Gate.SpecializeBoundWith G → StagesPower a G → MasterPower a G'
def RationalPowerOf : Prop := ScaleLossLaws → BalancedDenominator → ∀ a G G', Step a G G' → MasterPower a G →
  VojtaExplicitBounds.MergeWith G → EffectiveHeightInequalities.Gate.SystemExistsWith G → InputImplicit G → EffectiveHeightInequalities.Gate.SpecializeBoundWith G → QuotHeight G →
  ProductPower a G' (· = 1)
def CoverPowerOf : Prop := ScaleLossLaws → VojtaExplicitBounds.ConclusionAtLifts → ∀ a G G', Step a G G' → EffectiveHeightInequalities.Gate.WeightSumWith G →
  EffectiveHeightInequalities.Gate.BaseExistsWith G → ImplicitDescends a G → ProductPower a G (· = 1) → ProductPower a G' fun _ => True
def MonomialFormulaOf : Prop := ScaleLossLaws → Types.LocalSizes → ∀ a G G', Step a G G' → MonomialFamily a G →
  MonomialCover G → (ProductPower a G fun _ => True) → MonomialFormula a G'

structure FormulaStages : Prop where
  calculus : CalcPowerOf
  field : FieldLeaves
  wide : WidePowerOf
  stages : StagesPowerOf
  master : MasterPowerOf
  rational : RationalPowerOf
  cover : CoverPowerOf
  formula : MonomialFormulaOf

variable {a} in
theorem monomialFormula_of (s : FormulaStages) (calculus : CalculusBelow) (loss : ScaleLossLaws) (cancel : CancelPlace)
    (denominator : BalancedDenominator) (lifts : VojtaExplicitBounds.ConclusionAtLifts) (sizes : Types.LocalSizes) (laws : PolyDominatingIterateLaws)
    (growth : PolyDominatingIterateGrowth) (height : Leaf QuotHeight) (special : Leaf EffectiveHeightInequalities.Gate.SpecializeBoundWith)
    (killable : Leaf EffectiveHeightInequalities.Gate.FamilyRetractionWith) (system : Leaf EffectiveHeightInequalities.Gate.SystemExistsWith) (input : Leaf InputImplicit)
    (weights : Leaf EffectiveHeightInequalities.Gate.WeightSumWith) (base : Leaf EffectiveHeightInequalities.Gate.BaseExistsWith) (cover : Leaf MonomialCover)
    (descends : ImplicitDescends a (level a 5)) (family : MonomialFamily a (level a 6)) :
    From (level a 7) (MonomialFormula a) := by
  have up : ∀ i, Step a (level a i) (level a (i + 1)) := fun _ => step_level laws (Nat.lt_succ_self _)
  have leaf : ∀ {P}, Leaf P → ∀ j, P (level a (j + 1)) := fun h j => h a _ _ (step_level laws j.succ_pos)
  have grow : ∀ b Q, level a 2 (b + Q) ≤ (Q + 2) ^ level a 2 b := fun b Q => by
    have := growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.stages loss cancel a _ _ (up 2) grow
    (s.wide loss a _ _ (up 1) (leaf (s.calculus calculus) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf special 1)
  have ra := s.rational loss denominator a _ _ (up 4) (s.master loss a _ _ (up 3) (leaf killable 2) (leaf special 2) st)
    (leaf s.field.2.2 3) (leaf system 3) (leaf input 3) (leaf special 3) (leaf height 3)
  exact fun _ h => s.formula loss sizes a _ _ (step_of_le laws h) family (leaf cover 5)
    (s.cover loss lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) descends ra)

end AbcNumberFields.Relative
