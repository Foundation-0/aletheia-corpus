/- Reading edition
Combines prime selection, algebraic size estimates and descent through regular systems to
obtain a collection of effective height bounds using seven growth jumps.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Vojta.P.PeriodRepresentationReductionChain
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open StatementData NumberField Height MvPolynomial Module
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def EffectivePrimeSelectionBound (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → NumberFieldPrimeSelectionBound d ι κ n s k (G k) (G k)

def ImportedModelSize (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ImportedModel γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded2 g 𝓜.dl ∧ UnivariateCoefficientBound g 𝓜.W ∧
    (∀ f, UnivariateCoefficientBound g (𝓜.el f)) ∧ ∀ β, Bounded2 g (𝓜.P β)

def ImportedModelRelationBound (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            HasBoundedRelation e (r * J) t

structure SumProductState (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] SumProductState.fintype

def SumProductState.Size2 {σ : Type} (S : SumProductState σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded2 g (S.H j)) ∧ ∀ i, Bounded2 g (S.R i)

def SumProductState.FieldInequalityAt {σ F : Type} [Fintype σ] [Field F] (S : SumProductState σ) (c : S.γ → F) (t : σ → F) : Prop :=
  IsRegularSystemAt S.U S.H c ∧ IsRegularSystemAt S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def SumProductState.restrictedCoordinates {σ F : Type} (S : SumProductState σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def IsExceptionalPoint (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, tangentLogMinor x v (a w) ≠ 0) ∧ (∀ w, tangentLogMinor x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b

def RegularStateDescentAlternatives (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : SumProductState σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), IsTangentData ρ x v → S.FieldInequalityAt c (x ∘ .inl) → IsExceptionalPoint g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional2 (G g) (x ∘ .inl) ∨ Exceptional2 (G g) (S.restrictedCoordinates c (x ∘ .inl)) ∨
          HasBoundedRelation (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def RegularStateReduction (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : SumProductState σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size2 g → S.FieldInequalityAt c t →
  (Exceptional2 g (S.restrictedCoordinates c t) → ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (HasBoundedRelation g r fun i : S.T => t i) → ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def TangentExceptionalBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), IsTangentData ρ x v → IsExceptionalPoint g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional2 (G g) (x ∘ .inl)

def QuotientHeightBound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize2 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def TangentUniquenessAndQuotientBounds (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded2 g (ρ i)) → IsTangentData ρ x v → (∀ v', IsTangentData ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize2 (G g) x (v s l)) ∧
      ∀ I, QuotOfSize2 (G g) x (tangentLogMinor x v I)

def growthValue (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def EffectiveHeightBounds2 (G : ℕ → ℕ) : Prop := TangentMinorHeightBound G (growthValue G) ∧ HeightFunctions.EliminationBound G (growthValue G) ∧ TupleHeightConductorBound G (growthValue G) ∧
  AbcRadicalBound G G ∧ HomogeneousHypersurfaceHeightBound G (growthValue G) ∧ PeriodHeightTruncatedCountBound G (growthValue G)

def importedBaseBound (B importedBlockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (importedBlockSize j) + 1) * (importedBlockSize j + 1)

def importedVojtaBound (B importedBlockSize : ℕ → ℕ) : ℕ → ℕ := jump2^[7] (importedBaseBound B importedBlockSize)

def PrimeSelectionGrowthOfVanishing : Prop := ∀ B importedBlockSize : ℕ → ℕ, uniformIntegerVanishing B → numberFieldVanishingReduction importedBlockSize →
  Good (importedBaseBound B importedBlockSize) ∧ EffectivePrimeSelectionBound (importedBaseBound B importedBlockSize)
def QuotientHeightBoundOfLift : Prop := ∀ G G', Lift G G' → QuotientHeightBound G'
def TangentBoundsOfLift : Prop := ∀ G G', Lift G G' → TangentUniquenessAndQuotientBounds G'
def StateReductionOfLift : Prop := ∀ G G', Lift G G' → RegularStateReduction G'
def SizeBoundsOfThreeJumps : Prop := ∀ G G', IteratedLift 3 G G' → Size2.BoxEstimates G'
def ModelRelationOfPrimeSelection : Prop := ∀ G G', IteratedLift 3 G G' → EffectivePrimeSelectionBound G → ImportedModelRelationBound G'
def DescentAlternativesOfModelRelation : Prop := ∀ G G', IteratedLift 1 G G' → HoldsAbove G Size2.BoxEstimates → HoldsAbove G ImportedModelRelationBound → RegularStateDescentAlternatives G'
def TangentExceptionOfStateDescent : Prop := ∀ G G', IteratedLift 2 G G' → RegularStateReduction G → RegularStateDescentAlternatives G → TangentExceptionalBound G'
def HeightBoundsOfTangentException : Prop := ∀ G G', IteratedLift 1 G G' → HoldsAbove G Size2.BoxEstimates → HoldsAbove G TangentExceptionalBound → EffectiveHeightBounds2 G'

theorem assemble_effective_height_bounds (additionLawsExistIff : GrowthClosureProperties) (base : PrimeSelectionGrowthOfVanishing) (next : StateReductionOfLift) (size : SizeBoundsOfThreeJumps) (gate : ModelRelationOfPrimeSelection)
    (step : DescentAlternativesOfModelRelation) (sectionFamily_exists : TangentExceptionOfStateDescent) (effective_height_results : HeightBoundsOfTangentException) {B importedBlockSize : ℕ → ℕ}
    (hBase47 : uniformIntegerVanishing B) (pass : numberFieldVanishingReduction importedBlockSize) : EffectiveHeightBounds2 (importedVojtaBound B importedBlockSize) := by
  obtain ⟨h₀, hc⟩ := base B importedBlockSize hBase47 pass
  unfold importedVojtaBound
  generalize importedBaseBound B importedBlockSize = G at h₀ hc
  have up : ∀ i j, IteratedLift i G (jump2^[i + j] G) := (additionLawsExistIff _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Good (jump2^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (additionLawsExistIff _ ih).2.2.1
  have mid : ∀ i j, IteratedLift j (jump2^[i] G) (jump2^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : RegularStateDescentAlternatives (jump2^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : RegularStateReduction (jump2^[4] G) := next _ _ ((additionLawsExistIff _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact effective_height_results _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => sectionFamily_exists _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def EffectiveHeightComputability : Prop := GrowthAmplificationComputable → ∀ B importedBlockSize : ℕ → ℕ, Computable B → Computable importedBlockSize →
  EffectiveHeightBounds2 (importedVojtaBound B importedBlockSize) → Computable (importedVojtaBound B importedBlockSize) ∧ HeightFunctions.IsEffective

def UniformPairHeightOfEffectiveBound : Prop := ∀ e C, PeriodHeightTruncatedCountBound e C → UniformModelPairHeightConjecture
def GeneralizedAbcOfEffectiveBound : Prop := ∀ e K, AbcRadicalBound e K → GeneralizedAbcConjecture

end ArithmeticCore.V.Vojta
