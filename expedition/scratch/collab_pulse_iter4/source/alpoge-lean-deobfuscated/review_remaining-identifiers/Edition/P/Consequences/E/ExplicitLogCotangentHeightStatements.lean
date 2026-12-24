/- Reading edition
Formulates a height bound outside infinite subgroup translates and reductions involving
compatible chart equations, differential relations, arithmetic specialization and bounded
polynomial identities.
-/

module
public import P.Consequences.C.CoefficientHeightAndCosetAlternative
public import P.Consequences.P.ProductCompatibilityBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

def chartLogDifferential {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def ProductCompatibility.CompatibleChartEquations (S : ProductCompatibility) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.InChart2 o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.value2 a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        chartLogDifferential (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def BoundedDifferentialSpecialization : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (points10 : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : ArithmeticCore.V.RationalPoint2 K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, AlgOfSize2 m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      Specialises2 W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range points10) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => points10 t) ∧
      SpecializesPolynomialRelations E points10 x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = points10 l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, AlgOfSize2 (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def LocalIntegralityHeightBound : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, AlgOfSize2 g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, Bounded2 g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = chartLogDifferential (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises2 W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, IntegralAtFinitePlace Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def InfiniteStabilizerOfDerivation : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → ∀ D ≠ 0, PreservesFormImage (fun D : Derivation S.E K K => S.logDerivative D P) D → Infinite (S.specialisationStabilizer P)

def CosetOrHeightBound2 : Prop :=
  ∀ (S : ProductCompatibility) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), Homogeneous2 σ → S.CompatibleChartEquations σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.RationalPoint2 S.E), P.Has2 (fun l => algebraMap S.k S.E (z l)) → P.On2 σ →
      (∃ H : AddSubgroup (S.G.RationalPoint2 S.E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ) ∨
        logHeight z ≤ G g * (S.ω.boundaryCount2 z + ∑ i, coeffHeight2 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight2 (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def BoundedHomogeneousNullstellensatz : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        coeffHeight2 (a i) ≤ G g * (∑ j, coeffHeight2 (f j) + finrank ℚ F)

def AdditionLawIdentities : Prop :=
  ∀ (S : ProductCompatibility) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    Homogeneous2 σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.RationalPoint2 S.E, P.Has2 y) →
    (∀ (P Q : S.G.RationalPoint2 S.E) x y, P.On2 σ → Q.On2 σ → P.Has2 x → Q.Has2 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).Has2 fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.CompatibleChartEquations σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        coeffHeight2 (c i b l) ≤ G g * (∑ i, coeffHeight2 (σ i) + ∑ j, ∑ l, coeffHeight2 (law j l) + finrank ℚ S.k)

def BoundedAlgebraicityStatement : Prop := ∀ G G', Good G → QuantitativeInputs G → BoundedGenericLift G G' → BoundedDifferentialSpecialization G G'
def LocalHeightBoundStatement : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → LocalIntegralityHeightBound G'
def DifferentialRelationsStatement : Prop := StableDerivationsAndConstants → FormCombinationDescent → DifferencesInStabilizerOfSteps → InfiniteStabilizerOfDerivation
def SpecializationStatement : Prop := InfiniteStabilizerOfDerivation → ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' → QuantitativeInputs G →
  BoundedDifferentialSpecialization G G' → LocalIntegralityHeightBound G → CosetOrHeightBound2 G''
def ExtendedEquationsStatement : Prop := ∀ G, CosetOrHeightBound2 G → importedCosetsUniform G (growthValue G)
def CoefficientHeightEstimate : Prop := ∀ G G', IteratedLift 1 G G' → BoundedHomogeneousNullstellensatz G'
def ChartCompatibilityOfDifferenceLaw : Prop := ∀ G G', IteratedLift 1 G G' → BoundedHomogeneousNullstellensatz G → AdditionLawIdentities G'

end ArithmeticResults.LogCotangent2
