/- Reading edition
States the chain of propositions from gap principles to uniform bounds on power values,
superelliptic points, quintic square values and applications, and assembles them from the
supplied inputs.
-/

module
public import P.Consequences.D.DenseRelativeHeightReductions
public import P.Arithmetic.R.ReciprocalHeightBoundStatements
public import P.Arithmetic.R.RootNormalizationAndSplittingReduction
public import P.Consequences.U.UniformHyperellipticReductions
public import P.Consequences.S.SplitQuinticSquareSetReductions

@[expose] public section

namespace ArithmeticResults.UniformPowerValues
open NumberField Height Real Module Polynomial ArithmeticCore.ReciprocalDifferenceHeights ArithmeticResults.RelativeHeightBounds

def interpolationDegree (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def rootCountBound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (interpolationDegree k) + B e ((2 * k + 8) * (G (interpolationDegree k + e) * (1 + Λ) + e))

def superellipticCountBound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (rootCountBound G B (s - 2) e Λ + rootCountBound G B (s - 3) e Λ) + s

def quinticSquareBound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := rootCountBound G B 3 1 0 + 5

def BoundedHeightCount (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def IsPowerValueSet {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * rootDifferenceProduct4 ρ x

def SmallHeightPointExists (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic2 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), IsNormalizedRootConfiguration ρ →
    ∀ (c : L) (X : Finset L), IsPowerValueSet N ρ c X → G (interpolationDegree k) < X.card → ∃ x ∈ X,
      reciprocalDifferenceHeight ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (interpolationDegree k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def ParameterHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic2 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), IsNormalizedRootConfiguration ρ →
    ∀ (c : L) (X : Finset L), IsPowerValueSet N ρ c X → G (interpolationDegree k) < X.card → rootHeightSum2 ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (interpolationDegree k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def PowerValueCountBound (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, Hyperbolic2 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ → ∀ (c : L) (X : Finset L), IsPowerValueSet N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def SuperellipticPointBound (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, AdjustedHyperbolic N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (superellipticPoints2 N f).encard ≤ B N s (finrank ℚ F) Λ

def QuinticSquareValueBound (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def SquareApplicationsBound (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def GapPrincipleAt (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ → ∀ (x₀ : L) (X : Finset L), rootDifferenceProduct4 ρ x₀ ≠ 0 → (∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, reciprocalDifferenceHeight ρ x ≤ placeLogNormSum (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + rootHeightSum2 ρ + finrank ℚ L) / t + E

def HeightPlaceRealization : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def PairwiseHeightSumBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (prependZero ρ a - prependZero ρ b) + ∑ b, logHeight₁ (x₀ - prependZero ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - prependZero ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + rootHeightSum2 ρ + finrank ℚ L)

def GapPrincipleStatement : Prop := HeightPlaceRealization → PairwiseHeightSumBound →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), DenseRelativeHeightBound N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      GapPrincipleAt L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def SmallPointStatement : Prop := ReciprocalHeightComparison → NewPrimeLogBound → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], GapPrincipleAt L k (G (interpolationDegree k)) (2 * (k + 4) * (6 * k + 11))
    (G (interpolationDegree k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → SmallHeightPointExists G

def PowerCountStatement : Prop := ReciprocalHeightComparison → ∀ G : ℕ → ℕ, SmallHeightPointExists G →
  ParameterHeightBound G ∧ ∀ B, BoundedHeightCount B → PowerValueCountBound (rootCountBound G B)

def SuperellipticStatement : Prop := affineRootNormalization → reciprocalRootNormalization → ∀ G B, PowerValueCountBound (rootCountBound G B) →
  SuperellipticPointBound (superellipticCountBound G B)

def QuinticStatement : Prop := affineRootNormalization → ∀ G B, PowerValueCountBound (rootCountBound G B) → QuinticSquareValueBound (quinticSquareBound G B)

def ApplicationsStatement : Prop := ∀ B, QuinticSquareValueBound B → SquareApplicationsBound B

def BoundComputableStatement : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => superellipticCountBound G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem uniform_power_value_bounds (h₁ : HeightPlaceRealization) (h₂ : PairwiseHeightSumBound) (h₃ : GapPrincipleStatement) (h₄ : SmallPointStatement)
    (h₅ : PowerCountStatement) (h₆ : SuperellipticStatement) (h₇ : QuinticStatement) (h₈ : ApplicationsStatement)
    (config : ReciprocalHeightComparison) (meet : NewPrimeLogBound) (affine : affineRootNormalization) (drop : reciprocalRootNormalization)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : UnrestrictedDenseHeightBound G) (count : BoundedHeightCount B) :
    SmallHeightPointExists G ∧ ParameterHeightBound G ∧ SuperellipticPointBound (superellipticCountBound G B) ∧ QuinticSquareValueBound (quinticSquareBound G B) ∧
      SquareApplicationsBound (quinticSquareBound G B) := by
  have hGood : SmallHeightPointExists G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (interpolationDegree k) (by positivity) (le_of_eq (by unfold interpolationDegree; ring)) L trivial
  have twist := (h₅ config G hGood).2 B count
  exact ⟨hGood, (h₅ config G hGood).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem SuperellipticPointBound.square_value_bound {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : SuperellipticPointBound B) : SplitHyperellipticBound := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold AdjustedHyperbolic Hyperbolic2
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem applications_of_quintic_bound {B : ℕ} (q : QuinticSquareValueBound B) (h : SquareApplicationsBound B) :
    PolynomialGrowth3.SplitQuinticSquareValueBound ∧ PolynomialGrowth3.ShiftedProductSquareSetBound ∧ PolynomialGrowth3.BipartiteSquareSumBound ∧
      PolynomialGrowth3.PairwiseSquareSumBound ∧ PolynomialGrowth3.InjectiveSquareCubeDimensionBound ∧ PolynomialGrowth3.FiveIntegerCommonFactorGapBound :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end ArithmeticResults.UniformPowerValues
