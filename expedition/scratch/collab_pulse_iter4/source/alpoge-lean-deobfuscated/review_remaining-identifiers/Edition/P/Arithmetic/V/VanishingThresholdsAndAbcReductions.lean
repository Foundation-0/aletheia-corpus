/- Reading edition
Defines thresholds and reduction statements connecting lattice comparisons, rule
inequalities, coordinate vanishing, and effective abc, then combines the assumed
reductions to obtain uniform integer vanishing.
-/

import P.Arithmetic.I.InfiniteDepthLatticeModel
import P.Arithmetic.I.IntegerVanishingAndConstraintSpaces
import P.Arithmetic.C.ComputableBoundsFromUniformExposure

namespace ArithmeticCore.E
open HeightElimination
def importedAuxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def importedConstantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def importedConstantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple2.importedConstantSizeC k) + 1) * ConstantTuple2.importedConstantSizeC k
def constantH2 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def importedDerivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH2 (importedConstantC (importedConstantM D P))
end ArithmeticCore.E

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MvPolynomial HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

structure AdmissibleCoordinates (T : RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (integerLogHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  sum_product_of_injective_placement : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * integerLogHeight (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def scaledCongruence {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def ruleSystemPrimeCriterion (T : RuleSystem) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleCoordinates T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.rulesInequality p N y' fun v l =>
          integerLogHeight (y v l) / J
def uniformRulePrimeCriterion (F : ℕ → ℕ) : Prop := ∀ T : RuleSystem, T.WellFormed → (∀ l, T.τ l ≤ 1) →
    ruleSystemPrimeCriterion T (F T.k) (F T.k)

def uniformDimensionComparison (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : InfiniteDepthScaling, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
      (E : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.stageRelativeDimension s ζ E σ ∧ ∀ x x' : LatticeExpression (Constraint ι V),
          x.everyAtom (Constraint.withinBounds k) → x'.everyAtom (Constraint.withinBounds k) →
        CoordinateModels.AuxiliaryEstimate.atomCount x + CoordinateModels.AuxiliaryEstimate.atomCount x' ≤ k →
        |ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y x) (G.evalConstraintExpr s ζ E σ y x') -
            G.stageRelativeDimension s ζ E σ * relativeDimensionGain p dep (s.N * σ) y x x'| ≤
          1 / k * G.stageRelativeDimension s ζ E σ

def computableMonotoneComparison : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ uniformDimensionComparison F

def approximateRuleInequalities (T : RuleSystem) (len : LatticeExpression (Constraint T.ι T.V) →
    LatticeExpression (Constraint T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def rulePrimeRealization (T : RuleSystem) (s : InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleCoordinates T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W :
        PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W T.n) (σ : ℝ)
      (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧
          CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
      PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        approximateRuleInequalities T (fun x x' => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' x)
            (G.evalConstraintExpr s ζ E σ y' x')) (fun v l => integerLogHeight (y v l) / J) (1 / m)
def uniformRulePrimeRealization (F : ℕ → ℕ) : Prop := ∀ (T : RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), T.WellFormed →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → rulePrimeRealization T s m (F m) J
def comparisonToRuleCriterion : Prop := ∀ D P : ℕ → ℕ, uniformDimensionComparison D → uniformRulePrimeRealization P →
    uniformRulePrimeCriterion (importedConstantM D P)

def coordinateVanishingCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (w j f) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (integerLogHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, SmallHeight k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, scaledCongruence q ((p : ℤ) ^ n) y e z → ConstantTuple2.wittVanishingCondition n s k p z ρ (fun j f => X (pl j f)) g τ γ
def uniformCoordinateVanishing (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → coordinateVanishingCriterion ι κ φ n s k (F k) (F k)
def computableIntegerVanishing : Prop := ∃ F : ℕ → ℕ, Computable F ∧ uniformIntegerVanishing F
def ruleToCoordinateVanishing : Prop := ∀ F : ℕ → ℕ, uniformRulePrimeCriterion F → uniformCoordinateVanishing (importedConstantC F)
def PositivelyHomogeneous : Prop := ∀ F : ℕ → ℕ, uniformCoordinateVanishing F → uniformIntegerVanishing (constantH2 F)
def NaturalInequalityReduction : Prop := ∀ n A : ℕ, StatementData.FieldInequalityAt 1 (1 / (n + 1)) A →
    StatementData.AbcInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)

theorem integer_vanishing_of_reductions {D P : ℕ → ℕ} (hD : uniformDimensionComparison D) (hP :
    uniformRulePrimeRealization P) (h₁ : comparisonToRuleCriterion) (h₂ : ruleToCoordinateVanishing) (h₃ :
    PositivelyHomogeneous) :
    uniformIntegerVanishing (importedDerivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def vanishingToEffectiveUniformAbc : Prop := ∀ (fieldSizeBound : ℕ → ℕ) (cF : ℕ → ℕ →
    ℕ), Computable fieldSizeBound → Computable₂ cF → numberFieldVanishingReduction fieldSizeBound →
    IntegralTupleConstruction cF →
  nullMembershipStatement → HeightBoundReduction → ComputableAuxiliaryCertificates → computableIntegerVanishing →
      StatementData.EffectiveUniformAbc
def uniformToEffectiveAbc : Prop := StatementData.EffectiveUniformAbc → StatementData.EffectiveAbc
def vanishingThresholdComputability : Prop := Computable importedAuxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D →
    Computable P → Computable (importedDerivativeConstant D P)
theorem weak_effective_of_effective_uniform (h : StatementData.EffectiveUniformAbc) : StatementData.WeakEffectiveUniformAbc :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end ArithmeticCore.E
