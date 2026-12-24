/- Reading edition
Defines conjugation data for analytic functions on the domain, rational automorphisms,
compact projections and special points, and states the axioms ensuring algebraic theta
models exist.
-/

import P.PureShimura.A.AutomorphicFormGrowthInputs
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5
open Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)

section
variable (D : Datum2)
abbrev ComplexFunction2 := Vec2 D.n ℝ → ℂ
def certificateBoxes (g : SquareMatrix D.n ℝ) (k : ℕ) (f : ComplexFunction2 D) : ComplexFunction2 D := fun y => f (g *ᵥ y) / D.idx5 (g.map ofReal) y ^ k
def directionalDerivative13 (k : ℕ) (x : Vec2 D.n ℝ) (f : ComplexFunction2 D) : ComplexFunction2 D := fun y =>
  deriv (fun t : ℝ => certificateBoxes D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def jets (k : ℕ) (w : List (Vec2 D.n ℂ)) (f : ComplexFunction2 D) : ComplexFunction2 D :=
  w.foldr (fun x f y => directionalDerivative13 D k (re ∘ x) f y + I * directionalDerivative13 D k (im ∘ x) f y) f
def isChartAnalyticAt (f : ComplexFunction2 D) (y : Vec2 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure HasBoundedDuplicationModel where
  σ : ℂ ≃+* ℂ
  y : Vec2 D.n ℝ
  y' : Vec2 D.n ℝ
  h : SquareMatrix D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.isAutomorphismMatrix D h ∧ s ≠ 0 ∧ D.bracket2 y' * h * (D.bracket2 y).map σ = h * (D.bracket2 y).map σ
def padicGL (g : SquareMatrix D.n ℚ) : Prop := D.EquivariantBasisChanges D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0) → g *ᵥ x = x
def TaggedMatrixRank (k : ℕ) (f : ComplexFunction2 D) : Prop := f ∈ D.polynomialGrowthFunctions ∧ ((fun γ (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ k f y) '' D.level2 3).Finite
def IsCompactFactorProjection (e : SquareMatrix D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def SubmoduleReindexing (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) (x : Vec2 D.n ℚ) : Prop := padicGL D α ∧ D.IsSpecialPoint y ∧ realMatrix α *ᵥ y = y ∧ x ∈ D.partner y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def hOneLe11 : Submonoid (SquareMatrix D.n ℚ) := Submonoid.closure {α | ∃ y x, SubmoduleReindexing D α y x}
variable {D}
def HasBoundedDuplicationModel.J (c : HasBoundedDuplicationModel D) (k : ℕ) (f f' : ComplexFunction2 D) : Prop := isChartAnalyticAt D f c.y ∧ isChartAnalyticAt D f' c.y' ∧ ∀ w : List (Vec2 D.n ℚ),
  c.σ (jets D k (w.map fun x => permutationTags (countable_algebraicClosure_rat x)) f c.y) = c.s ^ k * jets D k (w.map fun x => c.h *ᵥ permutationTags (countable_algebraicClosure_rat x)) f' c.y'
def HasBoundedDuplicationModel.IsComponentwiseRelated (c : HasBoundedDuplicationModel D) {κ : Type} (k : ℕ) (θ θ' : Vec2 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def ExpansionTermIndex (M k : ℕ) {r : ℕ} (θ : Vec2 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.IsAutomorphicForm M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.IsAutomorphicForm M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def hProd5 : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def On2 (P : ∀ {D : Datum2} (_ : ℕ) {r : ℕ}, (Vec2 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : Datum2) k r θ, ExpansionTermIndex (D := D) 3 k θ → @P D k r θ

def liftCondition2 : Prop := ∀ (D : Datum2) (c : HasBoundedDuplicationModel D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : HasBoundedDuplicationModel D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : HasBoundedDuplicationModel D, d.y = c.y' → ∃ e : HasBoundedDuplicationModel D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g → ∃ d : HasBoundedDuplicationModel D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, isChartAnalyticAt D f d.y' → d.J k (certificateBoxes D g k f) f
def IntertwinerEntryBound : Prop := ∀ (D : Datum2) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, ExpansionTermIndex (D := D) M (k * j) (r := r) θ
def AlgebraicIdempotentExists : Prop := ∀ D : Datum2, ∃ e, IsCompactFactorProjection D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g → g * e = e * g) ∧
  ∀ U, D.IsMinimalLie U D.y₀ → D.subspaceSlice U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ countable_algebraicClosure_rat x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def SpecialPointsAlgebraicAndDense : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ hOneLe11 D, (∀ g ∈ T, g⁻¹ ∈ T ∧ realMatrix g *ᵥ y = y) ∧
  IsPreconnected (closure (realMatrix '' (T : Set (SquareMatrix D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (realMatrix '' (T : Set (SquareMatrix D.n ℚ)))) ∧
  ∀ V < D.partner y, ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, SubmoduleReindexing D α y x ∧ realMatrix α ∈ O
def ModPSpanWitness : Prop := ∀ D : Datum2, ∃ H ≤ hOneLe11 D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, padicGL D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (realMatrix '' H)) ∧
  (∀ y, D.IsSpecialPoint y → ∀ V < D.partner y, ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, SubmoduleReindexing D α y x ∧ realMatrix α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | realMatrix g.1 ∈ O})
def CommutationCriterion : Prop := ∀ (D : Datum2), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.isAutomorphismMatrix D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def FinitelyGeneratedOfDegree2 : Prop := ∀ (D : Datum2) M, 0 < M → (D.level2 M).FG
def powerSumNonvanishing : Prop := ∀ n (γ : IntGL n) d, 0 < d → sameValueAt 3 γ.1 1 → castMap2 γ ∈ Algebra.adjoin ℚ {castMap2 γ ^ d}
def IsogenyImageLevelCompatibility : Prop := ∀ (D : Datum2) e (c : HasBoundedDuplicationModel D) (Γ : Subgroup (IntGL D.n)), IsCompactFactorProjection D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.level2 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.level2 3, ∃ β ∈ D.level2 3, e.map ofReal * EntrywiseAnalyticAt.domainActionMatrix D γ * c.h = e.map ofReal * c.h * EntrywiseAnalyticAt.domainActionMatrix D β) →
  ∃ a, padicGL D a ∧ (e * realMatrix a).map ofReal = e.map ofReal * c.h ∧ realMatrix a *ᵥ c.y = c.y'
def TaggedRankCharacterization : Prop := On2 fun {D} k {r} θ => ∀ j f, (TaggedMatrixRank D (k * j) f → ∀ g, padicGL D g → TaggedMatrixRank D (k * j) (certificateBoxes D (realMatrix g) (k * j) f)) ∧
  (TaggedMatrixRank D (k * j) f ↔ (∀ y ∈ D.X, isChartAnalyticAt D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.level2 3, Γ.relIndex (D.level2 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ D.level2 3,
    (γ ∈ Γ → ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ (k * j) f x = f x) ∧ (EntrywiseAnalyticAt.certificateBoxes D γ (k * j) f y = f y → γ ∈ Γ)
def LocalLogApproximationAndSeparation : Prop := On2 fun {D} k {_} θ => ∀ c : HasBoundedDuplicationModel D, (∀ j f, TaggedMatrixRank D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.IsComponentwiseRelated k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.IsComponentwiseRelated k θ θ'
def HyperbolicityFromHeightBounds : Prop := On2 fun {D} k {_} θ => ∀ e (c d : HasBoundedDuplicationModel D) θ', IsCompactFactorProjection D e → (∀ i j, c.σ (e i j) = e i j) → c.IsComponentwiseRelated k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.IsComponentwiseRelated k θ θ' → ∃ β ∈ D.level2 3, d.y = act2 β c.y ∧
    c.h * e.map ofReal = d.h * EntrywiseAnalyticAt.domainActionMatrix D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (EntrywiseAnalyticAt.certificateBoxes D β (k * j) f) f')
def AnalyticLiftStatement : Prop := On2 fun {D} k {_} θ => ∀ (c : HasBoundedDuplicationModel D) θ' (S : Set (Vec2 D.n ℝ)) (ι : Type) [Fintype ι] j (f : Vec2 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y' = x ∧ d.IsComponentwiseRelated k θ θ') → ContractibleSpace S → c.y' ∈ S → c.IsComponentwiseRelated k θ θ' →
  (∀ i, TaggedMatrixRank D (k * j) (f · i)) → ∃ f', c.IsComponentwiseRelated (k * j) f f' ∧ ∀ x ∈ S, ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y' = x ∧ d.IsComponentwiseRelated k θ θ' ∧ d.IsComponentwiseRelated (k * j) f f'
def LogDerivativeStatement : Prop := On2 fun {D} k {_} θ => ∀ p, D.IsSpecialPoint p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : Vec2 D.n ℝ → ι → ℂ)
  (𝒢 : Set (SquareMatrix D.n ℚ)), (∀ i, TaggedMatrixRank D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, padicGL D g ∧ realMatrix g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.IsSpecialPoint q) →
  ∀ᶠ σ in hProd5, ∃ (c : HasBoundedDuplicationModel D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.IsComponentwiseRelated k θ θ' ∧ c.IsComponentwiseRelated (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : HasBoundedDuplicationModel D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.IsComponentwiseRelated k θ θ' ∧ d.IsComponentwiseRelated (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (certificateBoxes D (realMatrix g) (k * j) (f · i)) (certificateBoxes D (realMatrix g) (k * j) (f' · i))
def shiftedVertexProduct (D : Datum2) (c : Vec2 D.n ℝ) (r : ℝ) : Set (Vec2 D.n ℝ) := {y ∈ D.X | ((D.twistedKillingForm c)⁻¹ * D.twistedKillingForm y).trace < r}
def TraceBallsContractibleAndCovering : Prop := ∀ (D : Datum2), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (shiftedVertexProduct D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (shiftedVertexProduct D c r ∩ shiftedVertexProduct D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ shiftedVertexProduct D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (SquareMatrix D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, padicGL D a ∧ realMatrix a *ᵥ c ∈ shiftedVertexProduct D c r₀) ∧
      ∀ r ≥ r₀, shiftedVertexProduct D c (l * r) ⊆ ⋃ a ∈ 𝒜, (realMatrix a).mulVec '' shiftedVertexProduct D c r
def ResiduePowerLifting : Prop := On2 fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → ExpansionTermIndex (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (Vec2 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.IsSpecialPoint q) → ∀ᶠ σ in hProd5, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.IsComponentwiseRelated (k * j) η fun y => A *ᵥ η y
def ApproximatingTranslateExists : Prop := ∀ z : ℂ, (∀ᶠ σ in hProd5, σ z = z) → IsAlgebraic ℚ z
def HasBoundedAnnihilatingPolynomial {D : Datum2} {r : ℕ} (θ : Vec2 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.IsSpecialPoint y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def ExpansionExists : Prop := ∀ (D : Datum2) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, ExpansionTermIndex (D := D) M (k * j) (r := r) θ ∧ HasBoundedAnnihilatingPolynomial θ
def BoundedFieldOfDefinition : Prop := On2 fun {D} k {_} θ => HasBoundedAnnihilatingPolynomial θ → ∀ N j r' η, 0 < N → 3 ∣ N → ExpansionTermIndex (D := D) N (k * j) (r := r') η → HasBoundedAnnihilatingPolynomial η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : HasBoundedDuplicationModel D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.IsComponentwiseRelated k θ θ ∧
    ∀ γ ∈ D.level2 3, ∀ i, c.J (k * j) (EntrywiseAnalyticAt.certificateBoxes D γ (k * j) (η · i)) (t • EntrywiseAnalyticAt.certificateBoxes D γ (k * j) (η · i))
structure AuxiliaryBounds (D : Datum2) (e : SquareMatrix D.n ℝ) (ν : ℕ → SquareMatrix D.n ℚ → SquareMatrix D.n ℚ) : Prop where
  mem : ∀ N g, padicGL D g → padicGL D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.level2 N, ν N' g = castMap2 β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → padicGL D g → padicGL D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.level2 N, ν N (g * g') = castMap2 β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.level2 3, (∃ β ∈ D.level2 3, ν N (castMap2 γ) = castMap2 β) ∧
    ∃ β ∈ D.level2 3, ∃ β' ∈ D.level2 N, ν N (castMap2 β) = castMap2 (β' * γ)
  shiftOverlap : ∀ δ, ∀ p ∈ D.X, padicGL D δ → realMatrix δ *ᵥ p = p → ∃ δ' h, padicGL D δ' ∧ N.isAutomorphismMatrix D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * realMatrix δ').map ofReal * h = h * (e * realMatrix δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.level2 3, ∃ β ∈ D.level2 N,
      ν N δ = castMap2 (β * κ) * δ' * castMap2 κ⁻¹
def ProjectiveHeightLaws : Prop := On2 fun {D} k {_} θ => ∀ e (c : HasBoundedDuplicationModel D), IsCompactFactorProjection D e → (∀ i j, c.σ (e i j) = e i j) → c.IsComponentwiseRelated k θ θ →
  (∀ y ∈ D.X, (∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y = y ∧ d.IsComponentwiseRelated k θ θ) ∧ ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y' = y ∧ d.IsComponentwiseRelated k θ θ) →
  ∃ ν, AuxiliaryBounds D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → padicGL D g → TaggedMatrixRank D (k * j) f → D.IsAutomorphicForm N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (certificateBoxes D (realMatrix g) (k * j) f) (certificateBoxes D (realMatrix (ν N g)) (k * j) f')
def extendLie : Prop := ∀ (D : Datum2) e, IsCompactFactorProjection D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → AuxiliaryBounds D e ν →
  (∀ γ ∈ D.level2 3, ∃ β ∈ D.level2 (N₀ * M), ν (N₀ * M) (castMap2 γ) = castMap2 (β * γ)) → ∃ u : ℕ → SquareMatrix D.n ℤ, sameValueAt M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, sameValueAt N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : SquareMatrix D.n ℤ, sameValueAt N (v * u N) 1) ∧
      ∀ γ ∈ D.level2 3, ∀ β : IntGL D.n, 3 ∣ N → ν N (castMap2 γ) = castMap2 β → sameValueAt N (u N * γ.1) (β.1 * u N)
def AxiomsImplyStructureExists : Prop := F.CanonicalHeights2 → F.hTwoLeC → PrimeFiltrationFamily → liftCondition2 → AlgebraicIdempotentExists → TaggedRankCharacterization → HyperbolicityFromHeightBounds → AnalyticLiftStatement → TraceBallsContractibleAndCovering → ExpansionExists → BoundedFieldOfDefinition → ProjectiveHeightLaws → extendLie →
  ∀ D : Datum2, Nonempty D.ThetaFamilyData

end PureShimura2.scaleFactor5
