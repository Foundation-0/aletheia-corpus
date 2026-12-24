/- Reading edition
Defines integrality with bounded conjugates, bounded denominators, irreducible Lie data,
rational embeddings and several auxiliary analytic and algebraic propositions used for
height bounds in the unlikely intersection argument.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.W
open Matrix Complex
open Siegel2 (NonzeroScalarProportional)

def IsBoundedAlgebraic (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def IntegralBoundedRelation {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def reindexRat {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : Vec2 n ℝ) : Vec2 m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def hasBoundedDenominator {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def AdmissibleExtension (D₀ D : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := hasBoundedDenominator N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, reindexRat ι y ∈ D.X) ∧ |(killingMatrix2 D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : SquareMatrix D.n ℚ) (x : Vec2 D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def realSquareMatrix {m : ℕ} (A : SquareMatrix m ℚ) : SquareMatrix m ℝ := A.map (Rat.cast : ℚ → ℝ)
def boundedIntegralGeneratorData (D : Datum2) : Set (SquareMatrix D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : Datum2) (m : ℕ) (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ) (z : SquareMatrix m ℝ) (t : Fin 2 → SquareMatrix D.n ℚ)
    (e : Fin 2 → SquareMatrix m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * realSquareMatrix ψ + realSquareMatrix ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ ∃ ω ∈ boundedIntegralGeneratorData D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ boundedIntegralGeneratorData D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.EquivariantBasisChanges D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, reindexRat (t i) y = y → ((2 : ℝ) • ∑ k, y k • realSquareMatrix (ρ k) + z) ^ 2 * realSquareMatrix (e i) = -realSquareMatrix (e i) ∧
    ∀ v, realSquareMatrix (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (realSquareMatrix ψ * ((2 : ℝ) • ∑ k, y k • realSquareMatrix (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, reindexRat (t i) y = y → ∀ v ∈ D.pp y, reindexRat (t i) v = v →
    ((∑ k, v k • realSquareMatrix (ρ k)) ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, reindexRat (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0
def hasBoundedRepresentationData (D : Datum2) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def isIrreducibleDatum (D : Datum2) : Prop := D.y₀ ≠ 0 ∧ ∀ U : RationalSubspace D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def positiveRepresentationTraceBounds : Prop := ∀ D : Datum2, isIrreducibleDatum D → ∃ D₀ ι X, isIrreducibleDatum D₀ ∧ AdmissibleExtension D D₀ ι 1 X ∧ hasBoundedRepresentationData D₀
def IsReduced2 (D : Datum2) (Z : ℕ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a))
def ApproxStatement (D₀ : Datum2) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ∀ Z y, IsReduced2 D Z y →
  ∃ α N, D.EquivariantBasisChanges D α ∧ hasBoundedDenominator N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((reindexRat α (reindexRat ι D₀.y₀) - y) ⬝ᵥ D.twistedKillingForm y *ᵥ (reindexRat α (reindexRat ι D₀.y₀) - y)) ≤ 1
def GaussianRayAgreement (D : Datum2) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (Ξ : Finset (Vec2 D.n ℝ)) (B : ℝ)
    (s : Vec2 D.n ℝ → Fin (complexDimension2 D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (complexDimension2 D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ IsBoundedAlgebraic B d ∧ ∀ i, IntegralBoundedRelation D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, IsBoundedAlgebraic B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def ExplicitAbc {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, IntegralBoundedRelation X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, IntegralBoundedRelation X B w (fun y => d * b y i ^ w') a
def scaledOrbitSet (D : Datum2) (M w : ℕ) {κ κ' : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (z : Vec2 D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.IsAutomorphicForm M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def ModelProjectiveEmbeddingBounds (S : Scheme2) : Prop := ∀ D₀, isIrreducibleDatum D₀ → hasBoundedRepresentationData D₀ → ApproxStatement D₀ → ∀ n, ∃ (c : ℕ) (r : Datum2 → ℕ → ℕ)
  (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ scaledOrbitSet D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (reindexRat α y)) (z D' M')
abbrev MultiIndex2 (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def wellConditionedMonomialSampling : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : MultiIndex2 e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : MultiIndex2 e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : MultiIndex2 e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def IsHolomorphicCover {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def LocalLogApproximationAndSeparation : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  IsHolomorphicCover ρ α f → IsHolomorphicCover ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def logDerivFinrankIntegral : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def threeProjectionNormBound : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end PureShimura2.W
