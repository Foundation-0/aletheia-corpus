/- Reading edition
Defines the analytic and arithmetic input statements, such as kernel spanning bounds,
Remez inequalities, valency bounds, Wronskian integrality and isogeny factorisation, and
states that these inputs together imply the main result.
-/

import P.PureShimura.M.ModularFormUniformityStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.W
open Matrix Complex MvPolynomial MeasureTheory
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure Condition (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  exists_torsion_mul_eval_ne_zero : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  periodPoints2 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, IsBoundedAlgebraic B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def IsNondegenerate2 (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def siegelKernelSpanBound : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, IsBoundedAlgebraic B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, IsBoundedAlgebraic (ρ * (B + ρ)) (v j)}
def boundedIntegralityClosure : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), IntegralBoundedRelation X B k a b → ((∀ i, IntegralBoundedRelation X B' k' (b · i) c) → IntegralBoundedRelation X (B + k * B') (k * k') a c) ∧
    IntegralBoundedRelation X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ IntegralBoundedRelation X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, IsBoundedAlgebraic B' d → IntegralBoundedRelation X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, IntegralBoundedRelation X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def BoundedSeminormKernelGenerators : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → Condition X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, IsNondegenerate2 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    IsBoundedAlgebraic ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ IntegralBoundedRelation X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def isGaussValued (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgNumbers) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def IsMaximalFiber (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ AlgNumbers, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def codeBit_closed : Subfield ℂ := AlgNumbers ⊔ Subfield.closure (Set.range t)
def logDerivIntegral (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, isGaussValued t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def firstRadius {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ AlgNumbers) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def logDerivMatrixDet {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def remezPolynomialBound : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def boundedIntegralFromGaloisBound : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgNumbers k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, isGaussValued t O → a ∈ O) →
  IsMaximalFiber t 2 (Real.exp B) a → IntegralBoundedRelation (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def logDerivIntegralityExtends : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → logDerivIntegral t δ 1 (codeBit_closed t) ∧ ∀ (E : IntermediateField (codeBit_closed t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (codeBit_closed t) E → FiniteDimensional E E' → logDerivIntegral t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → logDerivIntegral t δ (ν * μ) E'.toSubfield
def logDerivValencyBound : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def zeroTubeVolumeBound : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def DerivationBound : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → firstRadius Q t f → IsMaximalFiber t L ((Q + L + 2) ^ c) (δ j f / f)
def algebraicTransitivity : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, firstRadius Q t (x i)) → firstRadius Q x f →
  firstRadius ((Q + 2) ^ c) t f

section
variable (D : Datum2)
abbrev domainComplexDimension : ℕ := complexDimension2 D.L D.y₀
def ExpansionTermIndex (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def directionalDeriv (v : Vec2 D.n ℂ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def directionalJetDet (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) (y : Vec2 D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => directionalDeriv D (β i) (s · j) y : Fin (domainComplexDimension D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ)
structure CoordinateRankEmbedding (Δ : ℕ) : Prop where
  pos : isIrreducibleDatum D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  coordForm : ∀ i, D.IsAutomorphicForm M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, NonzeroScalarProportional (z y) (z y') → ∃ γ ∈ D.level2 M, y' = act2 γ y
  theta_tangent_eq_zero_of_proportional : ∀ β, ExpansionTermIndex D β → ∀ y ∈ D.X, ∃ J, directionalJetDet D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.IsAutomorphicForm M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → Vec2 D.n ℝ → ℂ), 0 < M' → (∀ i, D.IsAutomorphicForm M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ domainComplexDimension D
  boundedCoannihilator : ∀ β J, ∀ ε > 0, ExpansionTermIndex D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ orbitSet (D.level2 M) K,
    ‖directionalJetDet D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (domainComplexDimension D + 1) + 1)
  exists_uniform_bound8 : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ orbitSet (D.level2 M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  modular_form_division_statement : ∀ k f g φ, D.IsAutomorphicForm M k f → D.IsAutomorphicForm M k g → D.IsHolomorphicAtIdentity φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def HolomorphicGrowth (Q : ℕ) (S : Set (Vec2 D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.IsAutomorphicForm M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def logBalancedWordCount (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := ExpansionTermIndex D β ∧ lam ≠ 0 ∧ ∃ S, HolomorphicGrowth D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, IsBoundedAlgebraic B (l * z y i)) ∧ ∀ J, IsBoundedAlgebraic B (l ^ (w * (domainComplexDimension D + 1) + 1) * (lam * directionalJetDet D β (fun x => z x ∘ J) y ^ w))
def GeneralPosition2 {κ : Type} (u : Vec2 D.n ℝ → κ → ℂ) (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (y : Vec2 D.n ℝ)
    (δ : Fin (domainComplexDimension D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ Siegel2.F.idealDefinedOver u AlgNumbers D.X ∧ D.X ⊆ Siegel2.F.pointClosureOver D.X u AlgNumbers y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = directionalDeriv D (β i) (fun x => u x j / u x k) y
def derivativeDeterminantBound (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic B d ∧
  ∃ (J : Fin (domainComplexDimension D) → Fin r) (j₀ : Fin r), ∀ y δ, GeneralPosition2 D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (domainComplexDimension D) → ℂ,
    (∀ a j, firstRadius Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => logDerivMatrixDet δ (f a)
end
def forAllCoordinateEmbeddings (P : ℕ → ∀ (D : Datum2) {r : ℕ}, ℕ → ℕ → (Vec2 D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : Datum2) r M w (z : Vec2 D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → CoordinateRankEmbedding D M w z Δ → P c D M w z Δ
def LinearRelationBound : Prop := forAllCoordinateEmbeddings fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : Vec2 D.n ℝ → Fin r' → ℂ) (h g : Vec2 D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → HolomorphicGrowth D M (k + k') S → (∀ i, D.IsAutomorphicForm M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.IsAutomorphicForm M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, HasBoundedRepresentative B (u y) ∧ (g y ≠ 0 → HasBoundedRepresentative B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, IsBoundedAlgebraic ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def existsGoodWronskianScalar : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => ∀ r' (u : Vec2 D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → ExpansionTermIndex D β →
  (Δ + 2) ^ c ≤ Q → HolomorphicGrowth D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.IsAutomorphicForm M (w * (w * (domainComplexDimension D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, HasBoundedRepresentative B (z y) ∧ HasBoundedRepresentative B (u y)) →
    ∃ lam, logBalancedWordCount D M w z β lam Q ((Δ + B + 2) ^ c)
def wronskianNonvanishingProjection : Prop := forAllCoordinateEmbeddings fun _ D r M _ z _ => ∀ β, ExpansionTermIndex D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (domainComplexDimension D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, NonzeroScalarProportional (A *ᵥ z x) (A *ᵥ z y) →
    directionalJetDet D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      NonzeroScalarProportional (A *ᵥ z x) p → x ∈ orbitSet (D.level2 M) K
def heightBound24 : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    IsBoundedAlgebraic ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ IntegralBoundedRelation D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (domainComplexDimension D + 1) + 1) (fun y => d * (lam * directionalJetDet D β s y ^ w)) s
def EstimateStatement (hCompact2 : Bool) : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => (hCompact2 → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ orbitSet (D.level2 M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B → derivativeDeterminantBound D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def analyticFiber : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, IsBoundedAlgebraic B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, IsBoundedAlgebraic ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def survives {κ : Type} (x : κ → ℂ) : Subfield ℂ := AlgNumbers ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def LocalPowers {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  Siegel2.F.idealDefinedOver (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgNumbers X ∧ ∀ y ∈ X,
    X ⊆ Siegel2.F.pointClosureOver X (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgNumbers y → ∃ E : IntermediateField (survives (b y)) ℂ,
      FiniteDimensional (survives (b y)) E ∧ IsGalois (survives (b y)) E ∧ Module.finrank (survives (b y)) E ∣ ν ∧ survives (a y) ≤ E.toSubfield
def RationalImageAndCanonicalHeightBound (S : Scheme2) : Prop := ∀ (D D' : Datum2) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  CoordinateRankEmbedding D M w z Δ → CoordinateRankEmbedding D' M' w' z' Δ → scaledOrbitSet D M w ((S.C D).θ M) z → scaledOrbitSet D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (killingMatrix2 D.L ℤ).det.natAbs * (killingMatrix2 D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.EquivariantBasisChanges D α →
    (∀ i k, (α i k).den ∣ N) → LocalPowers D'.X (fun y => z (reindexRat α y)) z' ν ∧ LocalPowers D'.X z' (fun y => z (reindexRat α y)) ν
def crossIntegralityBound : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam scaleFactor19
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(killingMatrix2 D.L ℤ).det| ≤ Δ → |(killingMatrix2 D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  CoordinateRankEmbedding D M w z Δ → CoordinateRankEmbedding D' M' w' z' Δ → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B → logBalancedWordCount D' M' w' z' β' scaleFactor19 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.EquivariantBasisChanges D α → (∀ i k, (α i k).den ∣ N) →
    LocalPowers D'.X (fun y => z (reindexRat α y)) z' ν → LocalPowers D'.X z' (fun y => z (reindexRat α y)) ν →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (reindexRat α y)) z'
def uniformDimensionWitnessBound : Prop := forAllCoordinateEmbeddings fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : Vec2 D.n ℝ → Fin n → ℂ) (b : Vec2 D.n ℝ → Fin n' → ℂ)
  (u : Vec2 D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → HolomorphicGrowth D M ((Δ + 2) ^ c) S → (∀ i, D.IsAutomorphicForm M k (a · i)) →
  (∀ i, D.IsAutomorphicForm M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.IsAutomorphicForm M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (domainComplexDimension D + 1) → _, IsNondegenerate2 D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, HasBoundedRepresentative B (a y) ∧ HasBoundedRepresentative B (b y) ∧ HasBoundedRepresentative B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ IsBoundedAlgebraic ((Δ + B + 2) ^ c) d ∧
    ExplicitAbc D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def embeddingFactorizationBound : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) (X : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → |(killingMatrix2 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Datum2, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.EquivariantBasisChanges D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, isIrreducibleDatum p.1 ∧ p.1.n = D.n ∧ AdmissibleExtension D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, ExponentVector p.1 p.2 t' t → HasCompatibleGaloisLift D' B (t' 0) l' →
      reindexRat l' y = y → SubFamily D' B y → ∃ l, HasCompatibleGaloisLift p.1 ((X + B + 2) ^ c) (t 0) l ∧ reindexRat l (reindexRat p.2 y) = reindexRat p.2 y ∧
        SubFamily p.1 ((X + B + 2) ^ c) (reindexRat p.2 y)) ∧ ∃ j, D'.IsHolomorphicAtIdentity j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoordinateRankEmbedding p.1 M w z Δ →
        (∀ i, D'.IsAutomorphicForm M (e * w) fun y => j y ^ w * z (reindexRat p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.IsAutomorphicForm M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p.2 y)
def boundedSectionSpan : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : Datum2) (X M : ℕ), D.n ≤ n → 2 ≤ domainComplexDimension D → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.IsAutomorphicForm M w f ↔ D.IsHolomorphicAtIdentity f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.IsAutomorphicForm M w (z · i)) → CoordinateRankEmbedding D M w z ((X + 2) ^ c)
def mainOfInputs (S : Scheme2) : Prop := (∀ D₀, ApproxStatement D₀ → isIrreducibleDatum D₀ → 2 ≤ domainComplexDimension D₀) → boundedSectionSpan → boundedHeightBasis S → RationalImageAndCanonicalHeightBound S → boundedIntegralityClosure → existsGoodWronskianScalar → heightBound24 → crossIntegralityBound → uniformDimensionWitnessBound →
  embeddingFactorizationBound → ModelProjectiveEmbeddingBounds S

end PureShimura2.W
