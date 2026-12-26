/- Reading edition
Defines comparability of charts, base and full axiom structures for adic families with
covers, isogeny pullbacks and lifts, and states existence of uniform models away from
finitely many primes.
-/

import P.PureShimura.G.GlobalModelsWithTranslationControl
import P.PureShimura.L.LiftToLevelThreeMultiple

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {M : ℕ} (a : GaussianRayAgreement v C s M)
def RestrictsAlong {M' : ℕ} (a' : GaussianRayAgreement v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def paddedTensor (a' : GaussianRayAgreement v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := RestrictsAlong a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.On2 (RingHom.comp x η) y E → a'.On2 x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
structure BaseFamilyAxioms {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (GlobalChartModel C s K N)) (r m : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.On2 x y E
  cover : ∀ M y, M.Coprime p → inSomeLocalChart v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.On2 x y E
  exists_lift_over : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → IsBoundedIsogeny D D d α → y ∈ D.X → b.On2 x' (translateWitt α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.On2 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, ThetaRatioCoordinates a i f ∧ hasAnalyticSubringModel a i f ∧ ∀ g, Control v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.On2 x y E → g y = (∑ l, c l * x (h l) : v.V)
  arithmetic_action_preserves_curve : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' baseHom2, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp baseHom2 η = ξ ∧ RingHom.comp baseHom2 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, inSomeLocalChart v C y → ∃ a ∈ 𝓕, ∃ x E, a.On2 x y E
  hFrob3 : ∀ (e : ℕ) i y, 0 < e → LocalAlgebraicChart v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.On2 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  inner_frame_apply_eq_matrix_sum : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.On2 x y E → b.On2 x' y' E' →
    ∃ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.On2 x y E → b.On2 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.On2 x'' y E''
  hGlb : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.On2 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.On2 ξ y' E' ↔ g.On2 (v.V.subtype.comp (ξ.comp j)) y' E'
  exists_finite_valuation_conditions : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', ThetaRatioCoordinates a i f → ThetaRatioCoordinates b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (baseHom2 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = baseHom2 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = baseHom2
  sg : CellAssignment v C s 𝒜
  tg : HasBoxTagIndices 𝒜
  exists_avoiding_lift_maximal : hasCommonRefinementOfProportional 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.On2 x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, paddedTensor a a' h η
  level2 : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, RestrictsAlong a b j.toRingHom
  codeBit_zero_of_fixes_uniformizer : ∀ σ (σ' : v.V →+* v.V) M y₀ liftedPoint4 u₀, v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisCompatibleData σ y₀ liftedPoint4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, RestrictsAlong b c j.toRingHom ∧ RestrictsAlong a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.On2 x y E → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) (u₀ M) → ∃ E', b.On2 ((σ'.comp x).comp ι.toRingHom) y' E'
  contraction2 : unitPreservingTranslation 𝒜 r m c 𝔱
  up : DimensionUltraproduct 𝒜
  compat9 : overLiftsPoints 𝒜
variable (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R)
structure LiftSystemAxioms (c : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) : Prop where
  comp_zero_vec : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → constrainedValue a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), RestrictsAlong b c j.toRingHom →
    RestrictsAlong a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → IsBoundedIsogeny D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → isWeightTriangular (Φ a φ) → ∀ x y E, a.On2 x y E →
    ∃ γ ∈ D.level2 3, Frame2 v C (δ * queryKey γ.1) y ∧ FieldInequalityAt a a p φ (Φ a φ) (δ * queryKey γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.On2 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.On2 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ isWeightTriangular (Φ b φ')
  binomialMatrix : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : SquareMatrix s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (jets a (generated_app I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → IsBoundedIsogeny D D d α → a.On2 x (translateWitt α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_congruence_height_bound : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → isWeightTriangular (Φ a φ) → Nat.Coprime d p → IsBoundedIsogeny D D d β → a.On2 x (translateWitt β c) E →
    ∃ γ ∈ D.level2 3, ∃ β', IsBoundedIsogeny D D d β' ∧ δ * queryKey γ.1 * β = β' * δ ∧ FieldInequalityAt a a p φ (Φ a φ) (δ * queryKey γ.1) x (translateWitt β c)
  inr : InvarianceCondition v C s H 𝒜 Φ
structure FullFamilyAxioms {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (GlobalChartModel C s K N)) (r m : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (δ : SquareMatrix D.n ℚ) :
    Prop extends BaseFamilyAxioms v C s H 𝒜 𝒢 r m c 𝔱, LiftSystemAxioms v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.On2 x y E) ∧ ∀ φ, Lift a φ → constrainedValue a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ liftedPoint4 u₀, v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisCompatibleData σ y₀ liftedPoint4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.On2 x y E → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) (u₀ M) → ∃ E', b.On2 ((σ'.comp x).comp ι.toRingHom) y' E'
  existsBaseChange : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ On2 e g, LocalPowers a ι On2 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', ThetaRatioCoordinates b i' f' → EntrywiseCongrMod a b ι On2 g i' f'
def densityProperty {p : ℕ} (v : Place2 p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ isRulePieceValuation v
def existsUniformFamilyModel (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (densityProperty v → ∃ 𝒜 Φ, FullFamilyAxioms v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimura2.normProduct
