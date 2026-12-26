/- Reading edition
Defines global integral chart models over a number field with N inverted, their finiteness
and Galois compatibility, and a statement asserting such models reduce compatibly to
p-adically complete charts.
-/

import P.PureShimura.C.ChartMeetAndFiniteEtaleExtensions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix MvPolynomial NumberField

variable {D : Datum2} (C : D.ThetaFamilyData) (s : GradedPairingData) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure GlobalChartModel where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  intervalProjection2 : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → Vec2 s.N R
  hgIntegrable : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  hsCompat : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  ratIndicator : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  On2 : (R →+* ℂ) → Vec2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, On2 x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, On2 x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', On2 x y' E' ↔
    ∃ γ ∈ D.level2 3, y' = act2 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  analyticOnNhd_of_differentiableOn : ∀ x y E w, On2 x y E → D.LocalModelGrowth w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), On2 (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] GlobalChartModel.ring
variable {K N}
structure FiniteIntegralCover (𝒢 : Set (GlobalChartModel C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.On2 x y E
  cast_val_of_dvd : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : Place2 p) y, inSomeLocalChart v C y → ∃ g ∈ 𝒢, ∃ x E, g.On2 x y E ∧ ∀ r, x r ∈ v.V
  is_galois_of_algebraic_alg_closed : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : SquareMatrix s.N ℂ), (∀ a ∈ K, σ a = a) → IsBoundedIsogeny D D d α →
    C.GaloisCompatibleData σ y y' u → C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y') u' → IsRationallyIntertwined u u' α β → g.On2 x y E → g'.On2 x' (translateWitt α y) E' →
    g.On2 (σ.toRingHom.comp x) y' F → g'.On2 (σ.toRingHom.comp x') (translateWitt β y') F' → E' * ratMatrixToComplex α = c * E → F' * ratMatrixToComplex β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : Place2 p), ∀ d ∈ coprimeLevelSet D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : SquareMatrix s.N ℂ),
    IsBoundedIsogeny D D d α → g.On2 x y E → g'.On2 x' (translateWitt α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * ratMatrixToComplex α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : Place2 p) {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
structure AdicReductionOfGlobalCharts (𝒢 : Set (GlobalChartModel C s K N)) (δ : SquareMatrix D.n ℚ) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
    (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R) : Prop extends ChartMeetExtensionData v C s H δ 𝒜 Φ where
  hGlb : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.On2 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.On2 ξ y' E' ↔ g.On2 (v.V.subtype.comp (ξ.comp j)) y' E'
  exists_finite_valuation_conditions : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', ThetaRatioCoordinates a i f → ThetaRatioCoordinates b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (baseHom2 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = baseHom2 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = baseHom2
def globalChartModelStatement (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, AdicReductionOfGlobalCharts (S.C D) s v H 𝒢 δ 𝒜 Φ))
def CentralizerCosetCountBound : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (SquareMatrix _ ℚ_[p]) |
    ∃ k ∈ FiniteGrowthAlgebra.G H Λ (PadicInt.subring p), S = (k * H.scale2 ν ϖ * ·) '' FiniteGrowthAlgebra.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end PureShimura2.normProduct
