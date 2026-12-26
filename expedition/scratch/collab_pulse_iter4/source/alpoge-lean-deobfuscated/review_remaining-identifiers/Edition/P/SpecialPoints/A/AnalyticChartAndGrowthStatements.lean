/- Reading edition
Defines polynomials with bounded integer coefficients in fixed constants ζ, admissible
growth functions, analytic charts on polydiscs, and states many effective chart, root and
approximation results.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev weights5 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def isChartPlace (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def Support2 (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def isDefinable {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, SizeAtMost2 R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure AdmissibleGrowthFunction (F : ℕ → ℕ) : Prop where
  inducedMap : MonotoneWithAckermannLowerBound F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), SizeAtMost2 R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def IsRelated2 (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, isDefinable ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def Place2 (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def bigN (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, Place2 R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def IsBoundedCoordinateMap (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, bigN R (isChartPlace ρ a) f ∧
  (∀ i, IsRelated2 ζ R (isChartPlace ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ isChartPlace ρ a, φ x k = f x i
def IsBoundedImmersion (ρ : ℝ) (φ : V a → V r) : Prop := IsBoundedCoordinateMap ζ R ρ φ ∧ ∀ x ∈ isChartPlace ρ a, Function.Injective (fderiv ℂ φ x)
def RestrictsWithDiagonal (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, IsBoundedImmersion ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ Support2 (a i), φ i x = p
def HasConstantVanishingPattern (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, isDefinable ζ R Q →
  (∀ x ∈ isChartPlace 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ isChartPlace 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def eval2 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def HoldsWithIteratedBound (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, AdmissibleGrowthFunction ζ F → ScaleAtLeast65536 R → P ζ R (F^[k] R)

def scaledIntegralityTransitivity : Prop := HoldsWithIteratedBound 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (isChartPlace ρ a) → AnalyticOnNhd ℂ h (isChartPlace ρ a) → (∀ i, IsRelated2 ζ R (isChartPlace ρ a) (g · i)) → isDefinable ζ R Q →
  (∀ x ∈ isChartPlace ρ a, (eval2 Q (g x)).eval (h x) = 0) → (∃ x ∈ isChartPlace ρ a, eval2 Q (g x) ≠ 0) → IsRelated2 ζ R' (isChartPlace ρ a) h
def HolomorphicCoordinateHeightComparison : Prop := HoldsWithIteratedBound 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), IsBoundedCoordinateMap ζ R ρ φ → AnalyticOnNhd ℂ φ (isChartPlace ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → IsBoundedCoordinateMap ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), IsBoundedCoordinateMap ζ R ρ' ψ → Set.MapsTo ψ (isChartPlace ρ' a') (isChartPlace ρ a) → IsBoundedCoordinateMap ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), IsBoundedCoordinateMap ζ R ρ φ' → IsBoundedCoordinateMap ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (isChartPlace ρ a) →
    (∀ i, isDefinable ζ R (Q i) ∧ ∀ x ∈ isChartPlace ρ a, (eval2 (Q i) (φ x)).eval (h x i) = 0 ∧ (eval2 (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      IsBoundedCoordinateMap ζ R' ρ h
def growthEstimate2 : Prop := HoldsWithIteratedBound 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (isChartPlace 1000 a) → IsRelated2 ζ R (isChartPlace 1000 a) f →
  ∀ x ∈ isChartPlace 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def AnalyticUnitMonomialComparison : Prop := HoldsWithIteratedBound 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (isChartPlace 1000 a) → IsRelated2 ζ R (isChartPlace 1000 a) f →
  (∀ x ∈ isChartPlace 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ isChartPlace 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def lipschitzOnPolydisc : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (isChartPlace 3 a) → (∀ x ∈ isChartPlace 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ isChartPlace 2 a, ∀ y ∈ isChartPlace 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def SmallDiameterChartRefinement : Prop := HoldsWithIteratedBound 1 fun ζ R R' => ∀ a ≤ R, RestrictsWithDiagonal ζ R' (Support2 a) fun a' ψ =>
  Set.MapsTo ψ (isChartPlace 1000 a') (isChartPlace (1 + 1 / R) a) ∧ ∀ x ∈ isChartPlace 1000 a', ∀ y ∈ isChartPlace 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def EigenDecomposition : Prop := HoldsWithIteratedBound 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → IsBoundedImmersion ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ Support2 a, ∃ M ∈ 𝒜, ∃ w ∈ Support2 a, mono M w = x
def FiberDegreeAndRootCountInvariance : Prop := HoldsWithIteratedBound 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, isDefinable ζ R Q → ∀ p p' : V r,
  (∀ P, isDefinable ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (eval2 Q p).degree = (eval2 Q p').degree ∧ (eval2 Q p).roots.toFinset.card = (eval2 Q p').roots.toFinset.card
def ExistsBoundedBaseRep : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (isChartPlace (ρ ^ d.factorial) a)) →
  (∀ x ∈ isChartPlace (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (isChartPlace ρ a) ∧
    ∀ w ∈ isChartPlace ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def GraphAvoidanceCharts2 : Prop := HoldsWithIteratedBound 60 fun ζ R R' => ∀ a k (r : V a → V k), IsBoundedCoordinateMap ζ R 1000 r → (∀ x ∈ isChartPlace 1000 a, Function.Injective (r x)) →
  RestrictsWithDiagonal ζ R' {p : V (a + 1) | Fin.tail p ∈ Support2 a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ isChartPlace 1000 a', Fin.tail (ψ w) ∈ isChartPlace 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def VanishingPatternInductionStep : Prop := ∀ s (ζ : V s) F R R₁ r, AdmissibleGrowthFunction ζ F → ScaleAtLeast65536 R → r ≤ R → F^[5] R ≤ R₁ →
  RestrictsWithDiagonal ζ R₁ (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ (F^[5] R)) → RestrictsWithDiagonal ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (HasConstantVanishingPattern ζ R)
def UnitDetCoveringMatrices : Prop := ∀ s (ζ : V s) F R r, AdmissibleGrowthFunction ζ F → ScaleAtLeast65536 R → r ≤ R → RestrictsWithDiagonal ζ (F^[115 * r] R) (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ R)
def existsAdmissibleGrowth : Prop := ∀ s (ζ : V s), ∃ F, AdmissibleGrowthFunction ζ F
def algebraicAdmissibleGrowth : Prop := ∀ s (ζ : V s) R, ScaleAtLeast65536 R → s ≤ R → (∀ i, flagWeightsSatisfy R (ζ i)) → AdmissibleGrowthFunction ζ fun t => A 10 (t + R)

def shiftedUpperHalfSpace (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def BoundedWittIndex (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def hIdem4 {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def diffOperatorSum (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def PolynomialReproductionWithDecay : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, diffOperatorSum (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖diffOperatorSum (n * (K + 2) + 1) p g z‖ ≤ slotDegree 3 (n + K + 9) * B ∧
      ‖deriv (diffOperatorSum (n * (K + 2) + 1) p g) z‖ ≤ slotDegree 3 (n + K + 9) * B * Real.exp (-π * z.im)
def LocalIntegrality2 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (shiftedUpperHalfSpace (3 / 4) a) →
  (∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ shiftedUpperHalfSpace (1 / 2) a, ‖f z - eval (hIdem4 z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev scaleFactor7 (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure AsympMonotone (R : ℕ) {a n q : ℕ} (G : V a → scaleFactor7 n q) (G' : V a → scaleFactor7 q n) (T : Fin a → weights5 n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  hAnalytic2 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (shiftedUpperHalfSpace (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (shiftedUpperHalfSpace (3 / 4) a)
  wittVariables : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  remaining_condition : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  inducedMap : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def Scheme2 (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → scaleFactor7 n q) : Prop := ∀ j, ∃ Ω : V a → weights5 q,
  (∀ i k, Place2 R (shiftedUpperHalfSpace (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : scaleFactor7 n q) i k
def BoundedPolynomialForIntegrality : Prop := ∀ R a n q m (f : V a → V m) (G : V a → scaleFactor7 n q) G' T, ScaleAtLeast65536 R → AsympMonotone R G G' T → bigN R (shiftedUpperHalfSpace (3 / 4) a) f → Scheme2 R f G →
  (∀ j, Place2 R (shiftedUpperHalfSpace (3 / 4) a) f (· j) ∧ Place2 R (shiftedUpperHalfSpace (3 / 4) a) f (hIdem4 · j) ∧ Place2 R (shiftedUpperHalfSpace (3 / 4) a) f fun z => (hIdem4 z j)⁻¹) →
  ∃ B : V a → scaleFactor7 q n, (∀ i k, Place2 (A 1 R) (shiftedUpperHalfSpace (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ BoundedWittIndex a, ∀ i k, ‖(G z * B z - 1 : weights5 n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : weights5 n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end PureShimuraBounds2.HeightSizeComparisons
