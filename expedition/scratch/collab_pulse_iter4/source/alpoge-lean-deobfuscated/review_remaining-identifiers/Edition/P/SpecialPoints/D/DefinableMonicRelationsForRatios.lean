/- Reading edition
Defines when a ratio ag/b satisfies a monic equation over chosen variables on a variety,
then proves this is definable with bounded complexity and reselects bounded numerators,
denominators and coefficients.
-/

import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Z.ValuationRingEtaleCharts
open MvPolynomial PureShimuraBounds2.K AlgebraicHeight
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : polynomialGrowthLiftSubring S N) : polynomialGrowthLiftSubring κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def ratioSatisfiesMonicEquation (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev ChartCoefficientData (κ τ : Type) (N : ℕ) := (polynomialGrowthLiftSubring κ N → ℂ) × (polynomialGrowthLiftSubring κ N → ℂ) × (τ → Fin N → polynomialGrowthLiftSubring κ N → ℂ)
theorem chart_relation_invariant (o : ScaleAtLeast65536 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : coeffBound2 N V) {g : MvPolynomial κ ℂ}
    (hg : productCoeff N g) (S : Set κ) (t : τ) : coeffBound2 (A 1 N) fun p : Unit × ChartCoefficientData κ τ N =>
      ratioSatisfiesMonicEquation V g (normalize_permutation_endpoints p.2.1) (normalize_permutation_endpoints p.2.2.1) S fun i => normalize_permutation_endpoints (p.2.2.2 t i ∘ ext S) := by
  have : levelPowerOperator (hFrame7 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : levelPowerOperator (hFrame7 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 o) hV).comp
  have := Place2.eval_poly (s := hFrame7 o) hg
  unfold ratioSatisfiesMonicEquation
  exact predicate_bound_ack_six o
theorem nonvanishing_invariant_and_dimension_bounds (o : ScaleAtLeast65536 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : coeffBound2 N V) :
    (coeffBound2 (A 1 N) fun p : Unit × ChartCoefficientData κ τ N => ∃ y, V y ∧ ¬ eval y (normalize_permutation_endpoints p.2.1) * eval y (normalize_permutation_endpoints p.2.2.1) = 0) ∧ lexKey ℂ (ChartCoefficientData κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : levelPowerOperator (hFrame7 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : levelPowerOperator (hFrame7 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 o) hV).comp
  exact ⟨predicate_bound_ack_six o, le_ack_six_of_scale_bound o _, le_ack_six_of_scale_bound o _⟩
theorem exists_bounded_monic_ratio_relations (o : ScaleAtLeast65536 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : coeffBound2 N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, productCoeff N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, ratioSatisfiesMonicEquation V (g t) a b (S t) (e t)) :
    ∃ a b, productCoeff (A 4 N) a ∧ productCoeff (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, productCoeff (A 4 N) (e i)) ∧ ratioSatisfiesMonicEquation V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := nonvanishing_invariant_and_dimension_bounds o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, lexKey ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, hx2⟩, r⟩, -⟩ := everyAtom.complex_fiber_witnesses Unit (ChartCoefficientData κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (normalize_permutation_endpoints p.2.1) * eval y (normalize_permutation_endpoints p.2.2.1) = 0) ∧ ∀ t, ratioSatisfiesMonicEquation V (g t) (normalize_permutation_endpoints p.2.1) (normalize_permutation_endpoints p.2.2.1) (S t) fun i => normalize_permutation_endpoints (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => chart_relation_invariant o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (normExponent μ), fun μ => b.coeff (normExponent μ), fun t i μ => (e t i).coeff (normExponent fun j => μ j.1)) (by
      have : ∀ t i, normalize_permutation_endpoints ((fun μ : polynomialGrowthLiftSubring κ N => (e t i).coeff (normExponent fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg normalize_permutation_endpoints (funext fun μ => congrArg (fun ν => (e t i).coeff (normExponent ν)) (funext fun j => dif_pos j.2))).trans (polynomial_of_coeffs_eq_self2 (he t i))
      simp only [polynomial_of_coeffs_eq_self2 ha, polynomial_of_coeffs_eq_self2 hb, this]
      exact ⟨n, h⟩)
  have s : hasBoundedCoords ℂ (A 4 N) x := everyAtom.coordinate_height_transfer.1 Unit (ChartCoefficientData κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, polynomial_bound_of_coeff_bounds (fun μ => s (.inl (μ, ()))) k, polynomial_bound_of_coeff_bounds (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => polynomial_bound_of_coeff_bounds (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), hx2 t⟩⟩

end PureShimuraBounds2.Z.ValuationRingEtaleCharts
