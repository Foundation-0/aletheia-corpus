/- Reading edition
Describes tangent vectors of a set whose vanishing ideal is generated in low degree
through bounded-degree coefficient vectors, and bounds the complexity of coefficient
families yielding homogeneous maps with the growth property.
-/

import P.SpecialPoints.N.NonconstantRatioCurveStatement
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.V.VanishingIdealGeneratorBounds
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Closure3.right2
open MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.K.P Metric PureShimuraBounds2.ThetaCoordinateBounds
open Siegel2 (NonzeroScalarProportional)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def polynomialOfCoeffFamily (c : μ × polynomialGrowthLiftSubring κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := normalize_permutation_endpoints fun w => c (m, w)
def coordWeight (g : polynomialGrowthLiftSubring κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem sum_eval_pderiv_mul_eq_weight (g : polynomialGrowthLiftSubring κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (normalize_permutation_endpoints g)) * v i = coordWeight g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [normalize_permutation_endpoints, normExponent, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem homogeneous_iff_coeff_zero_off_degree (g : polynomialGrowthLiftSubring κ d → ℂ) : (normalize_permutation_endpoints g).IsHomogeneous k ↔ ∀ w, (normExponent w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (coeff_polynomial_of_coeffs g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (normExponent : polynomialGrowthLiftSubring κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((coeff_polynomial_of_coeffs g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (coeff_zero_outside_exponent_range g q)).elim
theorem tangent_mem_iff (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : polynomialGrowthLiftSubring κ d → ℂ, (∀ y, y ∈ Y → eval y (normalize_permutation_endpoints g) = 0) → coordWeight g (x, v) = 0 := by
  refine ⟨fun u g z => (sum_eval_pderiv_mul_eq_weight g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, polynomial_of_coeffs_eq_self2 t.2 ▸ (sum_eval_pderiv_mul_eq_weight _ x v).trans (u _ ((polynomial_of_coeffs_eq_self2 t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem growth_coeff_set_complexity (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : coeffBound2 R (· ∈ Y)) (y' : coeffBound2 R (· ∈ Y')) :
    coeffBound2 (A 6 R) fun c : μ × polynomialGrowthLiftSubring κ k → ℂ => Good Y Y' k (polynomialOfCoeffFamily c) := by
  have hGrowthOne : ScaleAtLeast65536 (A 1 R) := b.trans (P.le_ack_iterate2 1 R)
  have I := by
    have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) y).comp
    exact ((everyAtom.defectIdeal Unit κ (A 1 R) (fun p => p.2 ∈ Y) () hGrowthOne (Nat.zero_le _) (n.trans (P.le_ack_iterate2 1 R)) (predicate_bound_ack_six b)).2 _ (Set.mem_insert _ _)).1
  rw [ack_iterate_comp] at I
  have hGrowthFive : ScaleAtLeast65536 (A 5 R) := b.trans (P.le_ack_iterate2 5 R)
  have : levelPowerOperator (hFrame7 hGrowthFive) R 0 := ⟨P.le_ack_iterate2 5 R⟩
  have : levelPowerOperator (hFrame7 hGrowthFive) (Fintype.card κ) 0 := ⟨n.trans (P.le_ack_iterate2 5 R)⟩
  have : levelPowerOperator (hFrame7 hGrowthFive) (Fintype.card μ) 0 := ⟨n'.trans (P.le_ack_iterate2 5 R)⟩
  have : levelPowerOperator (hFrame7 hGrowthFive) k 0 := ⟨l.trans (P.le_ack_iterate2 5 R)⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 hGrowthFive) y).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 hGrowthFive) y').comp
  have h1 : Place2 ℂ (hFrame7 hGrowthFive) (fun p : (μ × polynomialGrowthLiftSubring κ k → ℂ) × (κ → ℂ) => evalFamily4 (polynomialOfCoeffFamily p.1) p.2) 30 :=
    Place2.isFormula_congr (f := fun p m => eval p.2 (normalize_permutation_endpoints fun w => p.1 (m, w))) ⟨le_affineLineGrading_of_le _ _ _, bracket2 _ _⟩ fun _ => rfl
  have h2 : ∀ d [levelPowerOperator (hFrame7 hGrowthFive) d 0], Place2 ℂ (hFrame7 hGrowthFive) (fun p : (polynomialGrowthLiftSubring κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => coordWeight p.1 p.2) 30 := fun d _ =>
    ⟨le_affineLineGrading_of_le _ _ _, by unfold coordWeight; exact bracket2 _ _⟩
  have := Place2.comp₂ (g := fun (c : μ × polynomialGrowthLiftSubring κ k → ℂ) x => evalFamily4 (polynomialOfCoeffFamily c) x) h1
  have := Place2.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => coordWeight g q) (h2 k)
  have := Place2.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => coordWeight g q) (h2 (A 5 R))
  have h3 : IsBoundedDefinable complexEquality (hFrame7 hGrowthFive) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : polynomialGrowthLiftSubring κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (normalize_permutation_endpoints g) = 0) →
      coordWeight g q = 0) 60 := ⟨le_affineLineGrading_of_le _ _ _, predicate_bound_at_level _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : polynomialGrowthLiftSubring κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (normalize_permutation_endpoints g) = 0) →
      coordWeight g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.isFormula_congr (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : IsBoundedDefinable complexEquality (hFrame7 hGrowthFive) (fun _ (c : μ × polynomialGrowthLiftSubring κ k → ℂ) => (∀ m w, (normExponent w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → evalFamily4 (polynomialOfCoeffFamily c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ evalFamily4 (polynomialOfCoeffFamily c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ evalFamily4 (polynomialOfCoeffFamily c) x' = s • evalFamily4 (polynomialOfCoeffFamily c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, coordWeight (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨le_affineLineGrading_of_le _ _ _, predicate_bound_of_prod_unit _ _⟩
  refine predicate_bound_mono (h4.isFormula_congr (S' := fun _ c => Good Y Y' k (polynomialOfCoeffFamily c)) fun _ c => ⟨fun g => ⟨fun m => (homogeneous_iff_coeff_zero_off_degree _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.theta_tangent_eq_zero_of_proportional _ m _ ((tangent_mem_iff I m _).2 ((hT q).1 t)) fun j => (sum_eval_pderiv_mul_eq_weight _ _ _).trans (z j)⟩, fun ⟨g1, g2, hGIneq, hGSpec⟩ =>
    ⟨fun m => (homogeneous_iff_coeff_zero_off_degree _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, hGIneq, fun x m w t z =>
      hGSpec (x, w) m ((hT _).2 ((tangent_mem_iff I m _).1 t)) fun j => (sum_eval_pderiv_mul_eq_weight _ _ _).symm.trans (z j)⟩⟩).h ((double_ack_level_le_ack_six hGrowthFive 99).trans_eq (ack_iterate_comp 1 5 R))

theorem ratio_scalar_descends (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × polynomialGrowthLiftSubring κ k) ℂ, ∀ c, eval c P = evalFamily4 (polynomialOfCoeffFamily c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [evalFamily4, polynomialOfCoeffFamily, eval_polynomial_of_coeffs]⟩

theorem small (arithmetic_action_preserves_curve : nonconstantRatioHasCurve) (growthBound_scale : boundedPointVanishingCriterion) (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : coeffBound2 R (· ∈ Y))
    (y' : coeffBound2 R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : Good Y Y' k a₀) (hFlatRep : ∀ c : ℂ → μ × polynomialGrowthLiftSubring κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, Good Y Y' k (polynomialOfCoeffFamily (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => evalFamily4 (polynomialOfCoeffFamily (c t)) x) (e • evalFamily4 (polynomialOfCoeffFamily (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ productCoeff (A 90 R) (a m)) ∧ ∀ x ∈ Y, NonzeroScalarProportional (evalFamily4 a₀ x) (evalFamily4 a x) := by
  have G := growth_coeff_set_complexity b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × polynomialGrowthLiftSubring κ k → ℂ, a₀ = polynomialOfCoeffFamily c₀ :=
    ⟨fun p => (a₀ p.1).coeff (normExponent p.2), funext fun m => (polynomial_of_coeffs_eq_self2 (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, ScaleAtLeast65536 (A j R) := fun j => b.trans (P.le_ack_iterate2 j R)
  have hTail : ∀ j, 6 ≤ j → IsBoundedDefinable complexEquality (hFrame7 (B j)) (fun _ (c : μ × polynomialGrowthLiftSubring κ k → ℂ) => Good Y Y' k (polynomialOfCoeffFamily c)) 9 ∧ (∀ m, Place2 ℂ (hFrame7 (B j))
      (fun p : (μ × polynomialGrowthLiftSubring κ k → ℂ) × (κ → ℂ) => evalFamily4 (polynomialOfCoeffFamily p.1) p.2 m) 30) ∧ levelPowerOperator (hFrame7 (B j)) (lexKey ℂ (μ × polynomialGrowthLiftSubring κ k → ℂ)) 9 ∧
      levelPowerOperator (hFrame7 (B j)) (Fintype.card κ) 0 ∧ levelPowerOperator (hFrame7 (B j)) k 0 := fun j o => by
    have : levelPowerOperator (hFrame7 (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.le_ack_iterate2 j R)⟩
    have : levelPowerOperator (hFrame7 (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.le_ack_iterate2 j R)⟩
    have : levelPowerOperator (hFrame7 (B j)) k 0 := ⟨l.trans (P.le_ack_iterate2 j R)⟩
    exact ⟨⟨le_affineLineGrading_of_le _ _ _, predicate_bound_mono G ((ack_iterate_mono_index2 o R).trans ((hFrame7 (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      Place2.isFormula_congr (f := fun p : (μ × polynomialGrowthLiftSubring κ k → ℂ) × (κ → ℂ) => eval p.2 (normalize_permutation_endpoints fun w => p.1 (m, w))) ⟨le_affineLineGrading_of_le _ _ _, bracket2 _ _⟩ fun _ => rfl, ⟨le_affineLineGrading_of_le _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, hasBoundedCoords ℂ (A 16 R) x → ∀ i j, evalFamily4 (polynomialOfCoeffFamily c₀) x j ≠ 0 → flagWeightsSatisfy (A 20 R) (evalFamily4 (polynomialOfCoeffFamily c₀) x i / evalFamily4 (polynomialOfCoeffFamily c₀) x j) := fun x m s i j e => by
    obtain ⟨k1_2, k2, _, _, _⟩ := hTail 16 (by omega)
    have := k1_2.comp
    have := Place2.comp₂ (g := fun (c : μ × polynomialGrowthLiftSubring κ k → ℂ) x => evalFamily4 (polynomialOfCoeffFamily c) x i) (k2 i)
    have := Place2.comp₂ (g := fun (c : μ × polynomialGrowthLiftSubring κ k → ℂ) x => evalFamily4 (polynomialOfCoeffFamily c) x j) (k2 j)
    have D : coeffBound2 (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × polynomialGrowthLiftSubring κ k → ℂ, Good Y Y' k (polynomialOfCoeffFamily c) ∧ ¬evalFamily4 (polynomialOfCoeffFamily c) p.1 j = 0 ∧
      p.2 * evalFamily4 (polynomialOfCoeffFamily c) p.1 j = evalFamily4 (polynomialOfCoeffFamily c) p.1 i := predicate_bound_ack_six (B 16)
    have c1 : lexKey ℂ (κ → ℂ) ≤ A 1 (A 16 R) := le_ack_six_of_scale_bound (B 16) _
    have c2 : lexKey ℂ ℂ ≤ A 1 (A 16 R) := le_ack_six_of_scale_bound (B 16) _
    rw [ack_iterate_comp] at D c1 c2
    have := ((everyAtom.complex_fiber_witnesses _ _ _ (B _) c1 c2 _ D () x (evalFamily4 (polynomialOfCoeffFamily c₀) x i / evalFamily4 (polynomialOfCoeffFamily c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [ack_iterate_comp] at this
      exact ack_iterate_comp 1 19 R ▸ everyAtom.coordinate_height_transfer.1 _ _ _ (B _) (c1.trans (ack_iterate_mono_index2 (by omega) R)) (c2.trans (ack_iterate_mono_index2 (by omega) R)) _ _
        (bounded_coords_mono s (ack_iterate_mono_index2 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := ratio_scalar_descends (k := k) x i
    obtain ⟨Q, hQEq⟩ := ratio_scalar_descends (k := k) x j
    obtain ⟨γ, r2, hGammaR, e1, hGammaCurve⟩ := arithmetic_action_preserves_curve _ _ _ P Q (B _) G (by simpa only [p2, hQEq] using t)
    obtain ⟨e, h⟩ := hFlatRep γ r2 hGammaR x m
    simp only [p2, hQEq] at hGammaCurve e1
    exact hGammaCurve ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨k1_2, k2, _, _, _⟩ := hTail 20 (by omega)
  have := k1_2.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // hasBoundedCoords ℂ (A 20 R) p.1 ∧ flagWeightsSatisfy (A 20 R) p.2.1 ∧ p.2.1 * evalFamily4 (polynomialOfCoeffFamily c₀) p.1 p.2.2.2 = evalFamily4 (polynomialOfCoeffFamily c₀) p.1 p.2.2.1},
      IsBoundedDefinable complexEquality (hFrame7 (B 20)) (fun _ (c : Unit × (μ × polynomialGrowthLiftSubring κ k → ℂ)) => p.1.2.1 * evalFamily4 (polynomialOfCoeffFamily c.2) p.1.1 p.1.2.2.2 = evalFamily4 (polynomialOfCoeffFamily c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : smallCols ℂ (hFrame7 (B 20)) x 0 := ⟨s1⟩
    have : smallCols ℂ (hFrame7 (B 20)) w 0 := ⟨fun _ => s2⟩
    have := Place2.comp₂ (g := fun (c : μ × polynomialGrowthLiftSubring κ k → ℂ) x => evalFamily4 (polynomialOfCoeffFamily c) x i) (k2 i)
    have := Place2.comp₂ (g := fun (c : μ × polynomialGrowthLiftSubring κ k → ℂ) x => evalFamily4 (polynomialOfCoeffFamily c) x j) (k2 j)
    exact ⟨le_affineLineGrading_of_le _ _ _, predicate_bound_at_level _ _⟩
  have D := predicate_bound_ack_six (B 20) (h := IsBoundedDefinable.conj2 (S := fun _ (c : Unit × (μ × polynomialGrowthLiftSubring κ k → ℂ)) => Good Y Y' k (polynomialOfCoeffFamily c.2)) (h' := IsBoundedDefinable.hIntegralAux5 (h := this)))
  have c1 : lexKey ℂ (μ × polynomialGrowthLiftSubring κ k → ℂ) ≤ A 1 (A 20 R) := le_ack_six_of_scale_bound (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := le_ack_six_of_scale_bound (B 20) _
  rw [ack_iterate_comp] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (everyAtom.complex_fiber_witnesses Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [ack_iterate_comp] at r
  have s := everyAtom.coordinate_height_transfer.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (ack_iterate_mono_index2 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [ack_iterate_comp] at s
  have nz : ∀ {a}, Good Y Y' k a → ∀ x ∈ Y, ∃ j, evalFamily4 a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨polynomialOfCoeffFamily c, fun m => ⟨g.hom m, polynomial_bound_of_coeff_bounds (fun w => weight_mono4 (s ((m, w), ())) (ack_iterate_mono_index2 (by omega) R)) (c2.trans (ack_iterate_mono_index2 (by omega) R))⟩, fun x m => ?_⟩
  have hCrossEq : ∀ i j, evalFamily4 (polynomialOfCoeffFamily c₀) x i * evalFamily4 (polynomialOfCoeffFamily c) x j = evalFamily4 (polynomialOfCoeffFamily c₀) x j * evalFamily4 (polynomialOfCoeffFamily c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := hTail 6 le_rfl
    have := growthBound_scale κ (A 7 R) (· ∈ Y) (polynomialOfCoeffFamily c₀ i * polynomialOfCoeffFamily c j - polynomialOfCoeffFamily c₀ j * polynomialOfCoeffFamily c i) (B _) (n.trans (P.le_ack_iterate2 _ R)) (complex_invariant_mono y (P.le_ack_iterate2 _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((le_ack_six_of_scale_bound (B 6) _).trans_eq (ack_iterate_comp 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [ack_iterate_comp] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), bounded_coords_mono s (ack_iterate_mono_index2 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have huj := u j
    simp only [evalFamily4] at u1 huj e
    rw [map_sub, map_mul, map_mul, ← u1, ← huj]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨evalFamily4 (polynomialOfCoeffFamily c) x o / evalFamily4 (polynomialOfCoeffFamily c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((hCrossEq o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, hCrossEq, mul_comm]

end PureShimuraBounds2.Closure3.right2
