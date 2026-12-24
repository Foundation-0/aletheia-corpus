/- Reading edition
Develops coordinatewise bounds for complex values and applies them to matrix equations,
transformed polynomial coefficients, connection matrices and Lie structure constants.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.L.LinearSubstitutionAndIntegralDenominators
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.PureShimura.F.FrameRankAndDescentLemmas

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.C.EffectiveBounds2
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight PureShimuraBounds2.K.P
open MatrixGroup (AuxiliaryBounds TorsionExponents AlgNumbers)
open normProduct (GradedPairingData ratMatrixToComplex)
open M (hCrossIntegral FrobeniusNorm AlgRelTransitivity SubFamily GeneralPosition2 PrimeAvoidanceFiniteness BoundedIntegralProps)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem value_bound_mono (h : firstRadius ℂ R a u) (l : R ≤ R') : firstRadius ℂ R' a u := fun x => (h x).imp fun _ p => ⟨permutation_expansion_mono p.1 l, p.2⟩
theorem value_bound_scale_mono (h : firstRadius ℂ (s.affineLineGrading i) a u) (l : i ≤ j := by omega) : firstRadius ℂ (s.affineLineGrading j) a u := value_bound_mono h (s.up l)
theorem value_bound_of_coordinates {f : σ → β} (h : ∀ i, firstRadius ℂ R a (f i)) : firstRadius ℂ R a f := fun x => h x.1 x.2
theorem value_bound_pair {v : γ} (h : firstRadius ℂ R a u) (h' : firstRadius ℂ R a v) : firstRadius ℂ R a (u, v) := Sum.rec h h'
theorem value_bound_matrix {G : SquareMatrix N ℂ} (h : ∀ i j, firstRadius ℂ R a (G i j)) : firstRadius ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : AlgRelTransitivity s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem valClosure (φ : β → ℂ → ℂ) [h : Place2 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : firstRadius ℂ (s.affineLineGrading k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (levelPowerOperator.of_prod_fst h'.c).le
  rw [s.succ_of_scale_by_q]
  exact r1 α β _ (s.exists_model_with_given_periods k) (levelPowerOperator.of_prod_fst c1).le (levelPowerOperator.r c1).le a u c hu (dependent_of_nontrivial_root h'.h e o)
theorem algebraic_over_coords_of_graph_bound (φ : β → ℂ) [h : Place2 ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : firstRadius ℂ (s.affineLineGrading k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) a (φ u) :=
  valClosure r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem coordWeight [levelPowerOperator s (lexKey ℂ α) 1] [levelPowerOperator s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : firstRadius ℂ (s.affineLineGrading k) a y) (hz : firstRadius ℂ (s.affineLineGrading k) a z)
    (l : 20 ≤ k) : (firstRadius ℂ (s.affineLineGrading k) a w → firstRadius ℂ (s.affineLineGrading (k + 1)) a x) ∧ (firstRadius ℂ (s.affineLineGrading k) a x → firstRadius ℂ (s.affineLineGrading (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => valClosure r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (value_bound_pair h (value_bound_pair hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := algebraic_over_coords_of_graph_bound r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (value_bound_pair h (value_bound_pair hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : IsBoundedDefinable complexEquality s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : firstRadius ℂ (s.affineLineGrading k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : firstRadius ℂ (s.affineLineGrading (k + 2)) a c := by
  have h' := h.up l
  have c1 := (levelPowerOperator.of_prod_fst h'.c).le
  have w := ((everyAtom.complex_fiber_witnesses (α × β) ℂ _ (s.exists_model_with_given_periods k) c1 (levelPowerOperator.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.succ_of_scale_by_q]
  exact r1 α β _ (s.exists_model_with_given_periods _) (levelPowerOperator.of_prod_fst c2).le (levelPowerOperator.r c2).le a u c (value_bound_scale_mono hu) (value_bound_mono w ((a2 _).trans (s.succ_of_scale_by_q k).ge))
variable [CompatibleData complexEquality s] [levelPowerOperator s (lexKey ℂ α) 1] [levelPowerOperator s N 0]
theorem algebraic_over_coords_of_vec_mul_eq {G Y : SquareMatrix N ℂ} {r v : Vec2 N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, firstRadius ℂ (s.affineLineGrading 30) a (G i j))
    (hWitness : ∀ i, firstRadius ℂ (s.affineLineGrading 30) a (v i)) (i : Fin N) : firstRadius ℂ (s.affineLineGrading 32) a (r i) :=
  fin r1 a2 (fun (u : SquareMatrix N ℂ × Vec2 N ℂ) t => ∃ r : Vec2 N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (value_bound_pair (value_bound_matrix hG) (value_bound_of_coordinates hWitness)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : LieLattice2 N} [BoxRow s L 0] [levelPowerOperator s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : SizeAtMost2 R Q) (o : 1 ≤ R) {cc : Fin N → SquareMatrix N ℂ} {G g : SquareMatrix N ℂ}
    (𝒟 : Finset (SquareMatrix N ℚ)) (d : ∀ h, Lie.isAutomorphismMatrix L h → ∃ δ ∈ 𝒟, ∃ k, hbStep (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * ratMatrixToComplex δ) (hUnitG : IsUnit g) (shiftedCoordEval : ∀ x, g * continuous_ad cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, firstRadius ℂ (s.affineLineGrading 60) a (cc j i k))
    (hG : ∀ i j, firstRadius ℂ (s.affineLineGrading 60) a (G i j)) (e) : firstRadius ℂ (s.affineLineGrading 62) a ((hbStep (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := polynomial_of_coeffs_eq_self2 ((total_degree_linear_substitution_le (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 hUnitG
  by_cases m : e ∈ Set.range (normExponent : polynomialGrowthLiftSubring (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : productCoeff R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact of_int_cast_abs_le (q.2 m) o⟩
    have := Place2.eval_poly (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → SquareMatrix N ℂ) × SquareMatrix N ℂ) t => ∃ (g : SquareMatrix N ℂ) (f : polynomialGrowthLiftSubring (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : Vec2 N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : Vec2 N ℂ, eval x (normalize_permutation_endpoints f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (value_bound_pair (value_bound_of_coordinates fun j => value_bound_matrix (hc j)) (value_bound_matrix hG))
      ⟨g, _, ⟨u, shiftedCoordEval⟩, fun x => (congrArg _ dg).trans (eval_linear_substitution _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (hbStep (Int.castRingHom ℂ) (ratMatrixToComplex δ * g * G) Q).coeff (normExponent m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 hUnitG), denominator_mul_inv_height_pow_le u shiftedCoordEval l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (normExponent m)) ?_) (coeff_polynomial_of_coeffs f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (eval_linear_substitution _ (g' * G) Q x).trans (e x).symm)
    show _ = hbStep _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, substPoly_mul _ k, w, substPoly_map_id]
  · rw [show (hbStep (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (coeff_zero_outside_exponent_range _ m)]
    exact value_bound_scale_mono (valClosure r1 (fun (_ : SquareMatrix N ℂ) t => t) (value_bound_matrix hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [CompatibleData complexEquality s] in
theorem minimalBreakpoints [levelPowerOperator s n 0] {B : Type} [CommRing B] {P : isChartPlace B N n} (ok : P.withinBounds) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.jets (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, firstRadius ℂ (s.affineLineGrading k) a (ε x) → firstRadius ℂ (s.affineLineGrading (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → firstRadius ℂ (s.affineLineGrading 32) a (ε (P.jets u e i)))
    (k2 : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.jets [i] b j - P.l i j * P.jets [i] b k)) :
    (∀ i j k, firstRadius ℂ (s.affineLineGrading 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, firstRadius ℂ (s.affineLineGrading 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, firstRadius ℂ (s.affineLineGrading 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.jets (i :: w j) (b j) k = P.d i (P.jets (w j) (b j) k) + (P.jets (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, firstRadius ℂ (s.affineLineGrading (33 + 2 * u.length)) a (ε ((P.jets u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := algebraic_over_coords_of_graph_bound r1 (fun u : (Vec2 n ℂ × Vec2 n ℂ) × Vec2 n ℂ × Vec2 n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (value_bound_pair (value_bound_pair (value_bound_of_coordinates fun i => hj [] i k (by simp)) (value_bound_of_coordinates fun i => hj [i] e j (by simp)))
          (value_bound_pair (value_bound_of_coordinates fun i => hj [] i j (by simp)) (value_bound_of_coordinates fun i => hj [i] e k (by simp))))
      rw [show P.jets [] e = P.l e from rfl, k2]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := algebraic_over_coords_of_graph_bound r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (Vec2 N ℂ × Vec2 N ℂ) × Vec2 N ℂ × Vec2 N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (value_bound_pair (hd _ i _ (ih j k))
          (value_bound_pair (value_bound_pair (value_bound_of_coordinates fun p => value_bound_scale_mono (ih j p)) (value_bound_of_coordinates fun p => value_bound_scale_mono (g i p k)))
            (value_bound_pair (value_bound_of_coordinates fun p => value_bound_scale_mono (g i p j)) (value_bound_of_coordinates fun p => value_bound_scale_mono (ih p k)))))
      rw [show P.jets (i :: u) e = P.d i ∘ P.jets u e + P.jets u e ᵥ* P.Γ i from rfl, deriv_add_vecMul_vecMul_apply _ _ _ _ j k (ok.shiftDerivation i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact value_bound_scale_mono this
end PureShimuraBounds2.C.EffectiveBounds2
