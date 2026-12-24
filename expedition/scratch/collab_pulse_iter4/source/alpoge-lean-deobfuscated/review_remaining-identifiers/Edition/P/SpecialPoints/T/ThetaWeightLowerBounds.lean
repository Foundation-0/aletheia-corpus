/- Reading edition
Proves definability of domination transfer for theta coordinates, norm bounds for the
rational action, and positivity of the base weight, then assembles height normalization
and lower bounds at the iterated scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.D.DominantCoordinateWeights
import P.SpecialPoints.G.GraphBoundsAndFunctionComposition
import P.PureShimura.T.ThetaLowerBoundAndDependency
import P.PureShimura.R.RationalMatrixActionsAndCongruence

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : Scheme2} {D : Datum2} {α : SquareMatrix D.n ℚ} {R r b : ℕ} {y : Vec2 D.n ℝ}

theorem singleton_domination_relation_bounds (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : ScaleAtLeast65536 R) (l : r ≤ R) (h : coeffBound2 R G) :
    (PointedDifferentialAlgebra (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → baseDim 𝒯 p.1 u.2 → baseDim 𝒯 p.2 u.1) ∧ PointedDifferentialAlgebra (A 60 R) fun t : ℝ => ∀ u, G u → baseDim 𝒯 t u.2 := by
  have := everyAtom.real_equivalence_extension.hcLe3 B
  have : levelPowerOperator (hcLe3 B) r 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) h).realPeriodCoords.comp
  exact ⟨predicate_bound_at_level (hcLe3 B) 60, predicate_bound_of_prod_unit (hcLe3 B) 60⟩
theorem squareZeroMap (h : D.EquivariantBasisChanges D α) : SymplecticGrowth D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (realMatrix α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]
theorem realCast_zero : realMatrix (0 : SquareMatrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem three_admissible (B : ScaleAtLeast65536 R) : logT 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem norm_action_le {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖modularAction D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (Lattice5.abs_mulVec_le (M := α.map Rat.cast) h y)
variable (C : D.ThetaFamilyData)
theorem standardProductBasis : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem scaled_adjoint_product_nonneg (h : y ∈ D.X) : 0 < originPoint (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (standardProductBasis C).model.ratIndicator y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((standardProductBasis C).model.ne y h))⟩
theorem low (zero_add_shift_eq_mixed_add_zero : H.growthProp) (sys : AdaptedProfileScheme) (hSystem5 : ThetaRatioExponentialBounds) (h : D.EquivariantBasisChanges D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ productNorm C (modularAction D α y) → exp (-c) ≤ productNorm C y := by
  obtain ⟨c, zero_add_shift_eq_mixed_add_zero⟩ := zero_add_shift_eq_mixed_add_zero D C
  obtain ⟨c', o, lw⟩ := Lattice5.theta_size_exp_lower_bound sys hSystem5 (standardProductBasis C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := logT.boundedMeasurable_holds D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := zero_add_shift_eq_mixed_add_zero _ (logT.mapsTo2 h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (Lattice5.chartData_mul_arithAut ⟨logT.basisChange_inv h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem g)))
  have m' := logT.mapsTo2 (lv i).1.1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g) (logT.mapsTo2 h m))
  have e' : y = act2 δ (modularAction D (𝒜 i) (act2 γ (modularAction D α y))) := by
    rw [← logT.actOn_intCast_eq_arithmeticAction δ, ← logT.action_mul4, ← e, ← Lattice5.actOn_intCast_eq_arithmeticAction, mul_assoc, show castMap2 γ⁻¹ * castMap2 γ = 1 from (L.cast_integral_matrix_inv_products (R := ℚ) γ).2, mul_one,
      ← logT.action_mul4, nonsing_inv_mul _ (logT.isUnit_det_of_basisChange h), logT.modularAction_one2]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((Lattice5.ratioSum_congruence_invariant (standardProductBasis C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (norm_action_le (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem le_iterate_succ_of_le_tensorPow (g : MonotoneWithAckermannLowerBound F) (s : ScaleAtLeast65536 R) (j : ℕ) {x : ℕ} (h : x ≤ AlgebraicHeight.scale2 (AlgebraicHeight.scale2 (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((AlgebraicHeight.iterate_le_A_one_of_large (k := 2) (s.trans (J.ground_iterate_mono_count g j.zero_le R))).trans (A_iterate_le_iterate g R))

theorem ad_diagonal_mulVec_basis (zero_add_shift_eq_mixed_add_zero : H.growthProp) (sys : AdaptedProfileScheme) (hSystem5 : ThetaRatioExponentialBounds) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) : HeightNormalization (hxPolar F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (three_admissible s.1)
  have B := (bounded_datum_iterate g s 1).1
  have G := nm.inducedMap D D α 0 3 3 R s s (three_admissible s.1) (three_admissible s.1) a.2 (fun _ => AlgebraicHeight.bounded_zero3 (le_trans (by decide) s.1)) (squareZeroMap a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := scaled_adjoint_product_nonneg C (logT.mapsTo2 a.1 m)
  have hAuxBound9 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.ground_iterate_mono_count g (a := 1) (by omega) R))
  have k := real_eventual_pair_of_bound (Setup6.hundred_le_lam B) (singleton_domination_relation_bounds (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (dominated_mono l d))
    (b := F^[9] R) (Setup6.A_comp_eq_add.le.trans (A_iterate_le_iterate g R)) (by positivity) (fin o ((le n.one o).trans hAuxBound9) ((le_iterate_succ_of_le_tensorPow g s.1 9 (AlgebraicHeight.val_prod_le_add
      (le_trans (by nlinarith) (AlgebraicHeight.square_le_bound _)) (AlgebraicHeight.val_prod_le_add le_rfl le_rfl))).trans (iterate_le_of_scale_le g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((dominated_smul_iff one_ne_zero).2 (dominated_of_weight_lower n.one o (hAuxBound9.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := dominated_pos_and_bound ((standardProductBasis C).model.ne y m) ((dominated_smul_iff one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C zero_add_shift_eq_mixed_add_zero sys hSystem5 a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := dominated_pos_and_bound ((standardProductBasis C).model.ne _ (logT.mapsTo2 a.1 m)) ((dominated_smul_iff z').1 d)
    exact (dominated_smul_iff z).2 (dominated_of_weight_lower n.one (scaled_adjoint_product_nonneg C m) (e _ (h x m k.1.le (exp_neg_le_of_one_le_mul k.1 k.2))))

theorem lo (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (nu : FrameDeterminantBounds F S) (he : HeightNormalization F S) (growthBound_scale : boundedPointVanishingCriterion F) (iso : LinearDescentOfTrivialTorsionFiber F) (cm : IsSpecialPoint F) (hCover29 : ThetaModularProducts F) (cn : scaleFactor5 F) :
    unitCombination (hxPolar F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (three_admissible s.1)
  obtain ⟨k, hKBounds, -, -, hKSpec, -⟩ := n.bs
  obtain ⟨z, hChart, hEvalEq, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, hX, tr⟩ := hCover29.at g s 0 1 (by omega) y m
  have hSystem := (cn.at g s 1 2 (by omega) a cs).sys y m γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ) ⟨t, t0, x, hX, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := bounded_datum_iterate g s 1
  have B := fun j => (bounded_datum_iterate g s j).1
  have G := nm.inducedMap D D 0 z 3 3 _ s1 s1 (three_admissible s1.1) (three_admissible s1.1) (fun _ _ => AlgebraicHeight.bounded_zero3 (le_trans (by decide) s1.1)) hEvalEq
    ⟨fun _ => by simp, ⟨by rw [realCast_zero, mul_zero], zc⟩, fun _ _ => by rw [realCast_zero, zero_mulVec, zero_add]; exact hChart.1⟩
  simp only [realCast_zero, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.ground_iterate_mono_count g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have hOneLeIterate : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have hAuxBound9 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have hXMem : x ∈ boundedLocus D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact boundedSet_mono l (e ▸ hX)
  have d := real_eventual_of_bound (Setup6.hundred_le_lam (B 2)) (singleton_domination_relation_bounds (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (dominated_smul_iff z').2 (dominated_of_weight_lower n.one (scaled_adjoint_product_nonneg C hChart.1) (e _ (by rw [neg_neg, exp_log (scaled_adjoint_product_nonneg C hChart.1)]))))) (b := F^[9] R) (Setup6.A_comp_eq_add.le.trans (A_iterate_le_iterate g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := dominated_pos_and_bound ((standardProductBasis C).model.ne z hChart.1) ((dominated_smul_iff one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : Vec2 D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → bracket2 (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ mul_pow_le_exp (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ boundedLocus D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, hIMem, hi⟩ := exists_singleton_norm_lower_bound n.one (exp_neg_le_of_one_le_mul d.1 d.2) (Q z hChart) hAuxBound9
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, HasBoundedDenominator2 D (F^[2] R) α ∧ ‖modularAction D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (modularAction D α x) i‖ := by
    by_contra! c
    have := hi.trans ((growthBound_scale.at g s 1 2 (by omega) k hKBounds _ _ (hKSpec i) x hXMem (fun α a b => (c α a b).le) z hChart.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (hChart.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have hActionNormLe : ‖modularAction D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add hXMem.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, hJMem, hj⟩ := exists_singleton_norm_lower_bound n.one (exp_neg_mul_le_of_div_pow_le (routing_lower_bound hIMem a3 ((nu _ (logT.mapsTo2 a1.1 hXMem.1)).1.trans (P 1 (by omega) _ hActionNormLe)))
    (he.at g s 2 9 (by omega) α a1 x hXMem.1) (hOneLeIterate 9)) (Q x hXMem) hAuxBound9
  have ValuationCoefficientBounds := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (hKBounds.trans (u 1 _ (by omega))) _ 1 a (boundedCoordinates_mono cs (u 1 _ (by omega))) (hKSpec j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((growth_mono (u 1 _ (by omega))).trans (one_mul _).ge))) x hX
    (one_le_mul_of_exp_neg_le hj ((quintic_arith_bound (Nat.ofNat_le_cast.2 ValuationCoefficientBounds) hp).trans (Nat.cast_pow _ 5).ge) (le_iterate_succ_of_le_tensorPow g s.1 9 (AlgebraicHeight.twice_pow_le
      (le_trans (le_trans (by decide) ValuationCoefficientBounds) ((AlgebraicHeight.scale_le_level_bound _).trans le_self_add))
      ((AlgebraicHeight.twice_pow_le le_self_add (le_trans (le_trans (by decide) ValuationCoefficientBounds) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast le_iterate_succ_of_le_tensorPow g s.1 11 (le_trans (le_trans (by nlinarith) (AlgebraicHeight.square_le_bound _)) (AlgebraicHeight.scale_le_level_bound _))
  have e2 := (norm_action_le (y := act2 γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (everyAtom.algebraic_height_properties _ _ (K.P.height_bound_map (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have coeffSum := exp_neg_mul_le_of_div_pow_le (routing_lower_bound hJMem (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (logT.mapsTo2 c1.1 tr.1)).1.trans (mul_pow_le_exp (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (hOneLeIterate _)
  refine (exp_le_exp.2 (neg_le_neg ((neg_one_zpow_mul_self3 (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (hSystem.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (coeffSum.trans_eq (Lattice5.ratioSum_congruence_invariant (standardProductBasis C) m hγ))
  exact_mod_cast (le_iterate_succ_of_le_tensorPow g s.1 (11 + 1) ((AlgebraicHeight.twice_pow_le le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (AlgebraicHeight.scale_le_level_bound _))).trans (iterate_le_of_scale_le g l)

end PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds
