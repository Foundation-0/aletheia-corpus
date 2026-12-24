/- Reading edition
Proves that bounded polynomial vanishing tests determine fiber degree and distinct root
count, and constructs growth functions for arbitrary and bounded parameters.
-/

import P.SpecialPoints.Z.ZetaCoefficientPolynomialCalculus
import P.SpecialPoints.R.RootCountTransferViaDeterminants
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.PolynomialFiberBounds
open MvPolynomial AlgebraicHeight
open scoped Classical

theorem proj : FiberDegreeAndRootCountInvariance := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.le_iterate_succ_of_tower_bound (j := 1) b (le_trans (by nlinarith) (square_le_bound R))
  have z := q.lift_bound o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ scale2^[3] (scale2^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.le_iterate_succ_of_tower_bound (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply scale2 3 3 _).ge)
  have v := u.trans (ground_le_iterated_scale 3 _)
  generalize scale2^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ scale2 (scale2 (scale2 L)), x ≤ F^[2] R := w
  have hConjMono := fun i => (z.option_equiv_left_coeff i).mono le_rfl (scale_le_level_bound L)
  have hConjNoneMono := fun i => ((z.pderiv2 none).option_equiv_left_coeff i).mono le_rfl (val_prod_le_add le_rfl (show R ≤ L by omega))
  have d : (eval2 Q p).degree = (eval2 Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, specialize_coeff, specialize_coeff, Ne, Ne,
      h _ ((hConjMono i).to_uniform_bound (o.le 2 R) (w _ ((scale_le_level_bound _).trans (scale_le_level_bound _))))])
  have n : eval2 Q p = 0 ↔ eval2 Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : eval2 Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, isDefinable ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → eval2 Q x ≠ 0 → eval2 Q y ≠ 0 →
      ∀ k ≤ R, (eval2 Q x).roots.toFinset.card ≤ k → (eval2 Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := derivative_generic_fiber Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ scale2 L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (scale_le_level_bound L)
    simp only [generic_fiber_eq_map_option_equiv_left] at e n n' ⊢
    exact root_count_le_of_det_vanishing (HasBoundedPolynomialLift ζ R (scale2 L)) .zero13 hConjMono hConjNoneMono (e x) (e y) (fun M m => h _ ((HasBoundedPolynomialLift.det m).to_uniform_bound
      (w _ ((val_prod_le_add c (le_trans (by omega) (scale_le_level_bound L))).trans (scale_le_level_bound _)))
      (w _ (val_prod_le_add ((Nat.factorial_le c).trans (factorial_le_tensorPow _)) (twice_pow_le (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (eval2 Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((specialize_natDegree_le Q x).trans q.indexWeight))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem exists_growth_function : existsAdmissibleGrowth := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, SizeAtMost2 R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := finite_bounded_zeta_polys (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (isDefinable.of_bounded_coeffs (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem ack_growth_of_bounded_parameters : algebraicAdmissibleGrowth := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ scale2^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := iterate_le_A_one_of_large (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast Setup6.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((square_le_bound x).trans (tensor_pow_monotone h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => Setup6.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨Setup6.standardProductBasis (l.trans le_add_self), fun i => (K.EqualityExpansion.algebraic_height_properties R _ (a i)).1.trans (g 0 R (le_add_self.trans (ground_le_iterated_scale _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold ScaleAtLeast65536 at b; omega
  have q := (boundedPoly_bind (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => boundedPoly_C (alg_bound_mono (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact of_int_cast_abs_le ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.EqualityExpansion.algebraic_height_properties _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end PureShimuraBounds2.HeightSizeComparisons.PolynomialFiberBounds
