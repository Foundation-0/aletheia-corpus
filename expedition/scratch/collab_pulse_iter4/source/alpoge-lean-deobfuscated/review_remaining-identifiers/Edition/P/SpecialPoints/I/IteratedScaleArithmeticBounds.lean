/- Reading edition
Shows Ackermann levels are dominated by iterates of a growth function and bounds sums,
differences, products, dot products, powers and matrix powers of bounded numbers under
iteration.
-/

import P.SpecialPoints.G.GaloisEquivariantCharacters
import P.PureShimura.T.TorsionRigidityGeneratorChain
import P.SpecialPoints.G.GrowthBoundInputConsequences

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.AlgebraicCoordinateCalculus
open PureShimura2 PureShimura2.hasTranslationInvariantSize Matrix Finset Polynomial PureShimuraBounds2.AlgebraicHeight
variable {F G : Sc} {R n a c : ℕ} (g : MonotoneWithAckermannLowerBound F)
include g

theorem ack_le_iterate (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]; exact (g.le _).trans (g.mono ih)
omit g in
theorem intStep (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : ScaleAtLeast65536 R)
include b
omit g in
theorem weight_natCast_of_le {K : Type} [CommRing K] (l : c ≤ R) : flagWeightsSatisfy R (c : K) := by
  simpa using of_int_cast_abs_le (K := K) (c := c) (R := R) (by simpa using l) (b2 b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem segmentProfile (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (val_prod_le_add h h').trans ((tensor_pow_iterate_le_growth g (large_growth_iterate g b j) (k := 1)).trans (intStep j))
theorem pow_le_iterate_succ5 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (twice_pow_le (le_add_right h) (le_add_right h')).trans ((tensor_pow_iterate_le_growth g (large_growth_iterate g b j) (k := 1)).trans (intStep j))
theorem bracket2 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (add_le_ground g (large_growth_iterate g b j) h h').trans (intStep j)
theorem add_bounded_iter (h : flagWeightsSatisfy (F^[j] R) x) (h' : flagWeightsSatisfy (F^[j] R) y) : flagWeightsSatisfy (F^[j + 1] R) (x + y) := alg_bound_mono (height_bound_add g (large_growth_iterate g b j) h h') (intStep j)
theorem sub_bounded_iter (h : flagWeightsSatisfy (F^[j] R) x) (h' : flagWeightsSatisfy (F^[j] R) y) : flagWeightsSatisfy (F^[j + 1] R) (x - y) := alg_bound_mono (height_bound_sub g (large_growth_iterate g b j) h h') (intStep j)
theorem prod_bounded_iter (l : #s ≤ F^[j] R) (h : IsIrreducibleClosed (F^[j] R) u) : flagWeightsSatisfy (F^[j + 1] R) (∏ i ∈ s, u i) :=
  alg_bound_mono (height_bound_prod g (large_growth_iterate g b j) l fun i _ => h i) (intStep j)
theorem dot_bounded_iter (l : #s ≤ F^[j] R) (h : IsIrreducibleClosed (F^[j] R) u) (h' : IsIrreducibleClosed (F^[j] R) v) : flagWeightsSatisfy (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  alg_bound_mono (height_bound_sum_mul g (large_growth_iterate g b j) l h h') (intStep j)
theorem pow_bounded_iter (h : flagWeightsSatisfy (F^[j] R) x) (l : c ≤ F^[j] R) : flagWeightsSatisfy (F^[j + 1] R) (x ^ c) := by
  have := prod_bounded_iter g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem zpow_bounded_iter {x : ℂ} {z : ℤ} (h : flagWeightsSatisfy (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : flagWeightsSatisfy (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact pow_bounded_iter g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact bounded_inv (pow_bounded_iter g b j h (by simpa using l))
end
theorem matrix_pow_bounded (l : n ≤ R) {M : SquareMatrix n ℚ} (h : Condition R M) (l' : c ≤ R) : Condition (F^[2] R) (M ^ c) := by
  have B := exists_model_with_given_periods g b
  have : ∀ k, Condition (scale2^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [height_bound_one B, bounded_zero3 (b2 B)]
    | succ k ih =>
      have e := (self_le_ground g R).trans (ground_le_iterated_scale (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact bounded_sum4 ((card_fin n).trans_le (l.trans (e.trans (ground_le_iterated_scale 4 _)))) fun t _ => bounded_mul6 (ih i t) (alg_bound_mono (h t j) e) ((b2 b).trans e)
  have e : 32 * c ≤ F R := (val_prod_le_add (b2 b) l').trans (tensor_pow_iterate_le_growth g b (k := 1))
  exact (this c).mono ((iterate_le_A_one_of_four_mul_le (R := F R) (by omega)).trans ((ack_le_ground g (F^[1] R)).trans (intStep 1)))

theorem ratIndicator (l : n ≤ R) {M : SquareMatrix n ℚ} (h : Condition R M) : ∃ P : ℚ[X], ReducedFourVertexData (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (minpolyRootSet M) ∧
    ∀ x ∈ minpolyRootSet M, aeval x P ≠ 0 ∧ ∀ y ∈ minpolyRootSet M, x + y ∈ minpolyRootSet M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := large_growth_iterate g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, minpolyRootSet M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have hIntegralT : ∀ t : Λ, flagWeightsSatisfy (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, hZSpec⟩ := exists_eigenvector2 M (e.ge t.2)
    exact alg_bound_mono (baseKernel.norm_charpoly_root_le b ((Fintype.card_fin n).trans_le l) (h.map _) z0 hZSpec) ((monotone_A (by omega) R).trans (ack_le_iterate g 5 R))
  have hALe : A 1 (F^[2] R) ≤ F^[3] R := (ack_le_ground g _).trans (intStep 2)
  obtain ⟨u, u1, χ, c1, c2, hChiSpec⟩ := exists_equivariant_multiplicative_map Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, hXInt⟩, hXSpec⟩ := (K.everyAtom.bounded_integral_kernel Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact has_bounded_coords_iff.2 fun i => sub_bounded_iter g b 1 (add_bounded_iter g b 0 (height_bound_single_one b p i) (height_bound_single_one b q i)) (height_bound_single_one (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (b2 (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have hNumEq : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (hXInt i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => hXSpec ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← hNumEq p, ← hNumEq q, ← hNumEq r] at this
        exact_mod_cast this.symm
      · have := (hXInt i).2
        rw [← hNumEq i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← hNumEq a, ← hNumEq a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (segmentProfile g b 6 (pow_le_iterate_succ5 g b 5 (bracket2 g b 4 (segmentProfile g b 3 (b2 (B 3)) hALe) (b2 (B 4))) (lc.trans (up g R 0 5)))
      ((segmentProfile g b 3 hALe hALe).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (segmentProfile g b 10 ((segmentProfile g b 0 lc lc).trans (up g R 1 10))
    (bracket2 g b 9 (segmentProfile g b 8 (lc.trans (up g R 0 8)) (bracket2 g b 7 le_rfl le_rfl)) (b2 (B 9))))
  obtain ⟨P, hP⟩ := lagrangeInterpolant (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have hMonic := minpoly.monic (isIntegral_rat_matrix M)
  obtain ⟨y, hYBound, y2⟩ := (linear_systems_have_bounded_solutions g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((bracket2 g b 0 l (b2 b)).trans (up g R 1 14)))
    (fun t k => alg_bound_mono (pow_bounded_iter g b 5 (hIntegralT t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, hKLe, hKSpec⟩ := (hChiSpec t t.2).1
      beta_reduce
      rw [hKSpec]
      exact prod_bounded_iter g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => zpow_bounded_iter g b 12
        (add_bounded_iter g b 11 (weight_natCast_of_le (B 11) u1) (alg_bound_mono (hIntegralT s) (up g R 5 11))) ((hKLe s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P hMonic).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun hYBound ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (hChiSpec s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (hChiSpec s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact dot_bounded_iter g b 15 ((card_fin _).trans_le ((bracket2 g b 0 l (b2 b)).trans (up g R 1 15))) (y2.mono (intStep 14)) fun k =>
    alg_bound_mono (matrix_pow_bounded g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem sector_and_auxiliary_inputs (h : DominatesIterates F G) : BoundedTorusPolynomialGenerator G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine torsion_rigidity_chain D 𝔱 x m (IsIrreducibleClosed (F^[5] R)) (ReducedFourVertexData (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [height_bound_one (b.trans (h.iterate_le_dominating_scale R 0)), bounded_zero3 ((b2 b).trans (h.iterate_le_dominating_scale R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | IsIrreducibleClosed R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | IsIrreducibleClosed R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, hUSpec⟩ := card_avoiding_permutations_bound ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (segmentProfile g b 2 (c.trans (bracket2 g b 1 (segmentProfile g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, hUSpec⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dot_bounded_iter g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => pow_bounded_iter g b 3 (weight_natCast_of_le (large_growth_iterate g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => alg_bound_mono ((v1 k).2 i) (up g R 0 4)
  · exact (ratIndicator g (large_growth_iterate g b 6) (l.trans (up g R 0 6)) ((matrix_height_bound_ad g (s.mono (up g R 0 5)) ha).mono (intStep 5))).imp fun P p =>
      ⟨Condition.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.iterate_le_dominating_scale R _)) p.1, p.2⟩

end PureShimuraBounds2.LatticeExpressionJoinBound.AlgebraicCoordinateCalculus
