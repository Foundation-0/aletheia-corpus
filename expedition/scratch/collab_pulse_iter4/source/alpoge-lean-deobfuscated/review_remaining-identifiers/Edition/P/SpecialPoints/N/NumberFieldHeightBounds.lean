/- Reading edition
Bounds arithmetic in number fields along a scale chain, finding primitive generators,
coordinate data, sign-prescribed integer combinations, real subfields and anti-invariant
elements, assembling the number field bound statement.
-/

import P.SpecialPoints.N.NumberFieldIntegralityStatements
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.B.BoundedPrimitiveElementForAlgebraicSets
import P.PureShimura.T.ToolkitAndPeriodRepresentations
import P.PureShimura.S.SpecialUnitaryAlgebraCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
open PureShimura2 Matrix Finset AlgebraicHeight K K.P Module IntermediateField
open PureShimura2.Lie (IsSpecialPoint)
open PureShimura2.Top (TriBits)
open PureShimura2.LT.M (GaloisTraceDual)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : flagWeightsSatisfy (s.affineLineGrading i) x) (l : i ≤ j := by omega) : flagWeightsSatisfy (s.affineLineGrading j) x := alg_bound_mono h (s.up l)
theorem segmentProfile (h : flagWeightsSatisfy (s.affineLineGrading j) x) (h' : flagWeightsSatisfy (s.affineLineGrading j) y) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (x * y) := alg_bound_mono (bounded_mul6 h h' (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))) (s.intStep j 4)
theorem bracket2 (h : flagWeightsSatisfy (s.affineLineGrading j) x) (h' : flagWeightsSatisfy (s.affineLineGrading j) y) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (x + y) := alg_bound_mono (bounded_add4 h h' (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))) (s.intStep j 4)
theorem scaleChain {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.affineLineGrading j) (h : ∀ a ∈ t, flagWeightsSatisfy (s.affineLineGrading j) (f a)) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (∑ a ∈ t, f a) :=
  alg_bound_mono (bounded_sum4 c h) (s.intStep j 4)
theorem traceOrthogonalCenter {c : ℤ} (h : |c| ≤ s.affineLineGrading j) : flagWeightsSatisfy (s.affineLineGrading j) (c : ℂ) := of_int_cast_abs_le h (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))
theorem natCast_has_bounded_annihilator {c : ℕ} (h : c ≤ s.affineLineGrading j) : flagWeightsSatisfy (s.affineLineGrading j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ traceOrthogonalCenter (by simpa using h)
theorem weight_one : flagWeightsSatisfy (s.affineLineGrading j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ natCast_has_bounded_annihilator (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))
theorem hUnitPoint : flagWeightsSatisfy (s.affineLineGrading j) (0 : ℂ) := bounded_zero3 (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))
theorem hbStep (h : flagWeightsSatisfy (s.affineLineGrading j) x) (h' : flagWeightsSatisfy (s.affineLineGrading j) y) : flagWeightsSatisfy (s.affineLineGrading (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using bracket2 (up h) (segmentProfile (traceOrthogonalCenter (c := -1) (by simpa using eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j) (k := 1))) h')
theorem intStep {R : ℕ} (h : flagWeightsSatisfy R x) : flagWeightsSatisfy R (star x) := height_bound_map (starRingEnd ℂ) h
theorem weight_pow {n : ℕ} (h : flagWeightsSatisfy (s.affineLineGrading j) x) (c : n ≤ s.affineLineGrading j) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (x ^ n) := by
  simpa using alg_bound_mono (bounded_prod3 (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.intStep j 4)
end
variable {F G : Sc} {R : ℕ} {E : TriBits}
theorem fin (h : DominatesIterates F G) (b : ScaleAtLeast65536 R) (j : ℕ) (l : j ≤ 99 := by omega) : (scaleOfGrowthBound h.1 b).affineLineGrading j ≤ G R := ((scaleOfGrowthBound h.1 b).up l).trans (h.2 R)
theorem leading_block_matrix_bound (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : A 1 R ≤ F R := aLeM g (j := 1) (n := 1) (by omega) R
theorem IsBoundedIntegral.up {R' : ℕ} (h : IsBoundedIntegral R E) (l : R ≤ R') : IsBoundedIntegral R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, alg_bound_mono a.2 l⟩)

theorem gen (b : ScaleAtLeast65536 R) (h : IsBoundedIntegral R E) : ∃ ζ, flagWeightsSatisfy (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, hOneLeZ2, dvd_of_hat_eq_zero, hAdjoinEq5, -, hGen14⟩ := AuxiliaryGaloisFields.bounded_primitive_element EqualityExpansion.algebraic_height_properties R {z ∈ E | flagWeightsSatisfy R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | flagWeightsSatisfy R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at hAdjoinEq5 hGen14
  have : FiniteDimensional ℚ E := hAdjoinEq5 ▸ adjoin.finiteDimensional dvd_of_hat_eq_zero.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, hOneLeZ2, dvd_of_hat_eq_zero, hAdjoinEq5, inferInstance, hGen14.1⟩
theorem exists_coordinates_of_basis [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : GaloisTraceDual E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (Siegel2.F.complex_extensions_and_independence E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem exists_int_combo_with_signs {X : ℕ} (K : GaloisTraceDual E) (d : K.d ≤ X) (a : IsIrreducibleClosed X K.a) (b : IsIrreducibleClosed X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (scale2 (scale2 X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.exists_real_coeffs_for_embeddings re ε
  have hEmbeddingNormBound : ∀ t z, flagWeightsSatisfy X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (EqualityExpansion.algebraic_height_properties X _ (height_bound_map (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have hAbsCBound : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact hEmbeddingNormBound t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have hNPos : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ scale2 X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (square_le_bound X))
    have v : ((scale2 X : ℝ) + 2) * (scale2 X + 2) ≤ scale2 (scale2 X) := by exact_mod_cast square_le_bound (scale2 X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos hNPos] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((hAbsCBound k).trans (by linarith : _ ≤ (scale2 X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (hEmbeddingNormBound t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : MonotoneWithAckermannLowerBound F) (lin : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) {j : ℕ} (h : IsBoundedIntegral ((scaleOfGrowthBound g b).affineLineGrading j) E)
include lin h
theorem exists_galois_basis : ∃ K : GaloisTraceDual E, K.d ≤ (scaleOfGrowthBound g b).affineLineGrading (j + 3) ∧ IsIrreducibleClosed ((scaleOfGrowthBound g b).affineLineGrading (j + 3)) K.a ∧ IsIrreducibleClosed ((scaleOfGrowthBound g b).affineLineGrading (j + 3)) K.b := by
  classical
  obtain ⟨ζ, hOneLeZ2, dvd_of_hat_eq_zero, rfl, _, hGen14⟩ := gen ((scaleOfGrowthBound g b).exists_model_with_given_periods j) h
  have l : A 1 ((scaleOfGrowthBound g b).affineLineGrading j) ≤ (scaleOfGrowthBound g b).affineLineGrading (j + 1) := (leading_block_matrix_bound g _).trans ((scaleOfGrowthBound g b).succ_of_scale_by_q j).ge
  let p := adjoin.powerBasis (K := ℚ) dvd_of_hat_eq_zero.tower_top
  obtain ⟨K, d, a⟩ := exists_coordinates_of_basis (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (hGen14.trans l)
  replace a : IsIrreducibleClosed ((scaleOfGrowthBound g b).affineLineGrading (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (weight_pow (alg_bound_mono hOneLeZ2 l) (i.2.le.trans (hGen14.trans l)))
  refine ⟨K, d.trans (scaleOfGrowthBound g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, hySolution, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((scaleOfGrowthBound g b).exists_model_with_given_periods (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (scaleOfGrowthBound g b).up)) (fun l t => height_bound_map (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [weight_one, hUnitPoint]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.ratio_scalar_descends y k
  replace hySolution : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun hySolution
  simp only [hySolution, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((scaleOfGrowthBound g b).succ_of_scale_by_q (j + 2)).symm ▸ bound_of_injective_map (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem signOf (K : GaloisTraceDual E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := exists_galois_basis g lin b h
  choose c hc using fun t => K.cast_val_of_dvd (K'.s t)
  obtain ⟨q, hqBound, hqApprox⟩ := exists_int_combo_with_signs K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, scaleChain (by simpa using d.trans (scaleOfGrowthBound g b).up) fun k _ => segmentProfile (traceOrthogonalCenter ((hqBound k).trans (Int.ofNat_le.2 ((scaleOfGrowthBound g b).intStep _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.cast_val_of_dvd (K.s t)
  obtain rfl : t = c u := GaloisTraceDual.huSpec3 fun x v => (e x v).trans (hc u x v)
  have := hqApprox u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : IsSpecialPoint E)
include cm
theorem progression2 (E' : TriBits) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : IsBoundedIntegral ((scaleOfGrowthBound g b).affineLineGrading (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := exists_galois_basis g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.star_mem_of_cm cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, bracket2 (a k) (intStep (a k))⟩)
theorem sum_product_of_injective_placement : ∃ θ ∈ E, flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → LT.A.Place2 E σ ρ) ∧
    ∃ T : Finset IsIntegralAutomorph, #T ≤ (scaleOfGrowthBound g b).affineLineGrading (j + 7) ∧ (∀ ρ : IsIntegralAutomorph, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.exists_real_subfield E
  have h' := progression2 g lin b h cm E' e
  obtain ⟨K, d, -⟩ := exists_galois_basis g lin b h'
  obtain ⟨θ, hOneLeZ2, dvd_of_hat_eq_zero, hAdjoinEq5, -⟩ := gen ((scaleOfGrowthBound g b).exists_model_with_given_periods _) h'
  have m : θ ∈ E' := hAdjoinEq5 ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (hAdjoinEq5.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (alg_bound_mono hOneLeZ2 ((leading_block_matrix_bound g _).trans ((scaleOfGrowthBound g b).succ_of_scale_by_q _).ge)), dvd_of_hat_eq_zero, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.cast_val_of_dvd ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (GaloisTraceDual.huSpec3 (k _ _ w))
theorem exists_scalar_mul_integral_poly : ∃ α ∈ E, flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : IsIntegralAutomorph, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := exists_galois_basis g lin b h
  obtain ⟨θ, hThetaCondition, hThetaAux, -, hFirstTerm2, hMulLe2, -⟩ := sum_product_of_injective_placement g lin b h cm
  have scaleChain := fun x => LT.A.star_mem_of_cm cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (scaleChain _ (K.mem k).1), by simp, hbStep (a k) (intStep (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem hThetaCondition (_root_.natCast_mem E N)), segmentProfile (up d3) (bracket2 hThetaAux (natCast_has_bounded_annihilator ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((val_prod_le_add d d).trans (((scaleOfGrowthBound g b).intStep _ 1).trans (scaleOfGrowthBound g b).up))))), by simp [d2, hFirstTerm2], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.cast_val_of_dvd σ) (K.cast_val_of_dvd τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ hThetaCondition, ← p' δ d1, ← p' θ hThetaCondition, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := hMulLe2 σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (scaleChain x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (scaleChain x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem number_field_bounds (h : DominatesIterates F G) (lin : BoundedLinearSystemSolutions F) : BoundedNumberFieldAndConjugates G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : IsBoundedIntegral ((scaleOfGrowthBound h.1 b).affineLineGrading 0) E := u
  refine ⟨f, d.trans ((leading_block_matrix_bound h.1 R).trans (fin h b 1)), (exists_galois_basis h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => alg_bound_mono (k.2.1 i) (fin h b _),
    fun i => alg_bound_mono (k.2.2 i) (fin h b _)⟩, fun K w p q => (signOf h.1 lin b u K w p q).imp fun x k => ⟨k.1, alg_bound_mono k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => IsBoundedIntegral.up (progression2 h.1 lin b u cm E' e) (fin h b _), (exists_scalar_mul_integral_poly h.1 lin b u cm).imp fun x k => ⟨k.1, alg_bound_mono k.2.1 (fin h b _), k.2.2⟩,
      (sum_product_of_injective_placement h.1 lin b u cm).imp fun x ⟨hPlacement, hAlgBound, hLower, hFirstTerm, hMulLe, T, hLeMulLeft, hTBound⟩ => ⟨hPlacement, alg_bound_mono hAlgBound (fin h b _), hLower, hFirstTerm, hMulLe, T, hLeMulLeft.trans (fin h b _), hTBound⟩⟩⟩

theorem bounded_of_bounded_mul : BoundedFrameMatrixExists := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.isUnit_det2] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, bounded_zero3 (eq_zero_of_zsmul_eq_zero b)]
  · rw [of_apply]; split_ifs; exacts [v _, bounded_zero3 (eq_zero_of_zsmul_eq_zero b)]
end PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
