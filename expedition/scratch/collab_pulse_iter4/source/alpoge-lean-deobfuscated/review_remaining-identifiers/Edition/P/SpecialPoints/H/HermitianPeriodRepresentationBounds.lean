/- Reading edition
Bounds Galois conjugates, block and diagonal matrices, real and imaginary parts, and
matrix inverses, then assembles bounded period representations for data with compatible
Hermitian structures.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.R.RationalSymplecticComplexStructures

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepBounds
open PureShimura2 Matrix PureShimuraBounds2.AlgebraicHeight PureShimura2.L PureShimura2.Top.U
open PureShimura2.LT.M (GaloisTraceDual DegreeCompatible hFirstEq ExponentVector exists_rational_complex_structure exists_symplectic_complex_structure2 exists_real_subfield small_integral_kernel_rank_bound eq_sum_single map_eq_sum_single ad_single_single block_diag_commutator_sum block_diag_mem_symplectic)
open PureShimura2.Lie (IsSpecialPoint)
open PureShimura2.Top (TriBits)
open PureShimuraBounds2.K.everyAtom (coordinate_height_transfer)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : TriBits} {L : LieLattice2 n}

theorem height_bound_automorph (s : IsIntegralAutomorph) {x : ℂ} (h : flagWeightsSatisfy R x) : flagWeightsSatisfy R (s x) := height_bound_map s.toRingHom h
theorem from_blocks_bounded [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : Condition R a) (q : Condition R b)
    (r : Condition R c) (s : Condition R d) : Condition R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem diagonal_bounded [CommRing K] (b : ScaleAtLeast65536 R) {d : ι → K} (h : IsIrreducibleClosed R d) : Condition R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, bounded_zero3 (b2 b)]
section
variable (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R)
include g b
theorem re_bounded {z : ℂ} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy (F R) z.re := alg_bound_mono ((coordinate_height_transfer.2.2 R z b).1 h (0 : Fin 2)) (ack_le_ground g R)
theorem im_bounded {z : ℂ} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy (F R) z.im := alg_bound_mono ((coordinate_height_transfer.2.2 R z b).1 h (1 : Fin 2)) (ack_le_ground g R)
theorem inv_bounded [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : Condition R M) : Condition (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact height_bound_mul (F := F) g (exists_model_with_given_periods (F := F) g b) (bounded_inv (height_bound_det (F := F) g b c h)) (height_bound_det (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [height_bound_single_one b _ _, h p q])
theorem rat_bounded_of_symplectic_mul {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : Condition R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : ReducedFourVertexData (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine bound_of_injective_map (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := alg_bound_mono (h (.inr i) j) (self_le_ground (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := height_bound_neg (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem exponent_vector_bounded (K : GaloisTraceDual E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : Condition R β)
    (q : IsIrreducibleClosed R d) (r : Condition R N) (e : ExponentVector K β d N X) : ReducedFourVertexData (F^[6] R) X := by
  refine rat_bounded_of_symplectic_mul (F := F) g (large_growth_iterate g b 5) ?_
  rw [e]
  exact fun i j => re_bounded (F := F) g (large_growth_iterate g b 4) (matrix_height_bound_sum (F := F) g (large_growth_iterate g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    matrix_height_bound_mul (F := F) g (large_growth_iterate g b 2) (c.trans (up g R 0 2)) (matrix_height_bound_mul (F := F) g (large_growth_iterate g b 1) (c.trans (up g R 0 1))
      (fun i j => alg_bound_mono (height_bound_map (starRingEnd ℂ) (height_bound_automorph (K.s t) (p j i))) (up g R 0 1))
      (matrix_height_bound_mul (F := F) g b c (diagonal_bounded b fun i => height_bound_automorph (K.s t) (q i)) fun i j => height_bound_automorph (K.s t) (r i j)))
      fun i j => alg_bound_mono (height_bound_automorph (K.s t) (p i j)) (up g R 0 2)) i j)
theorem exists_bounded_period_representation [Nonempty ι] {J : Vec2 n ℝ} (Q : DegreeCompatible L J E ι) (cm : IsSpecialPoint E) {E' : TriBits} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : GaloisTraceDual E')
    (k1_2 : K.d ≤ R) (k2 : IsIrreducibleClosed R K.a) (hLower8 : IsIrreducibleClosed R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (map_four_eq_zero : flagWeightsSatisfy R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', flagWeightsSatisfy R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (hIndexJ : IsIrreducibleClosed R J) (s : boundedWeightRepresentation R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : HermitianTransfer.PeriodRepresentation L J g m,
      (∀ i, ReducedFourVertexData (F^[9] R) (c.ρ i)) ∧ (∀ i, ReducedFourVertexData (F^[9] R) (c.z i)) ∧ IsIrreducibleClosed (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, hGamma, β, hBetaProp, hBetaSpec, hBetaAux, u, w, hUWProp, hUWExists, hUWAux⟩, a, b', c, d, e⟩ := exists_rational_complex_structure K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.partitionEntropy
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.fiberPerm (Pi.single k 1)) fun σ => by
      simpa only [map_eq_sum_single Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, permutationTags] using Q.third_joint_of_generation_and_bounds σ
  obtain ⟨τ, p, q⟩ := small_integral_kernel_rank_bound (e _ rfl).1 (e _ rfl).2
  have sd : IsIrreducibleClosed (F^[2] R) fun p => δ * γ * Q.h p := fun p => height_bound_mul (F := F) g (exists_model_with_given_periods (F := F) g b) (height_bound_mul (F := F) g b map_four_eq_zero hGamma) (alg_bound_mono (s.2.1 p) (self_le_ground (F := F) g R))
  have sβ : Condition (F^[3] R) β := fun p j => by
    rcases hBetaProp p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact bounded_zero3 (b2 (large_growth_iterate g b 3))
    · exact alg_bound_mono (k2 k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact height_bound_mul (F := F) g (large_growth_iterate g b 2) (alg_bound_mono (height_bound_neg (F := F) g b (hLower8 k)) (up g R 1 2)) (bounded_inv (sd q))
  have sz := fun N X (r : Condition (F^[1] R) N) => exponent_vector_bounded g (large_growth_iterate g b 3) K (k1_2.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, k1_2.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.eq_zero_of_rep_rat_cast ((eq_sum_single _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, eq_sum_single]; simp only [ad_single_single, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (self_le_ground (F := F) g R)) (hBetaSpec i),
    fun i => sz _ _ (diagonal_bounded (exists_model_with_given_periods (F := F) g b) fun _ => height_bound_mul (F := F) g b map_four_eq_zero (k2 i)) (hBetaAux i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 k1_2).trans (show _ ≤ scale2 R by nlinarith [square_le_bound R])).trans ((tensor_pow_iterate_le_growth g b (k := 1)).trans (up g R 1 9))
  have huIterProp : IsIrreducibleClosed (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := hUWExists v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : flagWeightsSatisfy (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := height_bound_sum_mul (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => height_bound_map Complex.ofRealHom (hIndexJ k))
        fun k => height_bound_automorph (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact height_bound_add (F := F) g (exists_model_with_given_periods (F := F) g b) this this
    have o : flagWeightsSatisfy (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [height_bound_one (large_growth_iterate g b 3), height_bound_neg (F := F) g (large_growth_iterate g b 2) (height_bound_one (large_growth_iterate g b 2))]
    have := height_bound_sub (F := F) g (large_growth_iterate g b 3) (im_bounded (F := F) g (large_growth_iterate g b 2) l) o
    rw [y'] at this
    simpa using this
  have hwProp : IsIrreducibleClosed (F R) w := fun v => by
    have := im_bounded (F := F) g b (height_bound_automorph (K.s v) map_four_eq_zero)
    rw [hUWProp] at this
    simpa using this
  show flagWeightsSatisfy _ (t k)
  rw [hUWAux]
  exact alg_bound_mono (re_bounded (F := F) g (large_growth_iterate g b 7) (height_bound_sum_mul (F := F) g (large_growth_iterate g b 6) (((Finset.card_fin _).trans_le k1_2).trans (up g R 0 6))
    (fun v => alg_bound_mono (height_bound_automorph (K.s v) (hLower8 k)) (up g R 0 6)) fun v => height_bound_map Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      height_bound_mul (F := F) g (large_growth_iterate g b 5) (height_bound_neg (F := F) g (large_growth_iterate g b 4) (huIterProp v)) (bounded_inv (alg_bound_mono (hwProp v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem hCompact2 (l : BoxRow R L) (h : 0 ∈ periodPoints2 L) : ∃ c : HermitianTransfer.PeriodRepresentation L 0 n 1,
    (∀ i, ReducedFourVertexData (F^[7] R) (c.ρ i)) ∧ (∀ i, ReducedFourVertexData (F^[7] R) (c.z i)) ∧ IsIrreducibleClosed (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := exists_symplectic_complex_structure2 (Q := -killingMatrix2 L ℚ) (by
    have := h.2
    rw [ad_zero, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [killingMatrix2])
  have s : ∀ x : Vec2 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_sum, ad_smul]
  have o : Condition (F^[7] R) (0 : SquareMatrix n ℚ) := fun _ _ => bounded_zero3 (b2 (large_growth_iterate g l.1 7))
  have k : Condition (F^[4] R) (-killingMatrix2 L ℚ) := fun i j => height_bound_neg (F := F) g (large_growth_iterate g l.1 3) (matrix_height_bound_killing g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (eq_zero_of_ad_eq_zero h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => block_diag_commutator_sum (by rw [← ad_bracket_eq_commutator, s]; simp only [ad_single_single]), fun i => block_diag_mem_symplectic _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_skew_killing, neg_zero]), fun _ => rfl⟩, c, by simpa [Siegel2.isComplexStructureAt] using d⟩, fun i =>
    from_blocks_bounded ((matrix_height_bound_ad (F := F) g l (height_bound_single_one l.1 i)).mono (up g R 1 7)) o o fun p q =>
      alg_bound_mono (height_bound_neg (F := F) g (exists_model_with_given_periods (F := F) g l.1) (matrix_height_bound_ad (F := F) g l (height_bound_single_one l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => height_bound_one (large_growth_iterate g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show Condition _ z
    rw [e]
    exact from_blocks_bounded o (fun p q => height_bound_neg (F := F) g (large_growth_iterate g l.1 6) (inv_bounded (F := F) g (large_growth_iterate g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem cast_val_of_dvd (h : DominatesIterates F G) (exists_galois_basis : BoundedNumberFieldAndConjugates F) (shifted_power_root_bound : boundedAbelianWeightRepresentation F) : PeriodRepresentationOfChartBounds G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := bounded_datum_iff_lattice_and_point.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ periodPoints2 D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := hCompact2 g l m
    exact ⟨_, l.2.1.trans (h.iterate_le_dominating_scale R 0), _, (b2 b).trans (h.iterate_le_dominating_scale R 0), c, fun i => Condition.mono (h.iterate_le_dominating_scale R 7) (p i), fun i => Condition.mono (h.iterate_le_dominating_scale R 7) (q i),
      s.mono (h.iterate_le_dominating_scale R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := shifted_power_root_bound D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := exists_real_subfield E
  obtain ⟨sF, ⟨α, hAlphaProp, hAlphaCond, hAlphaSpec, hAlphaAux⟩, -⟩ := (exists_galois_basis R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, k1_2, k2, hLower8⟩, sg, -⟩ := exists_galois_basis (F R) E' (exists_model_with_given_periods (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, hkSpec, c, p1, p2, hcSpec⟩ := exists_bounded_period_representation g (large_growth_iterate g b 2) Q cm hF K k1_2 k2 hLower8 hAlphaProp hAlphaSpec (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (hAlphaAux starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (alg_bound_mono hAlphaCond u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.iterate_le_dominating_scale R 11
  exact ⟨m, m1.trans v, k, hkSpec.trans v, c, fun i => Condition.mono v (p1 i), fun i => Condition.mono v (p2 i), hcSpec.mono v⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepBounds
