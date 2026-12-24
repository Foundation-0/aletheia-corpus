/- Reading edition
Proves that cell projections scale vectors by N on their subspace, bounds their entries
quadratically in N, and shows rational sl2 frames determine points uniquely and transform
under lattice actions.
-/

import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.Siegel.L.LieCentralizerBoundsAndConjugation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.EffectiveHeightBounds4
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.HeightBoundedSubspaces
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat twisted_killing_pairing_eq)
open Siegel2 (intMatrixToReal2)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 pair2 gradedProjector count2)
variable {n : ℕ} {D : Datum2} {U W : RationalSubspace D.n} {x y w z : Vec2 D.n ℝ} {N : ℕ} {v : SquareMatrix D.n ℤ} {t : Vec2 D.n ℤ} {γ : IntGL D.n}

theorem int_to_real_trace (A : SquareMatrix n ℤ) : (intMatrixToReal2 A).trace = (A.trace : ℤ) := by simp [trace, intMatrixToReal2]
theorem mul_le_of_factor_bounds2 {A B : SquareMatrix n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := ThetaMatrixArithmetic.Z.abs_sum_mul_le_card_mul (h i) fun l => k l j
theorem hyPolar (h : y ∈ D.X) : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef h).1
theorem standardProductBasis (s1 : Siegel2.WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) : IntertwinerEntryBound := fun D P P' c hc => by
  obtain ⟨C, H⟩ := pair2 (κ := Fin D.n) s1 mulVec_eq_zero_of_det_ne_zero hFrame7 hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : IntGL D.n) (Z : SquareMatrix D.n ℝ), intMatrixToReal2 γ.1 * (intMatrixToReal2 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show intMatrixToReal2 γ.1 * intMatrixToReal2 γ⁻¹.1 = 1 from (cast_integral_matrix_inv_products γ).1, one_mul]
    change (intMatrixToReal2 P.1)ᵀ * _ * intMatrixToReal2 P.1 * _ = ((intMatrixToReal2 P'.1)ᵀ * _ * intMatrixToReal2 P'.1 * _)ᵀ
    simp only [intMatrixToReal_mul3, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, hyPolar hx', mul_assoc]
    rw [← mul_assoc (D.twistedKillingForm x), ← e, mul_assoc]) (by
    rw [← intMatrixToReal_mul3, int_to_real_trace, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := mul_le_of_factor_bounds2 (B := P⁻¹.1) (mul_le_of_factor_bounds2 (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (Vec2 n ℝ)} (h : ∀ i, countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)) ∈ W) (w : Vec2 n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [countable_algebraicClosure_rat, matrixCentralizer, Pi.single_apply]; split_ifs <;> simp
theorem hControl5 (v : SquareMatrix n ℤ) (a : Vec2 n ℤ) : intMatrixToReal2 v *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ a)) := by
  funext i; simp [intMatrixToReal2, countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct]
theorem mulVec_mem_of_basis_mem (h : ∀ i, matrixCentralizer (v *ᵥ Pi.single i 1) ∈ W) (w : Vec2 D.n ℝ) : intMatrixToReal2 v *ᵥ w ∈ project2 W :=
  all (W := (project2 W).comap (intMatrixToReal2 v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, hControl5]; exact cast_mem_realSpan (h i)) w
theorem auxNode (o : D.TorsionMatrixCompatibility U y) (m : w ∈ project2 U) (k : ∀ z ∈ project2 U, w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (PrimeFiltrationFamily.twisted_killing_posDef o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, twisted_killing_pairing_eq, k _ (PrimeFiltrationFamily.involution_mulVec_mem_real_span o m), neg_zero] at this
  exact this.false
section
variable (p : D.IsCellProjection U N v)
include p
theorem projection_zero_of_neg_eigenvector : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem weight_polynomial_matrix_bound (w : Vec2 D.n ℝ) : intMatrixToReal2 v *ᵥ w ∈ project2 U := mulVec_mem_of_basis_mem (fun _ => (p.2 _).1) w
theorem two_pow_mono (w : Vec2 D.n ℝ) (hz : z ∈ project2 U) : (intMatrixToReal2 v *ᵥ w) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = N * (w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (killingMatrix2 D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (intMatrixToReal2 v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • countable_algebraicClosure_rat _ - intMatrixToReal2 v *ᵥ _) ⬝ᵥ _ = 0
  rw [hControl5, show ∀ a b : Vec2 D.n ℚ, (N : ℝ) • countable_algebraicClosure_rat a - countable_algebraicClosure_rat b = countable_algebraicClosure_rat ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [countable_algebraicClosure_rat]]
  exact PrimeFiltrationFamily.map_real_span_mem (dotProductBilin ℝ ℝ (countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (Pi.single i 1) - matrixCentralizer (v *ᵥ Pi.single i 1))) ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((PrimeFiltrationFamily.killing_pairing_rat_cast_real _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.TorsionMatrixCompatibility U y)
include o
theorem hStep16 (m : w ∈ project2 U) : intMatrixToReal2 v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (auxNode o (sub_mem (weight_polynomial_matrix_bound p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, two_pow_mono p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem transpose_mul_killingForm_comm : (intMatrixToReal2 v)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * intMatrixToReal2 v := matrix_ext_of_dot_mul_vec fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.twistedKillingForm y *ᵥ intMatrixToReal2 v *ᵥ b) = (intMatrixToReal2 v *ᵥ a) ⬝ᵥ D.twistedKillingForm y *ᵥ intMatrixToReal2 v *ᵥ b := fun a b => by
    rw [twisted_killing_pairing_eq, twisted_killing_pairing_eq, two_pow_mono p a (PrimeFiltrationFamily.involution_mulVec_mem_real_span o (weight_polynomial_matrix_bound p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.twistedKillingForm y *ᵥ b = b ⬝ᵥ D.twistedKillingForm y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hyPolar o.1, dotProduct_comm]
  refine mul_left_cancel₀ (projection_zero_of_neg_eigenvector p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem hAux12 : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : intMatrixToReal2 v * intMatrixToReal2 v = (N : ℝ) • intMatrixToReal2 v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, hStep16 p o (weight_polynomial_matrix_bound p _), smul_mulVec]
  have := gradedProjector (P := (N : ℝ)⁻¹ • intMatrixToReal2 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (projection_zero_of_neg_eigenvector p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (projection_zero_of_neg_eigenvector p), Fintype.card_fin] at this
  rw [← int_to_real_trace, intMatrixToReal_mul3, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (projection_zero_of_neg_eigenvector p).le]
theorem le_of_basis_mem (h : ∀ i, matrixCentralizer (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  cast_mem_realSpan_iff.1 (((project2 W).smul_mem_iff (projection_zero_of_neg_eigenvector p).ne').1 (hStep16 p o (cast_mem_realSpan m) ▸ mulVec_mem_of_basis_mem h _))
end
theorem slotOf {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem exists_cell_projection_bound (smul_of_isIntegral : QuadraticProjectionBound) (P : IntGL D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.IntegralChangeOfBasis P c y → D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U N →
    SpannedByBounded U (C * N ^ 2) ∧ ∃ v, D.IsCellProjection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := smul_of_isIntegral D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => slotOf (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨le_of_basis_mem ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem ad_mulVec_centralizer_eq_zero (a : RationalSlTwoFrame D U t x) : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := a.2 _ a.1 (ad_mulVec_self _)
theorem frame_point_unique (energyBounds : F.SubvarietyBasicProperties) (o : D.TorsionMatrixCompatibility U y) (m : x ∈ D.subspaceSlice U y) (a : RationalSlTwoFrame D U t x) (b : RationalSlTwoFrame D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (matrixCentralizer t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (matrixCentralizer t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat w = 0 := fun w k => b.2 w k.1 (by rw [ad_mul_vec_antisymm, z w k, neg_zero])
  have e := ((energyBounds D ⊥ y (PrimeFiltrationFamily.bot_compatible o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (base_scale_input _ _ _).trans (by
      rw [z u k, z w l, ad_zero, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, PrimeFiltrationFamily.lie_image_span_mono bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := ad_sq_on_pp_eq_neg o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from ad_mulVec_mem_of_generators (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((realSpan_le_iff (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, realSpan_inf.ge ⟨m.2, mem_realSpan_comap_iff.2 ?_⟩⟩).2)
  rw [← ad_rat_cast_real, mulVec_sub, ad_mul_vec_antisymm _ x, ad_mul_vec_antisymm _ y, ad_mulVec_centralizer_eq_zero a, ad_mulVec_centralizer_eq_zero b, sub_self]
  exact zero_mem _
theorem sl_two_frame_map (h : IsAut2 D.L D.y₀ γ) (a : RationalSlTwoFrame D U t x) : RationalSlTwoFrame D (U.map (castMap2 γ).mulVecLin) (γ.1 *ᵥ t) (act2 γ x) := by
  refine ⟨⟨_, a.1, (int_cast_mulVec_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [int_cast_mulVec_rat] at e
  have e' : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, (harm.monoElt (cast_matrix_intertwines_ad h) b (matrixCentralizer t)).trans e, mulVec_zero])
  rw [IsKilledByAd, mulVecLin_apply, PrimeFiltrationFamily.rat_cast_mulVec_real, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]
  exact (harm.monoElt (cast_matrix_intertwines_ad h) x (countable_algebraicClosure_rat b)).symm.trans (by rw [e', mulVec_zero])
theorem twisted_killing_transpose_conj (h : IsAut2 D.L D.y₀ γ) : (intMatrixToReal2 γ.1)ᵀ * D.twistedKillingForm (act2 γ x) = D.twistedKillingForm x * intMatrixToReal2 γ⁻¹.1 := by
  change (hgZero2 ℝ γ)ᵀ * -(killingMatrix2 D.L ℝ * twistMatrix D.L (hgZero2 ℝ γ *ᵥ x)) = -(killingMatrix2 D.L ℝ * twistMatrix D.L x) * hgZero2 ℝ γ⁻¹
  rw [harm.twistMatrix (cast_matrix_intertwines_ad h) (cast_integral_matrix_inv_products γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, cast_matrix_preserves_killing h]
theorem fiberPerm (h : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0) : (intMatrixToReal2 (ad D.L ℤ t))ᵀ * D.twistedKillingForm x = D.twistedKillingForm x * intMatrixToReal2 (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t))) := sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, h, ad_zero])
  have e : intMatrixToReal2 (ad D.L ℤ t) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t)) := by
    rw [ad_rat_cast_real, ad_cast_int]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show intMatrixToReal2 (-ad D.L ℤ t) = -intMatrixToReal2 (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, Datum2.twistedKillingForm, neg_mul_neg, mul_neg,
    ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem hEstimate13 (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (scaleChain : BlockStatementFamily) (bs : IntertwinerEntryBound) :
    hBetaLe5 := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := scaleChain D
  obtain ⟨C1, h1⟩ := exists_cell_projection_bound smul_of_isIntegral P hc
  obtain ⟨baseBound, h2⟩ := exists_cell_projection_bound smul_of_isIntegral P' hc
  obtain ⟨crossBound, h3⟩ := bs D P P' c hc
  obtain ⟨selfBound, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := exists_eval_le_pow ((2 * (C baseBound * .X ^ 2 + C ⌈selfBound⌉₊ * (.X + 1) + C ⌈crossBound⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r hHyp2 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, hySpec, -⟩ := overflow_le_bucket_capacity D U y hHyp2.1
  obtain ⟨N, nb, hNSpec2⟩ := (ha (D.lieCenter U) _ ((ha U _ (h1 U y X r hHyp2.1 d).1).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2).1 y hySpec
  obtain ⟨v, hvSpec⟩ := ((overflow_le_bucket_capacity D _ y hySpec).2.1 N).1 hNSpec2
  obtain ⟨S, S1, hSSpec⟩ := count2 (baseBound * X ^ 2 + ⌈selfBound⌉₊ * (Y + 1) + ⌈crossBound⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : Vec2 D.n ℝ) => ∃ V t, D.TorsionMatrixCompatibility V p ∧ D.IsCellProjection V X (of fun i j => d (0, i, j)) ∧
      RationalSlTwoFrame D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - intMatrixToReal2 (of fun i j => d (2, i, j)) *ᵥ y ∈ project2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, hCond, hSpec⟩ ⟨V', t', b1, b2, first_index_card_le_two_pow_T, hCondPrime, hSpecPrime⟩
    obtain rfl := le_antisymm (le_of_basis_mem a2 a1 fun _ => (b2.2 _).1) (le_of_basis_mem b2 b1 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective D.mem
      (by rw [ad_cast_int, ad_cast_int, hCond, hCondPrime] : ad D.L ℚ (matrixCentralizer t) = ad D.L ℚ (matrixCentralizer t'))) i)
    refine frame_point_unique energyBounds b1 ⟨a1.1, ((project2 V).smul_mem_iff (projection_zero_of_neg_eigenvector hvSpec).ne').1 ?_⟩ a3 first_index_card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hSpec hSpecPrime)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have hxSpec := ((energyBounds D U y hHyp2.1).1 x m).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g hxSpec).1
  obtain ⟨-, v', hvPrimeSpec, b1⟩ := h2 _ _ X r' o' (PrimeFiltrationFamily.projection_level_map_aut g d)
  have p' := sl_two_frame_map g pi
  have b2 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (fiberPerm (ad_mulVec_centralizer_eq_zero p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ γ.1 *ᵥ t = bounded_generated_field_properties D t t := by
      conv_rhs => rw [bounded_generated_field_properties, ← cast_matrix_preserves_killing g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← killing_eq_trace_ad_mul, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have first_index_card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, transpose_mul, mul_assoc, twisted_killing_transpose_conj g, ← mul_assoc, transpose_mul_killingForm_comm hvSpec (overflow_le_bucket_capacity D U x hxSpec).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (matrix_ext_of_dot_mul_vec fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, twisted_killing_pairing_eq, twisted_killing_pairing_eq, PrimeFiltrationFamily.involution_eq_on_centralizer hySpec m.2 (weight_polynomial_matrix_bound hvSpec b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact hAux12 hvSpec hySpec)
  refine hSSpec (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hvPrimeSpec, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1 i j).trans (Nat.cast_le.2 (by omega)), (slotOf (b2 i j)).trans (Nat.cast_le.2 (by omega)),
      (slotOf (first_index_card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := hStep16 hvSpec hySpec hz
    rw [mulVec_sub, auxNode hySpec (weight_polynomial_matrix_bound hvSpec u) fun z k => (two_pow_mono hvSpec u k).trans (mul_eq_zero_of_right _
      (((exists_iterated_contraction D).2 y hHyp2.1.1).2.2 U ((minLie D U y).2 hHyp2).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • intMatrixToReal2 γ.1 *ᵥ x - intMatrixToReal2 (γ.1 * v) *ᵥ y ∈ _
    rw [intMatrixToReal_mul3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem scaleFilter {V : RationalSubspace D.n} (o : D.TorsionMatrixCompatibility U x) (hy : y ∈ D.X) (hm : U ≤ D.partner y) (m : x - y ∈ project2 U) (a : D.IsAdmissibleExtension V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.partner x) : D.IsAdmissibleExtension (U ⊔ V ⊓ commutatorPreimage D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ commutatorPreimage D U U, ∀ u' ∈ U ⊔ V ⊓ commutatorPreimage D U U, ad D.L ℚ u *ᵥ u' ∈ D.partner y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ commutatorPreimage D U U, ∀ u' ∈ V ⊓ commutatorPreimage D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ commutatorPreimage D U U, ∀ u' ∈ U ⊔ V ⊓ commutatorPreimage D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', hePrime, rfl⟩ := Submodule.mem_sup.1 p'
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (mem_commutatorPreimage_iff.1 hePrime.2 c hc)))
      (add_mem (l (neg_mem (mem_commutatorPreimage_iff.1 he.2 c' hc'))) (k e he e' hePrime))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, mem_commutatorPreimage_iff.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(admissible_minimal_subspace hy).2.1, ?_⟩ : D.partner x ≤ D.partner y) (b u p.1 u' p'.1)⟩
  · rw [base_scale_input, ad_mul_vec_antisymm u]
    exact add_mem (mem_commutatorPreimage_iff.1 p'.2 _ (mem_commutatorPreimage_iff.1 p.2 c k)) (neg_mem (mem_commutatorPreimage_iff.1 p.2 _ (mem_commutatorPreimage_iff.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (PrimeFiltrationFamily.lie_image_span_mono le_sup_right (realSpan_inf.ge ⟨a.2.2, mem_real_span_iff_rho_add_central.2 fun φ => mem_commutatorPreimage_iff.2 fun c k => ?_⟩))
      (PrimeFiltrationFamily.lie_image_span_mono le_sup_left m)
    rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec]
    exact neg_mem (mem_real_span_iff_rho_add_central.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (PrimeFiltrationFamily.lie_image_span_mono hm m) (admissible_minimal_subspace hy).2.2

theorem both_finiteness_of_orthogonality (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (scaleChain : BlockStatementFamily) (all_statements_of_orthogonal_to_both : StepDescentProperty) : relationAxioms := fun D => by
  obtain ⟨c, PP, hc, R⟩ := gatherAt D
  obtain ⟨a, ha⟩ := scaleChain D
  choose C1 h1 using fun P : IntGL D.n => exists_cell_projection_bound smul_of_isIntegral P hc
  obtain ⟨k, hk⟩ := exists_eval_le_pow ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d hHyp => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g ((energyBounds D U y o).1 x m).1).1
  have e := (map_arithmeticAction2 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at e
  obtain ⟨V, a1, a2, d'⟩ := (((all_statements_of_orthogonal_to_both D).2 x m.1).2 N₁ hHyp).1 γ hγ
  obtain ⟨b1, b2⟩ := scaleFilter o' (PrimeFiltrationFamily.arithmetic_action_mem_domain g o.1) (e ▸ Submodule.map_mono hm) ((PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (PrimeFiltrationFamily.projection_level_map_aut g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (compatible_of_admissible a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, hNSpec⟩ := (ha _ _ (sup2 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (compatible_of_admissible b1)
  have := (((all_statements_of_orthogonal_to_both D).2 _ b1.1).2 N ⟨_, b1, b2, hNSpec⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end PureShimura2.LinearGroup.EffectiveHeightBounds4
