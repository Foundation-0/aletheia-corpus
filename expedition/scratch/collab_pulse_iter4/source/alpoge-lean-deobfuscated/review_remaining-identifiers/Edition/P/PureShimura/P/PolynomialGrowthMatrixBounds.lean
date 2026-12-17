/- Reading edition
Defines matrix families bounded polynomially in a parameter, proves closure under sums,
products, transposes and scalars, and develops real spans of integer matrices with twisted
Killing form identities.
-/

import P.PureShimura.F.FinitenessEstimateStatements
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.Siegel.R.RealSpanAndPairingLemmas
import P.Siegel.P.PositiveTraceNonnegativity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.Ab
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.EffectiveHeightBounds4 Filter
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open Siegel2 (intMatrixToReal2)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_add isLinearApproach_neg entryBound_transpose entryBound_intCast_iff exists_pow_bound_const_mul abs_trace_le_card_mul_bound transpose_eq_of_posSemidef trace_mul_pos trace_pairing_symm2 shiftedVertexProduct commutator_bound_of_quadratic dvdEntries_mul_left
  dvdEntries_mul_right)
variable {n : ℕ} {D : Datum2}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def isConjugateInto (A : X → SquareMatrix n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → Control (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → SquareMatrix n R}
theorem isConjugateInto.of_dist_le2 (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → Control (K * B ^ c * |m x|) (A x)) : isConjugateInto w m A :=
  (exists_pow_bound_const_mul K c).imp fun _ k x B b p => bound_mono8 (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem isConjugateInto.ev : isConjugateInto w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → Control (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => bound_mono8 (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem isConjugateInto.mul19 : isConjugateInto w 1 A → isConjugateInto w m A' → isConjugateInto w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .of_dist_le2 (Fintype.card (Fin n)) (c + c') fun x B b p => bound_mono8 (coeff_degree_bound_mul (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem isConjugateInto.r : isConjugateInto w m A → isConjugateInto w 1 A' → isConjugateInto w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .of_dist_le2 (Fintype.card (Fin n)) (c + c') fun x B b p => bound_mono8 (coeff_degree_bound_mul (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem isConjugateInto.add (h : isConjugateInto w m A) (k : isConjugateInto w m A') : isConjugateInto w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .of_dist_le2 2 c fun x B b p => bound_mono8 (isLinearApproach_add (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem isConjugateInto.neg2 (h : isConjugateInto w m A) : isConjugateInto w m fun x => -A x := h.imp fun _ e x B b p => isLinearApproach_neg (e x B b p)
theorem isConjugateInto.translateWitt (h : isConjugateInto w m A) : isConjugateInto w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => entryBound_transpose (e x B b p)
theorem isConjugateInto.sub2 (h : isConjugateInto w m A) (k : isConjugateInto w m A') : isConjugateInto w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.neg2
theorem isConjugateInto.smul (r : R) : isConjugateInto w m A → isConjugateInto w m fun x => r • A x := fun ⟨c, h⟩ => .of_dist_le2 ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem isConjugateInto.const (C : SquareMatrix n R) : isConjugateInto w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .of_dist_le2 K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem isConjugateInto.coord3 (h : ∀ x B, w x B → Control B (A x)) : isConjugateInto w 1 A := ⟨1, fun x B _ p => bound_mono8 (h x B p) (by simp)⟩
theorem isConjugateInto.wt (h : ∀ x B, w x B → Control (m x) (A x)) : isConjugateInto w m A :=
  ⟨0, fun x B _ p => bound_mono8 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem isConjugateInto.adjoin_eq_ev {v : X → Vec2 D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : isConjugateInto w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .of_dist_le2 (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem castReal_mul (a b : SquareMatrix n ℤ) : toReal2 (a * b) = toReal2 a * toReal2 b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem castReal_sub (a b : SquareMatrix n ℤ) : toReal2 (a - b) = toReal2 a - toReal2 b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem castReal_one : toReal2 (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem intCast_mem_realSpan {Λ : Set (SquareMatrix n ℤ)} {y : SquareMatrix n ℤ} (h : y ∈ Λ) : toReal2 y ∈ realSpan3 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem realSpan_map_mem_of_generators {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (SquareMatrix n ℤ)} (f : SquareMatrix n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (toReal2 y) ∈ U) : ∀ y ∈ realSpan3 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem realSpan_mul_mem_of_stable {Λ : Set (SquareMatrix n ℤ)} {P Q : SquareMatrix n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ realSpan3 Λ, toReal2 P * y * toReal2 Q ∈ realSpan3 Λ :=
  realSpan_map_mem_of_generators (LinearMap.mulRight ℝ (toReal2 Q) ∘ₗ LinearMap.mulLeft ℝ (toReal2 P)) _ fun y hy => by
    have := intCast_mem_realSpan (h y hy)
    rwa [castReal_mul, castReal_mul] at this
theorem realSpan_range_eq {ι : Type} (x : ι → SquareMatrix n ℤ) : realSpan3 (Set.range x) = Submodule.span ℝ (Set.range fun i => toReal2 (x i)) := by
  rw [realSpan3, ← Set.range_comp]; rfl
theorem pairAd_apply (a b : Vec2 D.n ℝ) (z : SquareMatrix D.n ℝ) : DomainSizeBound a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem pairAd_sub (a b a' b' : Vec2 D.n ℝ) (z : SquareMatrix D.n ℝ) : DomainSizeBound (a - a') (b - b') z + DomainSizeBound a' b' z = DomainSizeBound a b z := by
  simp only [pairAd_apply, ad_sub]; noncomm_ring

variable {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} {N : ℕ} {v : SquareMatrix D.n ℤ} {γ : IntGL D.n}
theorem isUnit_killingMatrix_det : IsUnit (killingMatrix2 D.L ℝ).det := (killing_det_ne_zero D.mem).isUnit
theorem inv_twistedKilling_eq (h : y ∈ D.X) : (D.twistedKillingForm y)⁻¹ = -(twistMatrix D.L y * (killingMatrix2 D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(killingMatrix2 D.L ℝ * twistMatrix D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (twistMatrix D.L y), involution_mul_self (PrimeFiltrationFamily.mem_period_points_of_mem_domain h).1, one_mul, mul_nonsing_inv _ isUnit_killingMatrix_det])
theorem projection_mul_identity (p : D.IsCellProjection U N v) (o : D.TorsionMatrixCompatibility U y) : intMatrixToReal2 v * intMatrixToReal2 v = (N : ℝ) • intMatrixToReal2 v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, hStep16 p o (weight_polynomial_matrix_bound p _), smul_mulVec]
theorem diffOp_self_eq_zero_iff (p : D.IsCellProjection U N v) (o : D.TorsionMatrixCompatibility U y) (x : Vec2 D.n ℝ) :
    DomainSizeBound x x (toReal2 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a ∈ project2 U := by
  rw [pairAd_apply, sub_eq_zero]
  change _ * intMatrixToReal2 v = intMatrixToReal2 v * _ ↔ _
  refine ⟨fun e a m => ((project2 U).smul_mem_iff (projection_zero_of_neg_eigenvector p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 isUnit_killingMatrix_det).mul_left_cancel
    (matrix_ext_of_dot_mul_vec fun u w => mul_left_cancel₀ (projection_zero_of_neg_eigenvector p).ne' ?_)⟩
  · rw [← mulVec_smul, ← hStep16 p o (cast_mem_realSpan m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact weight_polynomial_matrix_bound p _
  · have s := fun w => ad_mulVec_mem_of_generators h _ (weight_polynomial_matrix_bound p w)
    simp only [← mulVec_mulVec]
    rw [← two_pow_mono p u (s w), ← two_pow_mono p u (weight_polynomial_matrix_bound p _), killing_symm _ (intMatrixToReal2 v *ᵥ ad D.L ℝ x *ᵥ w), two_pow_mono p _ (weight_polynomial_matrix_bound p u), killing_ad_mulVec_left x w, mul_neg,
      ← two_pow_mono p w (s u), ← killing_ad_mulVec_left, killing_symm]
theorem cellProjection_conj (h : IsAut2 D.L D.y₀ γ) (p : D.IsCellProjection U N v) : D.IsCellProjection (U.map (castMap2 γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (int_cast_mulVec_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • matrixCentralizer a - matrixCentralizer (γ.1 *ᵥ b) = hgZero2 ℚ γ *ᵥ ((N : ℚ) • matrixCentralizer (γ⁻¹.1 *ᵥ a) - matrixCentralizer b) := by
    rw [mulVec_sub, mulVec_smul, int_cast_mulVec_rat, int_cast_mulVec_rat, mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ hgZero2 ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, cast_matrix_preserves_killing h]

theorem consequence_of_common_and_shared (lv : F.CanonicalHeights2) : BoundedInvariantProjector := fun D => by
  have a : isConjugateInto (fun (y : Vec2 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .adjoin_eq_ev 1 fun _ _ _ h => by rwa [one_mul]
  have t : isConjugateInto (fun (y : Vec2 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => twistMatrix D.L y := by
    simp only [twistMatrix, pow_two]
    exact (isConjugateInto.const 1).add ((a.mul19 a).smul 2)
  obtain ⟨c, h, h'⟩ := (((isConjugateInto.const (killingMatrix2 D.L ℝ)).mul19 t).neg2.ev.and (t.mul19 (.const (killingMatrix2 D.L ℝ)⁻¹)).neg2.ev).exists
  obtain ⟨k, hk⟩ := exists_pow_bound_const_mul (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, diffOp_self_eq_zero_iff p o, fun γ m => cellProjection_conj (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine bound_mono8 (entryBound_intCast_iff.1 ((commutator_bound_of_quadratic (PrimeFiltrationFamily.twisted_killing_posDef o.1) (projection_zero_of_neg_eigenvector p) (transpose_mul_killingForm_comm p o) (projection_mul_identity p o)).2 _ (h y B b q)
    (by rw [inv_twistedKilling_eq o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (projection_zero_of_neg_eigenvector p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem commutator_dvd_of_commute {l : ℕ} {a b : SquareMatrix n ℤ} (h : Commute (H.gatherAt l a) (H.gatherAt l b)) : placeDividesInt l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem trace_formula {W : SquareMatrix D.n ℝ} {δ : ℝ} (e : W * killingMatrix2 D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : SquareMatrix D.n ℝ) :
    shiftedVertexProduct W (killingMatrix2 D.L ℝ) u (twistMatrix D.L y * w * twistMatrix D.L y) = δ * (u * (D.twistedKillingForm y)⁻¹ * wᵀ * D.twistedKillingForm y).trace := by
  have s1 : (twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ = -D.twistedKillingForm y := by
    rw [← hyPolar h]
    change _ = -(-(killingMatrix2 D.L ℝ * twistMatrix D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, killing_matrix_transpose]
  have s2 : W * (twistMatrix D.L y)ᵀ = -(δ • (D.twistedKillingForm y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (twistMatrix D.L y)ᵀ isUnit_killingMatrix_det, s1, inv_twistedKilling_eq h, smul_neg, neg_neg]
    change _ * (-(-(killingMatrix2 D.L ℝ * twistMatrix D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [Siegel2.uniformHeightOrSubspace.G.traceForm_eq, show u * W * (twistMatrix D.L y * w * twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ =
    u * (W * (twistMatrix D.L y)ᵀ) * wᵀ * ((twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem involution_conj_mem_realSpan {Λ : Set (SquareMatrix D.n ℤ)} (h : y ∈ D.X) (st : Stab (DomainSizeBound y y) Λ) {z : SquareMatrix D.n ℝ} (m : z ∈ realSpan3 Λ) :
    twistMatrix D.L y * z * twistMatrix D.L y ∈ realSpan3 Λ := by
  have k := (PrimeFiltrationFamily.mem_period_points_of_mem_domain h).1
  have a := st _ (st _ m)
  refine ((realSpan3 Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [pairAd_apply, twistMatrix, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem polyBounded_stabilizer_main : LatticeCommutantBound := fun D => by
  let W := (killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((isConjugateInto.coord3 (w := fun (p : SquareMatrix D.n ℝ × SquareMatrix D.n ℝ) B => Control B p.1 ∧ Control B p.2) fun _ _ => And.left).mul19
    (.const (toReal2 W))).mul19 (isConjugateInto.coord3 fun _ _ => And.right).translateWitt).mul19 (.const (killingMatrix2 D.L ℝ))
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((killingMatrix2 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))
  have hKillingDet : toReal2 W * killingMatrix2 D.L ℝ = ((killingMatrix2 D.L ℤ).det : ℝ) ^ 2 • 1 := (castReal_mul W (killingMatrix2 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← castReal_one]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have hTraceForm : ∀ a b, ((a * W * bᵀ * killingMatrix2 D.L ℤ).trace : ℤ) = shiftedVertexProduct (toReal2 W) (killingMatrix2 D.L ℝ) (toReal2 a) (toReal2 b) := fun a b => by
    rw [← int_to_real_trace]
    change (toReal2 _).trace = _
    rw [castReal_mul, castReal_mul, castReal_mul]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := PrimeFiltrationFamily.twisted_killing_posDef o.1
  have hAdComm := trace_formula hKillingDet o.1
  have c0 : Commute (ad D.L ℝ y) (toReal2 v) := sub_eq_zero.1 ((diffOp_self_eq_zero_iff p o y).2 o.2.2)
  have c1 : twistMatrix D.L y * toReal2 v = toReal2 v * twistMatrix D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (SquareMatrix D.n ℝ) := LinearMap.mulRight ℝ (toReal2 v) - LinearMap.mulLeft ℝ (toReal2 v)
  have hφ : ∀ z, φ (toReal2 z) = toReal2 (z * v - v * z) := fun z => by rw [castReal_sub, castReal_mul, castReal_mul]; rfl
  let gramMatrix2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * killingMatrix2 D.L ℤ).trace
  let commGramMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * killingMatrix2 D.L ℤ).trace
  have := Siegel2.uniformHeightOrSubspace.hLiftCongr _ (shiftedVertexProduct (toReal2 W) (killingMatrix2 D.L ℝ)) (LinearMap.mulRight ℝ (twistMatrix D.L y) ∘ₗ LinearMap.mulLeft ℝ (twistMatrix D.L y)) φ n
    (fun i => toReal2 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix gramMatrix2) ((Int.castRingHom ℝ).mapMatrix commGramMatrix)
    (fun u w => (hAdComm u w).trans ((congrArg _ (trace_pairing_symm2 (transpose_eq_of_posSemidef hH.inv.posSemidef) (hyPolar o.1) _ _)).trans (hAdComm w u).symm))
    (fun u hu => (mul_pos δ0 (trace_mul_pos hH.inv hH hu)).trans_eq (hAdComm u u).symm)
    (LinearMap.ext fun z => by
      change twistMatrix D.L y * (z * toReal2 v - toReal2 v * z) * twistMatrix D.L y =
        twistMatrix D.L y * z * twistMatrix D.L y * toReal2 v - toReal2 v * (twistMatrix D.L y * z * twistMatrix D.L y)
      linear_combination (norm := noncomm_ring) -(twistMatrix D.L y * z * c1) - c1 * z * twistMatrix D.L y)
    (fun u => (hAdComm _ _).trans_le ((mul_le_mul_of_nonneg_left ((commutator_bound_of_quadratic hH (projection_zero_of_neg_eigenvector p) (transpose_mul_killingForm_comm p o) (projection_mul_identity p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (hAdComm u u).symm)))) li
    (fun i => realSpan_range_eq x ▸ involution_conj_mem_realSpan o.1 st (intCast_mem_realSpan ⟨i, rfl⟩)) (fun i j => ⟨hTraceForm _ _, by rw [hφ, hφ]; exact hTraceForm _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (realSpan_map_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix gramMatrix2).adjugate * (Int.castRingHom ℝ).mapMatrix commGramMatrix).trace =
      ((gramMatrix2.adjugate * commGramMatrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(gramMatrix2.adjugate * commGramMatrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have hOneLePow : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix gramMatrix2 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := abs_trace_le_card_mul_bound (he (toReal2 (x i), toReal2 (x j)) B hB ⟨entryBound_intCast_iff.2 (hx i), entryBound_intCast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (hTraceForm (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) hOneLePow
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : SquareMatrix m ℤ}, placeDividesInt l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (dvdEntries_mul_left _ fun i j =>
      t (dvdEntries_mul_right (dvdEntries_mul_right (dvdEntries_mul_right (commutator_dvd_of_commute (hl i)) W) (x j * v - v * x j)ᵀ) (killingMatrix2 D.L ℤ))))

end PureShimura2.FinitenessEstimates.Ab
