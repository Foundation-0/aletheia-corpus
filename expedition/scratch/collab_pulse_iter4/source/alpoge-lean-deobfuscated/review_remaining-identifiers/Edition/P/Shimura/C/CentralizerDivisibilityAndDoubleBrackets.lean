/- Reading edition
Derives polynomial divisibility bounds from trace pairings and commutators and studies
rational descent and stability of Lie subspaces defined by centralizers.
-/

import P.Shimura.I.IntegralChangeOfBasisStatements
import P.PureShimura.P.PolynomialGrowthMatrixBounds
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.R.RationalComplexStructuresAndLieAutomorphisms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.EffectiveDivisibility
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.FinitenessEstimates PureShimura2.FinitenessEstimates.Ab PureShimura2.LinearGroup.EffectiveHeightBounds4
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_sub entryBound_transpose exists_pow_bound_const_mul trace_mul_pos shiftedVertexProduct)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : Datum2}

theorem exists_bounded_multiplier_of_dot_dvd (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, hPhiNe, hKerLe⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact hPhiNe (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (hKerLe (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert hSpanEq.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem trace_mul_eq_dotProduct {R : Type} [CommRing R] (x s : SquareMatrix n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem trace_mul_single_commutator {R : Type} [CommRing R] (u x : SquareMatrix n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem intMatrixToRat_mul (a b : SquareMatrix n ℤ) : queryKey (a * b) = queryKey a * queryKey b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem localShiftPoint (W K : SquareMatrix n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → SquareMatrix n ℤ) (B : ℝ), 2 ≤ B → (∀ i, Control B (x i)) →
    (∀ u : SquareMatrix n ℚ, (∀ i, Commute (queryKey (x i)) u) → (∀ z, (∀ i, Commute (queryKey (x i)) z) → (u * (queryKey W * zᵀ * queryKey K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : SquareMatrix n ℤ), (∀ z, (∀ i, Commute (queryKey (x i)) (queryKey z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, placeDividesInt l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := exists_bounded_multiplier_of_dot_dvd (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := ThetaMatrixArithmetic.Z.hOneLeZ2 (Fin n)
  obtain ⟨a, ha⟩ := exists_pow_bound_const_mul (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := exists_pow_bound_const_mul (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have hOneLeB := one_le_two.trans hB
  let S : Set (SquareMatrix n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, Control (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : Control 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact bound_mono8 (isLinearApproach_sub (coeff_degree_bound_mul this (hx i)) (coeff_degree_bound_mul (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : SquareMatrix n ℚ, (∀ s ∈ S, (u * queryKey s).trace = 0) ↔ ∀ i, Commute (queryKey (x i)) u := fun u => by
    have e : ∀ i a b, (u * queryKey (single a b 1 * x i - x i * single a b 1)).trace = (queryKey (x i) * u - u * queryKey (x i)) b a := fun i a b => by
      rw [← trace_mul_single_commutator, queryKey, Matrix.map_sub _ Int.cast_sub, ← queryKey, ← queryKey, intMatrixToRat_mul, intMatrixToRat_mul, show queryKey (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have hSpanBound := (H (Submodule.span ℚ (queryKey '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, rho_inv_mul_rho⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (queryKey (x i)) (queryKey z)) ∧ Control ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ hOneLeB (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ hOneLeB (by omega))
    · exact (coeff_degree_bound_mul (coeff_degree_bound_mul (fun i j => (le_max_left _ _).trans (hC (i, j))) (entryBound_transpose (bound_mono8 h (ThetaMatrixArithmetic.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ hOneLeB (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * queryKey s).trace = 0 := fun s m => (trace_mul_eq_dotProduct _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : SquareMatrix n ℚ, (of (Function.curry u) * (queryKey W * zᵀ * queryKey K)).trace = ((queryKey K * of (Function.curry u) * queryKey W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span ?_ (hSpanBound fun y hy => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [intMatrixToRat_mul, intMatrixToRat_mul]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => rho_inv_mul_rho l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_mul_eq_dotProduct]
  · exact trace_mul_single_commutator w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def weightedDoubleCommutator (S v : SquareMatrix D.n R) : SquareMatrix D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem double_bracket_mul_transpose (P Q v : SquareMatrix D.n R) : weightedDoubleCommutator D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : Vec2 D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, ad_sum]
    simp only [ad_smul]
  simp only [weightedDoubleCommutator, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem double_bracket_smul_coeff (c : R) (S v : SquareMatrix D.n R) : weightedDoubleCommutator D (c • S) v = c • weightedDoubleCommutator D S v := by
  simp only [weightedDoubleCommutator, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem map_double_bracket {S : Type} [CommRing S] (f : R →+* S) (P v : SquareMatrix D.n R) : (weightedDoubleCommutator D P v).map f = weightedDoubleCommutator D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [ad_eq_ad_linear, adLinear, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [weightedDoubleCommutator, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem transpose_mul_apply (g P : SquareMatrix n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem double_bracket_conjugation {g g' K : SquareMatrix D.n R} (h : harm D.L g) (e : g * g' = 1) (k : K * killingMatrix2 D.L R = 1) (P v : SquareMatrix D.n R) :
    weightedDoubleCommutator D (g * P * g' * K) (g * v * g') = g * weightedDoubleCommutator D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.killingMatrix2 e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : SquareMatrix D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, double_bracket_mul_transpose, mul_one, ← mul_one (P * K), ← transpose_one, double_bracket_mul_transpose,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [transpose_mul_apply, h.ad_mulVec_eq_conj e, ← b, ← b, ← h.ad_mulVec_eq_conj e ((1 : SquareMatrix D.n R) i), ← transpose_one, ← transpose_mul_apply, mul_one]
end
theorem killing_matrix_inv_mul : (killingMatrix2 D.L ℚ)⁻¹ * killingMatrix2 D.L ℚ = 1 := nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit

theorem double_bracket_compatibility (m0 : FrobeniusNorm) (hK6 : K) (self_correspondence_preserves_leaves : SelfCorrespondencePreservesLeafSpace) : CartanTransferAlongBracket := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((hK6 D u u' wf V V (self_correspondence_preserves_leaves D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : queryKey p' = queryKey p := mulVec_injective (funext fun x => sub_eq_zero.1 (inf_killing_orthogonal_eq_bot hp ⟨sub_mem ((cell_projection_iff.1 hp').2 x).1
    ((cell_projection_iff.1 hp).2 x).1, by
      have := sub_mem ((cell_projection_iff.1 hp).2 x).2 ((cell_projection_iff.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (intCongr_iff_limMatrix_intertwines wf.c wf.c).1 c
  have k := double_bracket_conjugation wf.h wf.i (K := ratMatrixToAlgebra (killingMatrix2 D.L ℚ)⁻¹) (by rw [killingMatrix_ratEmbed, ← ratEmbed_mul, killing_matrix_inv_mul, ratEmbed_one]) (ratMatrixToAlgebra (queryKey p)) (ratMatrixToAlgebra (queryKey v))
  rw [c, this, (intCongr_iff_limMatrix_intertwines wf.c wf.c).1 (h σ u m), mul_assoc _ _ (smooth_hypersurfaces_result u'), mul_assoc _ _ (smooth_hypersurfaces_result u'), wf.i, mul_one, mul_one, ← ratEmbed_mul,
    ← show ratMatrixToAlgebra _ = weightedDoubleCommutator D (ratMatrixToAlgebra _) (ratMatrixToAlgebra _) from map_double_bracket (algebraMap ℚ firstCoordsSubmodule) _ _] at k
  rw [intCongr_iff_limMatrix_intertwines wf.c wf.c, show queryKey w = q • weightedDoubleCommutator D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem commutator_pairing_skew_adjoint {K A A' : SquareMatrix n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : SquareMatrix n ℝ) :
    shiftedVertexProduct K⁻¹ K ⁅A', u⁆ v = -shiftedVertexProduct K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, Siegel2.uniformHeightOrSubspace.G.traceForm_eq, Siegel2.uniformHeightOrSubspace.G.traceForm_eq, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : RationalSubspace D.n} {y y' : Vec2 D.n ℝ} {N : ℕ} {p : SquareMatrix D.n ℤ} (hp : D.IsCellProjection V N p) {v z : SquareMatrix D.n ℝ}
include hp
theorem trace_zero_on_real_span (h : ∀ a ∈ project2 V, DomainSizeBound a a z = 0) : shiftedVertexProduct (killingMatrix2 D.L ℝ)⁻¹ (killingMatrix2 D.L ℝ) (weightedDoubleCommutator D (toReal2 p * (killingMatrix2 D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (toReal2 p * _), ← transpose_one, double_bracket_mul_transpose, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [commutator_pairing_skew_adjoint isUnit_killingMatrix_det (ad_transpose_killing _), transpose_mul_apply, show ⁅_, z⁆ = 0 from h _ (weight_polynomial_matrix_bound hp _), map_zero, neg_zero]
theorem scaled_adjoint_product_nonneg (o : D.TorsionMatrixCompatibility V y) (h : weightedDoubleCommutator D (toReal2 p * (killingMatrix2 D.L ℝ)⁻¹) v = 0) : ∀ a ∈ project2 V, DomainSizeBound a a v = 0 := by
  have M := PrimeFiltrationFamily.twisted_killing_posDef o.1
  have k := (PrimeFiltrationFamily.mem_period_points_of_mem_domain o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : SquareMatrix D.n ℝ, B * Bᵀ = (D.twistedKillingForm y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (toReal2 p) := sub_eq_zero.1 ((diffOp_self_eq_zero_iff hp o y).2 o.2.2)
  have c1 : twistMatrix D.L y * toReal2 p = toReal2 p * twistMatrix D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : toReal2 p * B * (toReal2 p * B)ᵀ = (N : ℝ) • (toReal2 p * (D.twistedKillingForm y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (toReal2 p)ᵀ mu, show (toReal2 p)ᵀ * _ = _ * toReal2 p from transpose_mul_killingForm_comm hp o,
      mul_assoc (D.twistedKillingForm y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show toReal2 p * toReal2 p = _ • toReal2 p from projection_mul_identity hp o, smul_mul_assoc]
  have s := double_bracket_mul_transpose (twistMatrix D.L y * (toReal2 p * B)) (toReal2 p * B) v
  rw [mul_assoc, e, inv_twistedKilling_eq o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (twistMatrix D.L y), involution_mul_self k, mul_one,
    smul_neg, ← neg_smul, double_bracket_smul_coeff, h, smul_zero] at s
  have s := congrArg (shiftedVertexProduct (D.twistedKillingForm y)⁻¹ (D.twistedKillingForm y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.twistedKillingForm y = -(D.twistedKillingForm y * ad D.L ℝ (twistMatrix D.L y *ᵥ b)) := fun b => by
    rw [(isAut_involution k).ad_mulVec_eq_conj (involution_mul_self k), show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl, mul_neg, ← mul_assoc, ad_transpose_killing]
    simp only [neg_mul, mul_assoc, ← mul_assoc (twistMatrix D.L y) (twistMatrix D.L y), involution_mul_self k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, transpose_mul_apply (twistMatrix D.L y), commutator_pairing_skew_adjoint mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((toReal2 p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (trace_mul_pos M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((toReal2 p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (trace_mul_pos M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((toReal2 p * B)ᵀ *ᵥ (D.twistedKillingForm y *ᵥ a)) i • (toReal2 p * B)ᵀ i := by
    rw [mul_smul, ← hStep16 hp o m, ← smul_mulVec, show Siegel2.intMatrixToReal2 p = toReal2 p from rfl, ← nonsing_inv_mul_cancel_right _ (toReal2 p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [ad_sum, ad_smul, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (projection_zero_of_neg_eigenvector hp).ne')
theorem transfer_pp_intersection_le (overflow_le_bucket_capacity : F.SpecialLieStructure) {A : RationalSubspace D.n} (o : D.TorsionMatrixCompatibility A y) (o' : D.TorsionMatrixCompatibility A y') (t : D.IsMinimalLie V y) (le : V ≤ A)
    (h : project2 A ⊓ D.pp y ≤ project2 V) : project2 A ⊓ D.pp y' ≤ project2 V := by
  have k := (PrimeFiltrationFamily.mem_period_points_of_mem_domain o.1).1
  have le' := realSpan_le_realSpan_iff.2 le
  have id : V ≤ V ⊓ commutatorPreimage D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, HeightBoundedSubspaces.mem_commutatorPreimage_iff.2 fun x c => by
      rw [base_scale_input]
      exact add_mem (t.1.2.1 _ (HeightBoundedSubspaces.mem_commutatorPreimage_iff.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (HeightBoundedSubspaces.mem_commutatorPreimage_iff.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine realSpan_inf.ge ⟨a, mem_real_span_iff_rho_add_central.2 fun φ => HeightBoundedSubspaces.mem_commutatorPreimage_iff.2 fun x m => ?_⟩
    have rho_inv_mul_rho := PrimeFiltrationFamily.ad_mulVec_mem_real_span o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (countable_algebraicClosure_rat x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x) = 0 := by
      rw [mulVec_add, ad_sq_on_pp_eq_neg (x := ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real, ← add_sub_cancel_right (countable_algebraicClosure_rat x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x), ad_sub, sub_mulVec]
    refine mem_real_span_iff_rho_add_central.1 (sub_mem (h ⟨realSpan_isSub o.2.1 _ (add_mem (cast_mem_realSpan m) rho_inv_mul_rho) _ (le' a), _, (base_scale_input _ (countable_algebraicClosure_rat x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x) c).trans ?_⟩)
      (realSpan_isSub t.1.2.1 _ (h ⟨rho_inv_mul_rho, _, rfl⟩) _ a)) φ
    rw [z, ad_zero, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D A y' o').2.2.1
  have hAdMem : ∀ b ∈ project2 V, ad D.L ℝ y' *ᵥ b ∈ project2 V := fun b m => by
    have := mem_realSpan_centralizer_iff.1 a2 b (le' m)
    rw [ad_mul_vec_antisymm, neg_eq_zero, ad_sub, sub_mulVec, sub_eq_zero] at this
    exact this ▸ bracket_mem_of_generators (fun x c w d => cast_mem_realSpan (HeightBoundedSubspaces.mem_commutatorPreimage_iff.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - toReal2 p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have hWMem : w ∈ project2 A := hw ▸ PrimeFiltrationFamily.ad_mulVec_mem_real_span o' (sub_mem (Submodule.smul_mem _ _ (PrimeFiltrationFamily.ad_mulVec_mem_real_span o' m)) (le' (weight_polynomial_matrix_bound hp _)))
  have hAdW : ad D.L ℝ y *ᵥ w = 0 := auxNode t.1 (h ⟨PrimeFiltrationFamily.ad_mulVec_mem_real_span o hWMem, _, rfl⟩) fun z c => by
    rw [killing_ad_mulVec_left, hw, killing_ad_mulVec_left, sub_dotProduct, smul_dotProduct, show (toReal2 p *ᵥ _) ⬝ᵥ _ = _ from two_pow_mono hp _ (hAdMem _ (PrimeFiltrationFamily.ad_mulVec_mem_real_span t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have hWZero : w = 0 := by_contra fun z => by
    have u := (PrimeFiltrationFamily.twisted_killing_posDef o.1).dotProduct_mulVec_pos z
    have u' := (PrimeFiltrationFamily.twisted_killing_posDef o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, PrimeFiltrationFamily.twisted_killing_pairing_eq, twistMatrix, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [hAdW, mulVec_zero, smul_zero, add_zero] at u
    rw [ad_sq_on_pp_eq_neg o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [hWZero, mulVec_sub, mulVec_smul, ad_sq_on_pp_eq_neg o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((project2 V).smul_mem_iff (projection_zero_of_neg_eigenvector hp).ne').1 (hw ▸ hAdMem _ (weight_polynomial_matrix_bound hp _)))
end

theorem map_rat_mul_real (φ : ℝ →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (z : SquareMatrix n ℝ) : (realMatrix A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (functional_comp_realMatrix_mulVec φ A (zᵀ j)) i
theorem map_real_mul_rat (φ : ℝ →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (z : SquareMatrix n ℝ) : (z * realMatrix A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact map_rat_mul_real φ Aᵀ zᵀ)
theorem real_cast_rat_cast_int_matrix (A : SquareMatrix n ℤ) : realMatrix (queryKey A) = toReal2 A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → SquareMatrix D.n ℤ} {y a : Vec2 D.n ℝ} {z : SquareMatrix D.n ℝ}
theorem commute_map_of_commute_real (h : ∀ i, Commute (toReal2 (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (queryKey (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← map_rat_mul_real, ← map_real_mul_rat, real_cast_rat_cast_int_matrix, (h i).eq]
theorem commute_real_cast_of_commute_rat {u : SquareMatrix D.n ℚ} (h : ∀ i, Commute (queryKey (x i)) u) (i : τ) : Commute (toReal2 (x i)) (realMatrix u) := by
  rw [Commute, SemiconjBy, ← real_cast_rat_cast_int_matrix, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, (h i).eq]
theorem commute_of_mem_real_span (h : ∀ i, Commute (toReal2 (x i)) z) : ∀ u ∈ realSpan3 (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (realSpan_map_mem_of_generators (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem commute_conjugate_of_span_mem {g g' : SquareMatrix D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * toReal2 (x i) * g' ∈ realSpan3 (Set.range x)) (h : ∀ i, Commute (toReal2 (x i)) z) (i : τ) :
    Commute (toReal2 (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (commute_of_mem_real_span h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def adjointBicommutant : Submodule ℝ (Vec2 D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (toReal2 (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [ad_zero, zero_lie]
  add_mem' u v z h := by rw [ad_add, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [ad_smul, smul_lie, u z h, smul_zero]
variable (x) in
def A_comp_add : RationalSubspace D.n := ((adjointBicommutant x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem mem_real_span_iff_bicommutant : a ∈ project2 (A_comp_add x) ↔ a ∈ adjointBicommutant x := ⟨fun h => realSpan_le_iff.2 (fun _ h => h) h, fun h => mem_real_span_iff_rho_add_central.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (commute_real_cast_of_commute_rat (commute_map_of_commute_real c ψ))))
    simp only [map_rat_mul_real, map_real_mul_rat, ← e] at this
    change (ad D.L ℝ (countable_algebraicClosure_rat (φ ∘ a)) * z - z * ad D.L ℝ (countable_algebraicClosure_rat (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, ad_rat_cast_real, map_rat_mul_real, map_real_mul_rat, this, sub_self, Matrix.zero_apply]⟩
theorem ad_mem_bicommutant (s : ∀ z, (∀ i, Commute (toReal2 (x i)) z) → ∀ i, Commute (toReal2 (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ adjointBicommutant x) : ad D.L ℝ y *ᵥ a ∈ adjointBicommutant x :=
  fun z c => by rw [ad_bracket_eq_commutator, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem bicommutant_compatible_of_stab (m : y ∈ D.X) (st : Stab (DomainSizeBound y y) (Set.range x)) : D.TorsionMatrixCompatibility (A_comp_add x) y :=
  ⟨m, fun u h w k => show countable_algebraicClosure_rat _ ∈ adjointBicommutant x from ad_cast_mulVec_cast u w ▸ ad_mem_bicommutant (fun z c i => (show ⁅ad D.L ℝ (countable_algebraicClosure_rat u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => mem_real_span_iff_bicommutant.2 (ad_mem_bicommutant (fun z c i => by
      have e := commute_of_mem_real_span c _ (st _ (intCast_mem_realSpan ⟨i, rfl⟩))
      have f := (c i).eq
      rw [pairAd_apply] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem centralizer_divisibility_bound (overflow_le_bucket_capacity : F.SpecialLieStructure) : StabilizerSubspaceBound := fun D => by
  obtain ⟨c, hc⟩ := localShiftPoint (killingMatrix2 D.L ℤ).adjugate (killingMatrix2 D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := bicommutant_compatible_of_stab o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ project2 (A_comp_add x) ⊓ D.pp y ≤ project2 V ∧ ∀ U', D.Sub U' → project2 (A_comp_add x) ⊓ D.pp y ≤ project2 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ project2 (A_comp_add x) ⊓ D.pp y ≤ project2 U'}, sInf_isSub fun _ => And.left, fun x a => mem_realSpan_sInf_iff.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.IsMinimalLie V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ project2 V, a ∈ adjointBicommutant x := fun a m => mem_real_span_iff_bicommutant.1 (realSpan_le_realSpan_iff.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_real_span_iff_bicommutant.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (overflow_le_bucket_capacity D V y t.1).1
  obtain ⟨p, hp⟩ := exists_cell_projection d
  have δ0 : ((killingMatrix2 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem)
  have hTraceEq : ∀ u z : SquareMatrix D.n ℝ, (u * (toReal2 (killingMatrix2 D.L ℤ).adjugate * zᵀ * toReal2 (killingMatrix2 D.L ℤ))).trace =
      (killingMatrix2 D.L ℤ).det * shiftedVertexProduct (killingMatrix2 D.L ℝ)⁻¹ (killingMatrix2 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (toReal2 (killingMatrix2 D.L ℤ).adjugate) isUnit_killingMatrix_det, show toReal2 _ * killingMatrix2 D.L ℝ = _ from (castReal_mul _ (killingMatrix2 D.L ℤ)).symm,
      adjugate_mul, show toReal2 (_ • 1) = _ • toReal2 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, castReal_one, Siegel2.uniformHeightOrSubspace.G.traceForm_eq]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have hCastEq : realMatrix (weightedDoubleCommutator D (queryKey p * (killingMatrix2 D.L ℚ)⁻¹) (queryKey v)) = weightedDoubleCommutator D (toReal2 p * (killingMatrix2 D.L ℝ)⁻¹) (toReal2 v) := by
    rw [inv_eq_left_inv (show realMatrix (killingMatrix2 D.L ℚ)⁻¹ * killingMatrix2 D.L ℝ = 1 by
      rw [show killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) from (real_cast_rat_cast_int_matrix (killingMatrix2 D.L ℤ)).symm, ← ratMatrixToReal_mul, killing_matrix_inv_mul, realMatrix_one]), ← real_cast_rat_cast_int_matrix, ← real_cast_rat_cast_int_matrix, ← ratMatrixToReal_mul]
    exact map_double_bracket (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, rho_inv_mul_rho⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := involution_mul_self (PrimeFiltrationFamily.mem_period_points_of_mem_domain o.1).1
    have f := trace_formula (δ := 1) ((nonsing_inv_mul _ isUnit_killingMatrix_det).trans (one_smul _ _).symm) o.1 (realMatrix u) (realMatrix u)
    have q := commute_conjugate_of_span_mem k (fun i => involution_conj_mem_realSpan o.1 st (intCast_mem_realSpan ⟨i, rfl⟩)) (commute_real_cast_of_commute_rat a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (trace_mul_pos (PrimeFiltrationFamily.twisted_killing_posDef o.1).inv (PrimeFiltrationFamily.twisted_killing_posDef o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((hTraceEq _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commute_map_of_commute_real q ψ))))
    rw [← transpose_map, ← map_rat_mul_real, ← map_real_mul_rat, ← map_rat_mul_real, real_cast_rat_cast_int_matrix, real_cast_rat_cast_int_matrix]
    exact map_sum ψ _ _
  generalize hC : weightedDoubleCommutator D (queryKey p * (killingMatrix2 D.L ℚ)⁻¹) (queryKey v) = C at hCastEq
  obtain ⟨r, w, e⟩ := ResidueSubspaceFamily.exists_scalar_mul_integral_poly fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (scaled_adjoint_product_nonneg hp t.1 (hCastEq.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have hCurryEq : queryKey (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, hCurryEq.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((rho_inv_mul_rho l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => commutator_dvd_of_commute (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← int_to_real_trace, show Siegel2.intMatrixToReal2 _ = _ from castReal_mul _ _, castReal_mul, castReal_mul, show toReal2 zᵀ = (toReal2 z)ᵀ from rfl, hTraceEq, ← real_cast_rat_cast_int_matrix (of _), hCurryEq,
    show realMatrix (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • realMatrix C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, hCastEq,
    trace_zero_on_real_span hp fun a m => h5 a m _ (real_cast_rat_cast_int_matrix z ▸ commute_real_cast_of_commute_rat q), smul_zero, mul_zero, Int.cast_zero]

theorem arithmetic_flatness_transfer (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : congruenceStabilizesSubspaces := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.IsMinimalLie V y → D.IsMinimalLie (V.map (castMap2 γ).mulVecLin) (act2 γ y) := fun V t =>
    PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ ▸ (map_arithmeticAction2 D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : RationalSubspace D.n, V.map (castMap2 γ).mulVecLin ≤ V → V.map (castMap2 γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (cast_integral_matrix_inv_products γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := bicommutant_compatible_of_stab t.1.1 st
    have le : V ≤ A_comp_add x := t.2 _ o.2.1 fun a k => mem_real_span_iff_bicommutant.2 ((h a k.2).1 k.1)
    have e := eq (A_comp_add x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (hgZero2 ℝ γ * · * hgZero2 ℝ γ⁻¹) (show ⁅ad D.L ℝ (countable_algebraicClosure_rat a), hgZero2 ℝ γ⁻¹ * z * hgZero2 ℝ γ⁆ = 0 from k _ (commute_conjugate_of_span_mem (cast_integral_matrix_inv_products γ).2 (fun i => by
        have := s i
        rwa [castReal_mul, castReal_mul] at this) c))
      change ⁅ad D.L ℝ (countable_algebraicClosure_rat (castMap2 γ *ᵥ a)), z⁆ = 0
      rw [ResidueSubspaceFamily.castReal_cast_mulVec_eq_action, show act2 γ (countable_algebraicClosure_rat a) = hgZero2 ℝ γ *ᵥ countable_algebraicClosure_rat a from rfl, harm.ad_mulVec_eq_conj (cast_matrix_intertwines_ad g) (cast_integral_matrix_inv_products γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (hgZero2 ℝ γ) (hgZero2 ℝ γ⁻¹), (cast_integral_matrix_inv_products γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (overflow_le_bucket_capacity D V y t.1).1
    obtain ⟨p, hp⟩ := exists_cell_projection d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (realSpan_le_realSpan_iff.2 ((Submodule.map_mono le).trans e.le))).trans
      (transfer_pp_intersection_le hp overflow_le_bucket_capacity o (e ▸ (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1) t le fun a k => (h a k.2).2 (mem_real_span_iff_bicommutant.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, cellProjection_conj g hp, show queryKey _ = q • weightedDoubleCommutator D (queryKey _ * _) (queryKey _) from ?_⟩
    simp only [intMatrixToRat_mul]
    rw [double_bracket_conjugation (cast_matrix_intertwines_ad g) (cast_integral_matrix_inv_products γ).1 killing_matrix_inv_mul, show queryKey w = q • weightedDoubleCommutator D _ _ from e, mul_smul_comm, smul_mul_assoc]
end MixedShimura3.EffectiveDivisibility
