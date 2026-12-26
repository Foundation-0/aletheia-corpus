/- Reading edition
Relates the representation trace form to the Killing form, proves commutation and
conditional positivity properties, and bounds the height of the comparison matrix.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialPoints.R.RationalHeightArithmetic
import P.PureShimura.I.IsogenyPeriodMatrixRelations
import P.SpecialSubvarieties.C.ConjugationActionAndTransferInputs
import P.Siegel.R.RealSpanUniformizationLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
open Matrix PureShimura2 PureShimura2.L
open HermitianTransfer (PeriodRepresentation)
open HermitianTransfer.B (rhoLinear zCombination rho_linear_bracket rho_linear_injective affine_commutator_rho central_commutes_rho central_commutes_central to_real_rho_linear to_real_central_linear)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex hcLe2 toR intMatrixToReal2 IsInfinitesimallySymplectic complex_structure_properties local_uniformization)
open GrowthBounds (ScaleAtLeast65536 E Le)
open SubdataAndModularForms (hPolar symplecticTrace)
variable {D : Datum2} {g m R : ℕ} (c : PeriodRepresentation D.L D.y₀ g m) {y v : Vec2 D.n ℝ} {σ : CoordinateFamily g}
section
variable (K : Type) [Field K] [CharZero K]
def traceFormMatrix2 : SquareMatrix D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def logDeriv2 : SquareMatrix D.n K := (killingMatrix2 D.L K)⁻¹ * traceFormMatrix2 c K
variable {K}
theorem dot_trace_form_mul_vec_eq_trace_mul (x x' : Vec2 D.n K) : x ⬝ᵥ traceFormMatrix2 c K *ᵥ x' = (rhoLinear K c x * rhoLinear K c x').trace := by
  rw [HermitianTransfer.B.rho_linear_apply, HermitianTransfer.B.rho_linear_apply, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, traceFormMatrix2,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem trace_form_transpose : (traceFormMatrix2 c K)ᵀ = traceFormMatrix2 c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem ad_transpose_mul_trace_form (x : Vec2 D.n K) : (ad D.L K x)ᵀ * traceFormMatrix2 c K = -(traceFormMatrix2 c K * ad D.L K x) := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_trace_form_mul_vec_eq_trace_mul, dot_trace_form_mul_vec_eq_trace_mul, rho_linear_bracket, rho_linear_bracket,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (rhoLinear K c u) (rhoLinear K c v)]
theorem killing_mul_comparison_eq_trace_form : killingMatrix2 D.L K * logDeriv2 c K = traceFormMatrix2 c K := mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit
theorem killing_mul_left_cancel {A B : SquareMatrix D.n K} (h : killingMatrix2 D.L K * A = killingMatrix2 D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel h
theorem comparison_commutes_ad (x : Vec2 D.n K) : logDeriv2 c K * ad D.L K x = ad D.L K x * logDeriv2 c K := killing_mul_left_cancel (by
  linear_combination (norm := noncomm_ring) killing_mul_comparison_eq_trace_form (K := K) c * ad D.L K x + ad_transpose_mul_trace_form c x - ad_transpose_killing (L := D.L) x * logDeriv2 c K +
    (ad D.L K x)ᵀ * killing_mul_comparison_eq_trace_form (K := K) c)
theorem ad_mul_vec_of_commutes_ad {e : SquareMatrix D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : Vec2 D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm z, mulVec_neg, neg_neg])
theorem killing_self_adjoint_of_commutes_ad {e : SquareMatrix D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * killingMatrix2 D.L K = killingMatrix2 D.L K * e := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_mul_vec_of_commutes_ad h, ad_mul_vec_of_commutes_ad h, h, mul_assoc]
end
theorem real_cast_comparison : realMatrix (logDeriv2 c ℚ) = logDeriv2 c ℝ := killing_mul_left_cancel (by
  rw [killing_mul_comparison_eq_trace_form, show killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← ratMatrixToReal_mul, killing_mul_comparison_eq_trace_form]; rfl)
theorem comparison_self_adjoint_domain_form (y : Vec2 D.n ℝ) : (logDeriv2 c ℝ)ᵀ * extendModuli D.L y = extendModuli D.L y * logDeriv2 c ℝ := by
  rw [extendModuli, twistMatrix]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -killing_self_adjoint_of_commutes_ad (comparison_commutes_ad (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (killingMatrix2 D.L ℝ * (comparison_commutes_ad c y * ad D.L ℝ y + ad D.L ℝ y * comparison_commutes_ad c y))
theorem comparison_quad_form_eq_neg_trace (h : y ∈ D.X) (v : Vec2 D.n ℝ) : v ⬝ᵥ (extendModuli D.L y * logDeriv2 c ℝ) *ᵥ v = -(rhoLinear ℝ c (twistMatrix D.L y *ᵥ v) * rhoLinear ℝ c v).trace := by
  rw [extendModuli, ← involution_transpose_killing (mem_periods_of_mem_domain h), neg_mul, mul_assoc, killing_mul_comparison_eq_trace_form, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, dot_trace_form_mul_vec_eq_trace_mul]
open scoped MatrixOrder in
theorem exists_supported_translate_relation {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem rho_linear_mem_lie_algebra (v : Vec2 D.n ℝ) : IsInfinitesimallySymplectic (rhoLinear ℝ c v) := by simpa using HermitianTransfer.U.toFamily2 (c := c) local_uniformization v 0
theorem domain_mul_comparison_pos_semidef (h : y ∈ D.X) (o : c.Corresponds σ y) : (extendModuli D.L y * logDeriv2 c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (extendModuli D.L y)ᵀ = _ from (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)).1, comparison_self_adjoint_domain_form]
  have p := ((complex_structure_properties g).1 σ o.1.1).2.2.1
  have := exists_supported_translate_relation p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (rhoLinear ℝ c v))
  rw [mul_assoc _ _ (rhoLinear ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, Siegel2.ThetaAndLieBounds.T.adjoin_eq_ev complex_structure_properties o.1.1 (rho_linear_mem_lie_algebra c v),
    HermitianTransfer.U.exceptionRateNNReal complex_structure_properties o, neg_mul, trace_neg] at this
  rwa [star_trivial, comparison_quad_form_eq_neg_trace c h]
theorem symplectic_index_card_le (b : ScaleAtLeast65536 R) (h : g ≤ R) : Fintype.card (SymplecticIndex g) ≤ E 1 R := GrowthBounds.le_E_one_of_Le b (by
  simpa using (Le.add (.pairSub h) (.pairSub h) : Le 99 R _))
theorem matrixTracedHeight.translateWitt {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : ScaleAtLeast65536 R) (l : Fintype.card ι ≤ R) (h : matrixTracedHeight j R A) :
    tracedHeight (j + 3) R A.trace := tracedHeight.sum2 b (.pairSub l) fun i => h i i
variable {c}
theorem comparison_matrix_traced_height (lin : BoundedGeneralizedInverse) (n : IsBoundedApproximation D R) (s : hermitianDataHeightAtMost c R) : matrixTracedHeight 11 (E 2 R) (logDeriv2 c ℚ) := by
  obtain ⟨b, ⟨n1, hSizeConstraint⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, matrixTracedHeight 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .pairSub (heightAtMost_of_int (hSizeConstraint i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (killingMatrix2 D.L ℚ) (b.E 1) (GrowthBounds.le_E_of_le 1 l) (GrowthBounds.le_E_of_le 1 l) fun i j => by
    convert tracedHeight.heightAtMost_E_succ (k := 0) b (((k i).mul b l (k j)).translateWitt b l) using 1
    simp [killingMatrix2, trace, mul_apply]
  have u := (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  rw [GrowthBounds.E_comp] at g2
  rw [logDeriv2, inv_eq_left_inv (B := G) (killing_mul_left_cancel (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, matrixTracedHeight 0 (E 2 R) (c.ρ i) := fun i x y => .pairSub (s.2.2.1 i x y) (GrowthBounds.le_E _ _)
  exact matrixTracedHeight.mul (b.E 2) (GrowthBounds.le_E_of_le 2 l) (fun i j => .pairSub (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (GrowthBounds.up (symplectic_index_card_le b s.1)) (r j)).translateWitt (b.E 2) (GrowthBounds.up (symplectic_index_card_le b s.1))
theorem height_dominated_of_entry_bounds (b : ScaleAtLeast65536 R) (h : g ≤ R) {A : MatrixFamily g ℚ} (a : ∀ i j, HeightAtMost2 R (A i j)) : SubdataAndModularForms.Db (E 2 R) A :=
  ⟨∏ p : SymplecticIndex g × SymplecticIndex g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (GrowthBounds.le_E_succ_of_Le b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.pairSub (GrowthBounds.le_E _ _)) (.mul (.pairSub (symplectic_index_card_le b h)) (.pairSub (symplectic_index_card_le b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : SymplecticIndex g × SymplecticIndex g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem convex_on : ApproximationFromGeneralizedInverse := fun lin D g m c R n s q τ q0 bal hBalancedSpec => by
  have b := n.1
  have hETwo := b.E 2
  have hTowerUpper := GrowthBounds.up (k := 2) (symplectic_index_card_le b s.1)
  choose d d0 d1 d2 using fun k => height_dominated_of_entry_bounds b s.1 (s.2.2.2 k)
  choose Z hDataZ using fun k => SubdataAndModularForms.T.clear (d2 k)
  have hZSingleEq : ∀ k, intMatrixToReal2 (Z k) = zCombination ℝ c (Pi.single k (d k)) := fun k => by
    rw [← Siegel2.ThetaAndLieBounds.T.toR_intCast2, show Siegel2.intToRat (Z k) = _ from hDataZ k, Siegel2.ThetaAndLieBounds.T.toR_smul, zCombination, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from realMatrix_one, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (height_dominated_of_entry_bounds b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, GrowthBounds.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨rho_linear_mem_lie_algebra c x, (rho_linear_bracket c x x').symm⟩, ⟨zCombination ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(hBalancedSpec y hy.1).1.1, (hBalancedSpec y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [SubdataAndModularForms.R.domainPairMatrix_eq_killing_of_mem hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, hZSingleEq k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, SubdataAndModularForms.R.symplectic_cast_iff.1 (by simpa [hZSingleEq] using HermitianTransfer.U.toFamily2 (c := c) local_uniformization 0 _), ?_, fun x _ => by rw [hZSingleEq]; exact central_commutes_rho c _ x⟩
    · have a : matrixTracedHeight 1 (E 2 R) (Siegel2.intToRat (Z k)) := (show Siegel2.intToRat (Z k) = _ from hDataZ k) ▸ matrixTracedHeight.smul (.pairSub (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .pairSub (s.2.2.2 k i j) (GrowthBounds.le_E _ _)
      have j : matrixTracedHeight 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [tracedHeight.ite6 False .one2, (matrixTracedHeight.one2 i j).neg2, matrixTracedHeight.one2 i j, tracedHeight.ite6 False .one2]
      have := (neg_le_abs _).trans (abs_le_of_heightAtMost (tracedHeight.heightAtMost_E_succ b ((((j.mul hETwo hTowerUpper fun x y => a y x).mul hETwo hTowerUpper j.mono).mul hETwo hTowerUpper a.mono).translateWitt hETwo hTowerUpper)))
      rw [← Int.cast_le (R := ℚ), symplecticTrace, Int.cast_neg, ← Siegel2.ThetaAndLieBounds.T.intToRat_trace, Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, Siegel2.ThetaAndLieBounds.T.rat_matrix_mul,
        Siegel2.ThetaAndLieBounds.T.intToRat_J, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact SubdataAndModularForms.R.intCast_matrix_injective (by rw [Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3, Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3, hZSingleEq, hZSingleEq]; exact central_commutes_central c _ _)
  · have p := hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)
    have := SubdataAndModularForms.R.dotProduct_le_trace_mul p (domain_mul_comparison_pos_semidef c hy.1 (hBalancedSpec y hy.1)) v
    rw [comparison_quad_form_eq_neg_trace c hy.1, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← real_cast_comparison,
      show (realMatrix (logDeriv2 c ℚ)).trace = ((logDeriv2 c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (abs_le_of_heightAtMost (tracedHeight.heightAtMost_E_succ b
      ((comparison_matrix_traced_height lin n s).translateWitt hETwo (GrowthBounds.le_E_of_le 2 (by simpa using n.2.1.1)))))) (SubdataAndModularForms.R.domainPairMatrix_nonneg2 hy.1 v))

end PureShimuraBounds2.B
