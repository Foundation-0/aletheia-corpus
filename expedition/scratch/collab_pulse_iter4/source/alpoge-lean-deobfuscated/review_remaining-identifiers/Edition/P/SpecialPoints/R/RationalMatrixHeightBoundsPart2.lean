/- Reading edition
Tracks iterated height bounds for rational matrix entries through sums, products,
determinants and inverses, bounding structure constants, adjoint and Killing matrices, and
characterizing a fixed-space kernel.
-/

import P.PureShimura.S.SubalgebraInvolutionTransport
import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.R.RationalInnerInversesAndApproximation
import P.PureShimura.C.CentralizerHeightBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.W.CoordPolynomial
open Matrix PureShimura2 PureShimura2.L PureShimura2.ModularFunctionBounds.SameWeightHeightLe AlgebraicHeight Submodule
open PureShimura2.W (boundedIntegralGeneratorData isIrreducibleDatum AdmissibleExtension hasBoundedDenominator)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem iterate_add_apply_rev2 (i k R : ℕ) : scale2^[k + i] R = scale2^[i] (scale2^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem exists_approx (h : flagWeightsSatisfy N q) : flagWeightsSatisfy N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := ReducedFourVertexData (scale2^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => alg_bound_mono (h i j) (iterated_scale_mono e R)
theorem Q.translateWitt (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (algebraic_height_properties : K.algebraicHeightProperties)
include algebraic_height_properties
theorem nat_ceil_le (h : flagWeightsSatisfy N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((algebraic_height_properties N _ (exists_approx h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : ReducedFourVertexData N M) : hasBoundedDenominator N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((algebraic_height_properties N _ (exists_approx (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : ScaleAtLeast65536 R)
include g
theorem eq_zero_of_zsmul_eq_zero (k : ℕ) : 2 ≤ scale2^[k] R := le_trans (le_trans (by norm_num) g) (ground_le_iterated_scale k R)
theorem signMatrix {z : ℤ} (h : |z| ≤ 1) : flagWeightsSatisfy (scale2^[k] R) (z : ℚ) := have := eq_zero_of_zsmul_eq_zero g k; of_int_cast_abs_le (by omega) (by omega)
theorem Q.entrywise_bound_of_index_le (h : Q R k M) (e : k ≤ 16384 := by omega) : ReducedFourVertexData (A 1 R) M := fun i j => alg_bound_mono (h i j) (iterate_le_A_one_of_large g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => iterate_add_apply_rev2 4 k R ▸ bounded_add4 (h i j) (h' i j) (eq_zero_of_zsmul_eq_zero g k)
theorem Q.smul (p : flagWeightsSatisfy (scale2^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => iterate_add_apply_rev2 4 k R ▸ bounded_mul6 p (h i j) (eq_zero_of_zsmul_eq_zero g k)
theorem Q.one2 [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using signMatrix g h, by simpa using signMatrix g (z := 0) (by simp)]
theorem scaleChain [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, flagWeightsSatisfy (scale2^[k] R) (u i)) (r : ∀ i, flagWeightsSatisfy (scale2^[k] R) (v i)) :
    flagWeightsSatisfy (scale2^[k + 8] R) (∑ i, u i * v i) :=
  iterate_add_apply_rev2 4 (k + 4) R ▸ bounded_sum4 (n.trans (ground_le_iterated_scale _ R)) fun i _ => iterate_add_apply_rev2 4 k R ▸ bounded_mul6 (p i) (r i) (eq_zero_of_zsmul_eq_zero g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => scaleChain g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : flagWeightsSatisfy (scale2^[k + 12] R) M.det := by
  rw [det_apply', iterate_add_apply_rev2 4 (k + 8)]
  refine bounded_sum4 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (iterated_scale_mono (by omega : 1 ≤ k + 8) R))
  · rw [iterate_add_apply_rev2 4 (k + 4)]
    exact bounded_mul6 (signMatrix g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (iterate_add_apply_rev2 4 k R ▸ bounded_prod3 (n.trans (ground_le_iterated_scale k R)) fun i _ => h _ i) (eq_zero_of_zsmul_eq_zero g _)
theorem Q.inv2 : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (bounded_inv (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using signMatrix g (z := 1) le_rfl, by simpa using signMatrix g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : LieLattice2 n} (s : Small2 L R)
include s
theorem structConst_heightBound (i j l) : flagWeightsSatisfy (scale2^[k] R) (L.c i j l : ℚ) :=
  of_int_cast_abs_le ((s.2 i j l).trans (Nat.cast_le.2 (ground_le_iterated_scale k R))) (one_le_two.trans (eq_zero_of_zsmul_eq_zero g k))
theorem adjoint_lie {v : Vec2 n ℚ} (h : ∀ i, flagWeightsSatisfy (scale2^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using scaleChain g ((Fintype.card_fin n).trans_le s.1) h fun i => structConst_heightBound g s i x y
theorem killingMatrix_heightBound : Q R 12 (killingMatrix2 L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := bounded_sum4 (s := Finset.univ) (c.trans (ground_le_iterated_scale _ R)) fun x _ => scaleChain (k := 0) g c (structConst_heightBound g s i x) (structConst_heightBound g s j · x)
  rw [← iterate_add_apply_rev2] at this
  simpa [killingMatrix2, trace, mul_apply] using this
end
variable {D H : Datum2} {t : SquareMatrix D.n ℚ} {φ ψ} {z : Vec2 D.n ℝ}
omit g in
theorem mem_fixedSpace_iff_ad_mulVec (tt : t * t = 1) {x : Vec2 D.n ℚ} : countable_algebraicClosure_rat x ∈ transport2 D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : Vec2 D.n ℝ, realMatrix (1 + t) *ᵥ u = ∑ i, u i • countable_algebraicClosure_rat ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, realMatrix, countable_algebraicClosure_rat, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [realMatrix_mulVec_cast, ratVec_cast_injective.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => ratVec_cast_injective ((ad_cast_mulVec_cast _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using involution_fix_one_add tt (Pi.single i 1)
  · have : ad D.L ℝ (realMatrix (1 + t) *ᵥ u) *ᵥ countable_algebraicClosure_rat x = 0 := by
      rw [e, ad_sum, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [ad_smul, smul_mulVec]; exact smul_eq_zero_of_right _ ((ad_cast_mulVec_cast _ _).trans ((congrArg countable_algebraicClosure_rat (h i)).trans o))
    rwa [cast_add7, realMatrix_one, add_mulVec, one_mulVec, p, ← two_smul ℝ u, ad_smul, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem xs2 (algebraic_height_properties : K.algebraicHeightProperties) (kernelBound : K.boundedIntegralKernelStatement) (tt : t * t = 1) (s : Small2 D.L R) (h : ReducedFourVertexData R t) (W : ℕ) : span ℝ (scaledOrbitSet D t W) ≤ span ℝ (scaledOrbitSet D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, hMKer⟩ : ∃ M : Option (Fin D.n) → SquareMatrix D.n ℚ, (∀ i, ReducedFourVertexData (A 1 R) (M i)) ∧ ∀ x, countable_algebraicClosure_rat x ∈ transport2 D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.one2 g _ le_rfl)).entrywise_bound_of_index_le g, fun i => (adjoint_lie g s (((Q.one2 g _ le_rfl).add g h0).translateWitt i)).entrywise_bound_of_index_le g⟩, fun _ => mem_fixedSpace_iff_ad_mulVec tt⟩
  have u : ∀ x : Vec2 D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ countable_algebraicClosure_rat x ∈ transport2 D t := fun x => by
    simp only [hMKer, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (kernelBound _ (A 1 R) _ (Setup6.hundred_le_lam g) (Setup6.standardProductBasis ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => exists_approx (m1 p.1 p.2 j.1))).1
    (matrixCentralizer v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (scaledOrbitSet D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, hxDen⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (hxDen i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |countable_algebraicClosure_rat x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (hxDen i).2
  have b : ∀ i j, |killingMatrix2 D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (algebraic_height_properties _ _ (exists_approx ((killingMatrix_heightBound g s).entrywise_bound_of_index_le g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← realMatrix_killingMatrix]
  refine (neg_le_abs _).trans ((B.HeightLinearAlgebra.hbStep s.1 a fun i => B.HeightLinearAlgebra.hbStep s.1 (b i) a).trans ?_)
  exact_mod_cast Setup6.up (Setup6.segmentProfile g (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile g (Setup6.up le_rfl) (Setup6.segmentProfile g (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile (j := 2) g
    (Setup6.ad g le_rfl (Setup6.constantLift g (by decide))) le_rfl))))
theorem bounds_of_descended_height_witness (algebraic_height_properties : K.algebraicHeightProperties) (kernelBound : K.boundedIntegralKernelStatement) (Y : EmbeddingData D H t φ ψ z q) (tt : t * t = 1) (s : Small2 D.L R) (s' : Small2 H.L R) (h : ReducedFourVertexData R t) (p : ReducedFourVertexData R φ) :
    (flagWeightsSatisfy (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ ReducedFourVertexData (A 1 R) ψ ∧
      (hasBoundedDenominator (A 2 R) t ∧ hasBoundedDenominator (A 2 R) φ ∧ hasBoundedDenominator (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (scaledOrbitSet D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := killing_det_ne_zero (R := ℚ) H.mem
  have hMulBound := p0.translateWitt.mono.mul g c (killingMatrix_heightBound g s)
  have hAdjK := Y.k ▸ hMulBound.mul g c p0.mono
  have e : ψ = (q • killingMatrix2 H.L ℚ)⁻¹ * (φᵀ * killingMatrix2 D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have hAdjE := e ▸ (hAdjK.inv2 g c').mul g c' hMulBound.mono
  have hApplied := ((hAdjK.mul g c' ((killingMatrix_heightBound g s').inv2 g c')).entrywise_bound_of_index_le g) ⟨0, ModularFunctionBounds.GaloisTransferData.hNormLeR Y.S.hom.1⟩ ⟨0, ModularFunctionBounds.GaloisTransferData.hNormLeR Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hApplied
  have hComponent := (algebraic_height_properties _ _ (exists_approx hApplied)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : ReducedFourVertexData (A 1 R) M) => ModularFunctionBounds.GaloisTransferData.denomBound_mono (den algebraic_height_properties h) (Setup6.toPoint2 g le_rfl)
  exact ⟨⟨hApplied, by have := hComponent.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, hComponent.1, nat_ceil_le algebraic_height_properties hApplied, nat_ceil_le algebraic_height_properties (bounded_inv hApplied)⟩, hAdjE.entrywise_bound_of_index_le g,
    ⟨f (Q.entrywise_bound_of_index_le (k := 0) g h), f (p0.entrywise_bound_of_index_le g), f ((p0.mono.mul g c' hAdjE).entrywise_bound_of_index_le g)⟩, Y.xs2.elim fun W => (xs2 g algebraic_height_properties kernelBound tt s h W ·)⟩
theorem exists_bounded_commuting_extension (s₀ : isIrreducibleDatum D) (s : Small2 D.L R) (c : ∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) (d : hasBoundedDenominator (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, AdmissibleExtension D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ boundedIntegralGeneratorData D', ω * t' = t' * ω) ∧ hasBoundedDenominator ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold slack
    repeat' first | exact Setup6.standardProductBasis ‹_› | exact Setup6.up ‹_› | exact Setup6.constantLift g (by decide) | with_reducible first | apply Setup6.ad g | apply Setup6.segmentProfile g | apply Setup6.scale2 g | apply Setup6.toPoint2 g), h.2⟩

end PureShimuraBounds2.W.CoordPolynomial
