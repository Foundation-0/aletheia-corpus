/- Reading edition
Controls reduction-theory constants. It shows Siegel-type conditions persist under block
sums, produces reduction matrices with bounded inverses, and bounds cell assignments and
block-sum entries.
-/

import P.SpecialSubvarieties.S.SecondaryBranchSpecializationConditions
import P.Shimura.S.SiegelReductionComparisons
import P.SpecialSubvarieties.E.ExtensionDegreeBoundAssembly
import P.Siegel.E.ExplicitReducedHodgeMetricBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraComponentBounds.extendedDegree
open Matrix Module PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.L MixedShimura3.D
open PureShimura2.LinearGroup.ResidueSubspaceFamily (taggedConsistencyRows exists_basis_of_siegelModel termModel AuxVar2)
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR LaurentPoly)
open PureShimuraBounds2 (CellAssignment)
open GrowthBounds (E Le)
open ZilberPink3.S (ad segmentProfile pow_le_of_le_max)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

theorem laurentPoly_of_surjective_pullback (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → LaurentPoly c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → LaurentPoly (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have k1_2 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨hWidth, hChiPos, hTernaryWeights, hScaleLe⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 hChiPos
  refine ⟨matrix_ext_of_dot_mul_vec fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, hWidth, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ hTernaryWeights a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (hScaleLe (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le k1_2) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem siegel_bound_blockSum (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : LinearGroup.IsProductDatum e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : IntGL E.n) y y', η.1 = LinearGroup.shiftedVertexProduct e P.1 P'.1 → D.IntegralChangeOfBasis P c y → D'.IntegralChangeOfBasis P' c y' →
      E.IntegralChangeOfBasis η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (LinearGroup.prob e y y') := by
  have k := laurentPoly_of_surjective_pullback (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, LinearGroup.prob e χ χ', k e _ _ _ e.surjective
    ((funext paired_vector_apply_equiv : LinearGroup.prob e χ χ' ∘ e = _).symm ▸ ((mulVec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := exists_paired_vector e u
  obtain ⟨v, v', rfl⟩ := exists_paired_vector e v
  have t : ∀ (A : SquareMatrix D.n ℝ) B, (LinearGroup.shiftedVertexProduct e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_diagonal_apply_equiv]
  rw [(funext paired_vector_apply_equiv : LinearGroup.prob e u u' ∘ e = _), (funext paired_vector_apply_equiv : LinearGroup.prob e v v' ∘ e = _), fromBlocks_mulVec, dotProduct_conj, q,
    LinearGroup.SubmoduleModel.block_diag_map _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_conj, twisted_killing_pairing_eq, h.1, block_diagonal_mulVec_pair,
    LinearGroup.SubmoduleModel.block_diag_mul, t]
  ring
theorem exists_reduction_matrix (a : OptimalSubvarietyInputs) {g : ℕ} {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π} (h : termModel D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : IntGL D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ siegelProof g,
      LaurentPoly c₁ (Siegel2.extendModuli τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.IntegralChangeOfBasis P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (SymplecticIndex g × SymplecticIndex g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := laurentPoly_of_surjective_pullback (Fin D.n) (SymplecticIndex g × SymplecticIndex g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := exists_quadratic_monomial_index h.toAuxVar2
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, taggedConsistencyRows, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.hSubstitutionInput _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.hCoefficientNorm g).1 τ t).1)
  have j' : ∀ X : MatrixFamily g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [dotProduct_conj, twisted_killing_pairing_eq, trace_ad_eq_scaled_trace h.toAuxVar2, trace_ad_eq_scaled_trace h.toAuxVar2, h.monoElt, h.monoElt, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from tensor2 (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_eq_of_infinitesimally_symplectic (h.repMatrix _), J_transpose, Siegel2.extendModuli, h.hcLe2 τ t]
  rw [h.hcLe2 τ t] at j
  generalize taggedConsistencyRows ℝ b (π τ) = Y at *
  generalize taggedConsistencyRows ℝ b (_ *ᵥ u) = A
  generalize taggedConsistencyRows ℝ b (_ *ᵥ v) = B
  have k1_2 := congrArg (fun X => (A * (X * B)).trace) j
  have hTraceEq := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at k1_2 hTraceEq ⊢
  linear_combination (-(g : ℝ) - 1) * (k1_2 + hTraceEq)

theorem cell_assignment_of_inv_bound {n x : ℕ} (P : IntGL n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : CellAssignment (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem cellAssignment_mono2 {n x y : ℕ} {P : IntGL n} (h : CellAssignment x P) (l : x ≤ y) : CellAssignment y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem blockSum_entry_bound {D D' E : Datum2} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : SquareMatrix D.n ℤ} {B : SquareMatrix D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |LinearGroup.shiftedVertexProduct e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [LinearGroup.SubmoduleModel.block_diagonal_apply_equiv]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem growth_property_of_reduction (a : OptimalSubvarietyInputs) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) : firstBlockLevelBound := by
  rintro g r ⟨D, hDSpec, E', _, π, e, s, p⟩ R hg ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero, hS4⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  dsimp only at *
  have hR : GrowthBounds.ScaleAtLeast65536 R := s1.1
  have hRLarge : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := Siegel2.explicit_reduced_metric_bounds g (1 / Siegel2.N.reduce2 g) (by unfold Siegel2.N.reduce2; positivity) (E 1 R) (hR.E 1) (GrowthBounds.le_E_of_le 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (ZilberPink3.S.dimension_constant_le_E_one hR hg))
  rw [GrowthBounds.E_comp] at c1
  obtain ⟨P₁, hP1Bound, hP1Integral⟩ := exists_reduction_matrix a h c0
  have t := (prod_pow_bounds g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .pairSub (GrowthBounds.le_E_of_le 3 l)
  have n1 : Le 0 (E 3 R) 1 := .discriminant_estimates_le_bound
  have hLeZero : Le 0 (E 3 R) 2 := .discriminant_estimates_le_bound
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => GrowthBounds.up (GrowthBounds.le_E_succ_of_Le hR (l.mono o))
  have g1 : CellAssignment (E 9 R) P₁ := cellAssignment_mono2 (cell_assignment_of_inv_bound (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := hP1Bound k i
    obtain ⟨Q, hFrameCond, hFrameAux, hFrameBound, hFrameSpec⟩ := hS4 i p q
    rw [LinearGroup.ResidueSubspaceFamily.basisCombination_single] at hFrameSpec
    have := (algebraic_height_properties R (algebraMap ℚ ℂ (b i p q)) ⟨Q, hFrameCond, hFrameAux, hFrameBound, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ hFrameSpec).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (segmentProfile (A s2.2.1.1).factorial3 (pow_le_of_le_max (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := cellAssignment_mono2 u (GrowthBounds.le_E 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (SymplecticIndex g × SymplecticIndex g)) := (segmentProfile (ad (A hg) (A hg)) (ad (A hg) (A hg))).of_le2 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin hDSpec.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).of_le2 (by simp)
  have nu := up (segmentProfile (segmentProfile (pow_le_of_le_max (Le.pairSub (j := 0) le_rfl) hLeZero) (segmentProfile (ad (segmentProfile hLeZero (A hg)) hLeZero) (ad (pow_le_of_le_max cg hLeZero) n1))) (ad (pow_le_of_le_max ce hLeZero) n1)) (by norm_num)
  have hTowerE3 := GrowthBounds.le_E 3 R
  have k := fun c c0 => siegel_bound_blockSum a.G.f.hSubstitutionInput p (c := c) c0 P₁ P ⟨LinearGroup.shiftedVertexProduct e P₁.1 P.1, LinearGroup.shiftedVertexProduct e P₁⁻¹.1 P⁻¹.1,
    by rw [LinearGroup.SubmoduleModel.block_diag_mul, P₁.mul_inv, P.mul_inv, LinearGroup.SubmoduleModel.block_diag_one], by rw [LinearGroup.SubmoduleModel.block_diag_mul, P₁.inv_mul, P.inv_mul, LinearGroup.SubmoduleModel.block_diag_one]⟩ (π (MixedShimura2.tau2 x.1)) x.2 rfl
  replace hP1Integral := hP1Integral _ t.1 (k₁ _ t).1
  have hTowerE9 := GrowthBounds.le_E 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (SymplecticIndex g × SymplecticIndex g) = y at *
  generalize Fintype.card (Fin hDSpec.n ⊕ Fin D.n) = z at *
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have hQPrimePos : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨blockSum_entry_bound e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, blockSum_entry_bound e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    integralChange_mono_const a (by positivity) ?_ (k _ c2 (integralChange_mono_const a c2 ?_ hP1Integral) (integralChange_mono_const a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast hTowerE3.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end ShimuraComponentBounds.extendedDegree
