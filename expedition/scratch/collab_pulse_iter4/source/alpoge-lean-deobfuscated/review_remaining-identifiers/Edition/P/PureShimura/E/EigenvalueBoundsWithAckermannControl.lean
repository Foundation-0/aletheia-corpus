/- Reading edition
Repeats eigenvalue and span height lemmas, then bounds an explicit nested polynomial
expression by a fast-growing function to derive a minimal span bound.
-/

import P.SpecialPoints.T.TwoVarietyUniformityPrerequisites
import P.PureShimura.A.AckermannExplicitConstants
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.S.SpanProjectionOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.PeriodDomainPowers
open Matrix PureShimura2.L
open scoped ComplexOrder
open PureShimura2.LinearGroup.HeightBoundedSubspaces hiding CutOutInWeight2
open ThetaMatrixArithmetic (queryKey)
open scaleFactor5.SpanProjection (eq_zero_of_posDef_adjoint_trace)

section
variable {n X : ℕ} {U : RationalSubspace n} {μ : ℂ}
def consistentBlockSum (B : SquareMatrix n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem eigenvalue_iff_charpoly_eval {B : SquareMatrix n ℂ} : consistentBlockSum B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem eigenvalue_iff_charpoly2 {B : SquareMatrix n ℤ} : consistentBlockSum (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [eigenvalue_iff_charpoly_eval, charpoly_map, Polynomial.eval_map_algebraMap]
theorem norm_eval_le_monomial_bound {B : SquareMatrix n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : consistentBlockSum (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem eval_smul_of_homogeneous {e B : SquareMatrix n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ consistentBlockSum B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := eigenvalue_iff_charpoly_eval.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem eigenvalue_re_eq_zero_of_skew {Q B : SquareMatrix n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : consistentBlockSum (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((pos_coeff h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : SquareMatrix n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : Vec2 n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* queryKey G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have hAevalMapZero : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (hAevalMapZero σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, hAevalMapZero σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : Vec2 n ℚ) l, (s ᵥ* queryKey (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (hAevalMapZero σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem vecMul_cast_eq_sum2 (s : Vec2 n ℚ) (A : SquareMatrix n ℤ) : s ᵥ* queryKey A = ∑ j, s j • matrixCentralizer (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem realCast_vecMul_eq_sum (s : Vec2 n ℚ) (A : SquareMatrix n ℤ) : countable_algebraicClosure_rat (s ᵥ* queryKey A) = ∑ j, (s j : ℝ) • countable_algebraicClosure_rat (matrixCentralizer (A j)) := funext fun _ => by simp [vecMul_cast_eq_sum2, countable_algebraicClosure_rat]
theorem exists_bounded_basis_matrix2 (h : LinearGroup.SpannedByBounded U X) : ∃ A : SquareMatrix n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, matrixCentralizer (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* queryKey A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : Vec2 n ℤ, (∀ i, |a i| ≤ X) ∧ matrixCentralizer a ∈ U ∧ ∀ x, ε x = j → matrixCentralizer a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = matrixCentralizer 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ vecMul_cast_eq_sum2 s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [vecMul_cast_eq_sum2]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => matrixCentralizer (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem sub2 {c : ℕ} (h : stripRegion n c) : ∀ (T : RationalSubspace n) (A G : SquareMatrix n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* queryKey A = x) →
    (∀ s, s ᵥ* queryKey A ∈ T ↔ s ᵥ* queryKey G = 0) → LinearGroup.SpannedByBounded T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (queryKey A).vecMulLinear).1 (indicator2 (h (T.comap (queryKey A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => rowSchedule q fun j => a j i⟩
end

variable {D : Datum2} {U M : RationalSubspace D.n} {y : Vec2 D.n ℝ}
theorem consequence_of_common_and_shared (h : D.TorsionMatrixCompatibility M y) : ∃ e : SquareMatrix D.n ℚ, (∀ z, realMatrix e *ᵥ z ∈ project2 M ∧ ∀ x ∈ project2 M, (z - realMatrix e *ᵥ z) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0) ∧ realMatrix e * realMatrix e = realMatrix e ∧
    (∀ x ∈ project2 M, realMatrix e *ᵥ x = x) ∧ (realMatrix e)ᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * realMatrix e ∧
      ∀ x, (∀ z ∈ project2 M, ad D.L ℝ x *ᵥ z ∈ project2 M) → realMatrix e * ad D.L ℝ x = ad D.L ℝ x * realMatrix e := by
  choose b b1 b2 using fun i => exists_killing_orthogonal_projection M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span h _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) (Pi.single i 1)
  have k : ∀ z, realMatrix (of b)ᵀ *ᵥ z ∈ project2 M ∧ ∀ x ∈ project2 M, (z - realMatrix (of b)ᵀ *ᵥ z) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show realMatrix (of b)ᵀ *ᵥ z = ∑ i, z i • countable_algebraicClosure_rat (b i) from funext fun j => by simp [realMatrix, countable_algebraicClosure_rat, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (project2 M).smul_mem _ (cast_mem_realSpan (b1 i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - countable_algebraicClosure_rat (b i) = countable_algebraicClosure_rat (Pi.single i 1 - b i) from funext fun j => by
      simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], killing_orthogonal_extends_to_real_span (b2 i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize realMatrix (of b)ᵀ = w at k
  have f : ∀ x ∈ project2 M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (killing_nondegenerate_on_real_span h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, killing_symm, s v, killing_symm], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (killing_nondegenerate_on_real_span h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, killing_ad_mulVec_left, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem ideal_bounded (h : D.IsAdmissibleExtension U y) (l : D.hFinMod U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.partner y, ad D.L ℚ x *ᵥ z ∈ D.partner y := by
  have m := admissible_minimal_subspace h.1
  have le : D.partner y ≤ U := sInf_le h.2
  have e : project2 (D.partner y) ⊓ D.pp y = project2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 le)) (by
    rw [finrank_inf_pp_eq_two_mul (compatible_of_admissible h), finrank_inf_pp_eq_two_mul (compatible_of_admissible m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.partner y ≤ D.partner y ⊓ LinearGroup.commutatorPreimage D U (D.partner y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, mem_commutatorPreimage_iff.2 fun x u => by
      rw [base_scale_input]; exact add_mem (m.2.1 _ (mem_commutatorPreimage_iff.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (mem_commutatorPreimage_iff.1 q.2 x u))⟩,
    mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 m.2.2 φ, mem_commutatorPreimage_iff.2 fun x u => by
      rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec]; exact neg_mem (mem_real_span_iff_rho_add_central.1 (e.ge ⟨(compatible_of_admissible h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => mem_commutatorPreimage_iff.1 (this k).2 x u
theorem killingForm_cast (a b : Vec2 D.n ℚ) : countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat b = (a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b : ℚ) := by simp [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct]
theorem ad_cast_map_eq (a : Vec2 D.n ℤ) : (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [ad_rat_cast_real, ad_cast_int]; ext; simp [realMatrix, queryKey]

open PureShimuraBounds2.K in
set_option synthInstance.maxSize 9999 in
theorem nested_pow_le_A_nine {n c κ : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 κ) (l : n ≤ κ) (lc : c ≤ PureShimuraBounds2.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ PureShimuraBounds2.A 9 κ := by
  have k : levelPowerOperator (ackScale 0 (size_bound_mono_ack b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : levelPowerOperator (ackScale 0 (size_bound_mono_ack b)) n 0 := ⟨l.trans k.le⟩
  have : levelPowerOperator (ackScale 0 (size_bound_mono_ack b)) c 0 := ⟨lc⟩
  have : levelPowerOperator (ackScale 0 (size_bound_mono_ack b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨le_affineLineGrading_of_le _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (le_affineLineGrading_of_le _ _ 99).trans (iterate_le_ack_nine b)
open Polynomial in
theorem relation_consequence_of_bounds : PureShimuraBounds2.G.MinimalSubspaceSpanBound := fun D κ hCoreInput hScaleChain => by
  obtain ⟨c, lc, hc⟩ := exists_cut_out_exponent_bound hCoreInput hScaleChain.1
  have ha := sub2 hc
  have hb := hc.cut2
  have hκ := ad_entry_bound hScaleChain
  have hk := killing_matrix_entry_bound hScaleChain
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (poly_eval_le_pow (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact nested_pow_le_A_nine hCoreInput hScaleChain.1 lc)))
  have m := admissible_minimal_subspace h.1
  have le : D.partner y ≤ U := sInf_le h.2
  have id := ideal_bounded h l
  have hDerivedCondition := mem_periods_of_mem_domain h.1
  obtain ⟨e, e1, e2, hPairingBound, hProjection, hCentralizerBounds⟩ := consequence_of_common_and_shared (compatible_of_admissible m)
  have hAppliedBounds := fun x u => hCentralizerBounds x (bracket_mem_of_generators (fun x u z k => cast_mem_realSpan (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := exists_bounded_basis_matrix2 sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (realMatrix e * (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A j))) * ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := eval_smul_of_homogeneous (e := Complex.ofRealHom.mapMatrix (realMatrix e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A j))) *
      ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (hAppliedBounds _ (cast_mem_realSpan (a2 j))) (hAppliedBounds _ (cast_mem_realSpan (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from ad_cast_map_eq (A j), show Complex.ofRealHom.mapMatrix _ = _ from ad_cast_map_eq (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, show (realMatrix _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, eigenvalue_iff_charpoly2.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (norm_eval_le_monomial_bound fun i i' => rowSchedule (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : LinearGroup.SpannedByBounded (U ⊓ D.lieCenter (D.partner y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* queryKey (of G)) l = (realMatrix e * ad D.L ℝ (countable_algebraicClosure_rat (s ᵥ* queryKey A)) * ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A l)))).trace := fun l => by
      simp only [realCast_vecMul_eq_sum, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [vecMul_cast_eq_sum2, matrixCentralizer]
    generalize s ᵥ* queryKey A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, cast_mem_realSpan_iff.1 (mem_realSpan_centralizer_iff.2 fun t w => ?_)⟩⟩
    · rw [hAppliedBounds _ (cast_mem_realSpan u), show ad D.L ℝ (countable_algebraicClosure_rat z) * realMatrix e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 (cast_mem_realSpan k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : twistMatrix D.L y *ᵥ countable_algebraicClosure_rat z ∈ project2 U := by
      rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (cast_mem_realSpan u) ((project2 U).smul_mem _ (realSpan_isSub h.2.1 _ h.2.2 _ (realSpan_isSub h.2.1 _ h.2.2 _ (cast_mem_realSpan u))))
    have t0 : (realMatrix e * ad D.L ℝ (countable_algebraicClosure_rat z) * ad D.L ℝ (twistMatrix D.L y *ᵥ countable_algebraicClosure_rat z)).trace = 0 := (realSpan_le_iff (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (realMatrix e * ad D.L ℝ (countable_algebraicClosure_rat z)) ∘ₗ adLinear D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact realCast_vecMul_eq_sum s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (realMatrix e) (twistMatrix D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (hAppliedBounds y h.2.2) 2).smul_right _)
    have c2 := isAut_involution hDerivedCondition.1 (twistMatrix D.L y *ᵥ countable_algebraicClosure_rat z)
    rw [encoding_of_combined_input hDerivedCondition] at c2
    have := eq_zero_of_posDef_adjoint_trace (m := realMatrix e * ad D.L ℝ (countable_algebraicClosure_rat z)) (m' := -(ad D.L ℝ (twistMatrix D.L y *ᵥ countable_algebraicClosure_rat z) * realMatrix e)) (hodgeMetric_posDef2 hDerivedCondition) (by
      rw [transpose_mul, extendModuli]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (countable_algebraicClosure_rat z))ᵀ * hProjection * twistMatrix D.L y) - ad_transpose_killing (L := D.L) (countable_algebraicClosure_rat z) * realMatrix e * twistMatrix D.L y +
        killingMatrix2 D.L ℝ * ad D.L ℝ (countable_algebraicClosure_rat z) * c1.eq - killingMatrix2 D.L ℝ * c2 * realMatrix e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [ad_mul_vec_antisymm, ← hPairingBound t w, mulVec_mulVec, ← hAppliedBounds _ (cast_mem_realSpan u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := exists_bounded_basis_matrix2 s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← ad_bracket_eq_commutator, mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (a2 j).2) y m.2.2, ad_zero])
  have cc' : ∀ j, Commute (D.complexAdjoint y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← ad_cast_map_eq, Datum2.complexAdjoint, ad_complexify]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have hMapNeg : ∀ B : SquareMatrix D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => eval_smul_of_homogeneous (projections_idempotent h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 hLeMul3 using fun j => eval_smul_of_homogeneous (projections_idempotent h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, consistentBlockSum ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨eigenvalue_re_eq_zero_of_skew (hodgeMetric_posDef2 hDerivedCondition) (by
      have : Commute (twistMatrix D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [extendModuli]
      linear_combination (norm := noncomm_ring) -(ad_transpose_killing (L := D.L) (countable_algebraicClosure_rat (matrixCentralizer (A j))) * twistMatrix D.L y) - killingMatrix2 D.L ℝ * this.eq) (ad_cast_map_eq _ ▸ v),
      norm_eval_le_monomial_bound (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_iff_charpoly2, hMapNeg] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_iff_charpoly2, hMapNeg]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (hLeMul3 j k).imp_right .inr])
  let I : RationalSubspace D.n := U ⊓ ⨅ t ∈ D.partner y, (ofReal_dotProduct t).comap (killingMatrix2 D.L ℚ).mulVecLin
  have hMemIff : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.partner y, t ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.TorsionMatrixCompatibility V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span n _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span fun t b => (killing_symm ..).trans (k t b))) j)
  have s2 : LinearGroup.SpannedByBounded I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, mem_centralizer_iff2.2 fun t w => nd (compatible_of_admissible m) _ (ad_mul_vec_antisymm t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((killing_ad_mulVec_left ..).symm.trans (((hMemIff z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (s ᵥ* queryKey A) : ℝ) by
      simp only [realCast_vecMul_eq_sum, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, killing_eq_trace_ad_mul, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.bracket2 y = Complex.I • D.complexAdjoint y by rw [Datum2.pm, Datum2.bracket2]; module,
        smul_mul_assoc, trace_smul, ← ad_cast_map_eq, Datum2.complexAdjoint, ad_complexify]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, hMemIff, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* queryKey A = z at *
    refine ⟨fun k => (killing_symm ..).trans (killing_orthogonal_extends_to_real_span (fun t w => (killing_symm ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.partner y ≤ D.partner y ⊓ ofReal_dotProduct (killingMatrix2 D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (killingMatrix2 D.L ℚ *ᵥ z) _).trans ?_⟩,
      mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [killing_ad_mulVec_left, mem_centralizer_iff2.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, realMatrix_mulVec_cast, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (killingMatrix2 D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have hCastKillingMulVec : ∀ z, matrixCentralizer (killingMatrix2 D.L ℤ *ᵥ z) = killingMatrix2 D.L ℚ *ᵥ matrixCentralizer z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (killingMatrix2 D.L ℤ *ᵥ ·) '' {z | matrixCentralizer z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (rowSchedule (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, hCastKillingMulVec z ▸ ((hMemIff _).1 u.1).2 t w]
  have hExistsSubMemI : ∀ t ∈ U, ∃ b ∈ D.partner y, t - b ∈ I := fun t u => (exists_killing_orthogonal_projection _ (fun w a k => nd (compatible_of_admissible m) w a fun t b => (killing_symm ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (hMemIff _).2 ⟨sub_mem u (le v.1), fun t w => (killing_symm ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := hExistsSubMemI t ((c2 t).2 fun s w => k s (.inl w))
  have o := indicator2 (W := (ofReal_dotProduct t).comap (killingMatrix2 D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (hCastKillingMulVec z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (compatible_of_admissible h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := hExistsSubMemI s u
  rw [← sub_add_cancel s b', add_dotProduct, ((hMemIff _).1 v).2 b' w', add_zero, killing_symm, sub_dotProduct, ((hMemIff _).1 v').2 b w, sub_zero]
  exact o v'

end PureShimura2.FiniteCoords.PeriodDomainPowers
