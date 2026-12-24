/- Reading edition
Translates polynomial and infinity lattice expansions into rational function coordinates
and uses matrix transformations to transfer spanning and coefficient conditions between
families.
-/

module
public import P.Arithmetic.I.IntegralBasisStatements
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField

namespace RationalLatticeBasisTransfer

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def regularAtInfinitySubring (k : Type) [Field k] : Subring (RatFunc k) where
  carrier := {r | r.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [RatFunc.intDegree_mul hx0 hy0]
    omega
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    simpa using hx

def polynomialSubring2 (k : Type) [Field k] : Subring (RatFunc k) := (algebraMap k[X] (RatFunc k)).range

theorem mem_polynomial_subring_iff2 {r : RatFunc k} : r ∈ polynomialSubring2 k ↔ ∃ p : k[X], algebraMap k[X] (RatFunc k) p = r :=
  RingHom.mem_range

theorem sum_mul_eq_vec_mul_expansion (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (r : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j) :
    ∑ l, φ (r l) * u l = ∑ j, φ (Matrix.vecMul r M j) * v j := by
  simp only [hu, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem row_expansion_eq_matrix_mul (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (M N : Matrix ι ι (RatFunc k))
    (v w : ι → K) (hWitness : ∀ j, v j = ∑ l, φ (N j l) * w l) (i : ι) :
    ∑ j, φ (M i j) * v j = ∑ l, φ ((M * N) i l) * w l := by
  rw [sum_mul_eq_vec_mul_expansion φ (M i) N v w hWitness]
  rfl

theorem identity_row_expansion (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) :
    ∑ l, φ ((1 : Matrix ι ι (RatFunc k)) i l) * w l = w i := by
  simp [Matrix.one_apply]

theorem transfer_subring_expansion (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (S : Subring (RatFunc k))
    (M : Matrix ι ι (RatFunc k)) (hM : ∀ i j, M i j ∈ S) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j)
    (x : K) (hx : ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * u l) :
    ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * v l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨Matrix.vecMul r M, fun j => ?_, sum_mul_eq_vec_mul_expansion φ r M u v hu⟩
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hr l) (hM l j)


theorem mem_infinity_iff_int_degree_nonpos {r : RatFunc k} : r ∈ regularAtInfinitySubring k ↔ r.intDegree ≤ 0 := Iff.rfl

theorem inverse_entry_regular_at_infinity {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι (RatFunc k))
    (hQ : ∀ i j, Q i j ∈ regularAtInfinitySubring k) (hIndexWeightEq : Q.det.intDegree = 0) (i j : ι) :
    Q⁻¹ i j ∈ regularAtInfinitySubring k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ?_ ?_
  · rw [mem_infinity_iff_int_degree_nonpos, RatFunc.intDegree_inv, hIndexWeightEq, neg_zero]
  · let Q' : Matrix ι ι (regularAtInfinitySubring k) := fun a b => ⟨Q a b, hQ a b⟩
    have hQ' : (regularAtInfinitySubring k).subtype.mapMatrix Q' = Q := by
      ext a b
      rfl
    rw [← hQ', ← RingHom.map_adjugate]
    exact (Q'.adjugate i j).2

def ratFuncEval (t : K) (ht : Transcendental k t) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))

theorem eval_rat_func_polynomial {t : K} (ht : Transcendental k t) (p : k[X]) :
    ratFuncEval t ht (algebraMap k[X] (RatFunc k) p) = aeval t p := by
  rw [ratFuncEval, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem eval_rat_func_div_polynomials {t : K} (ht : Transcendental k t) (a b : k[X]) :
    ratFuncEval t ht (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) = aeval t a / aeval t b :=
  RatFunc.liftAlgHom_apply_div _ _ a b

theorem rat_func_eval_eq_aeval_num_div_denom {t : K} (ht : Transcendental k t) (r : RatFunc k) :
    ratFuncEval t ht r = aeval t r.num / aeval t r.denom :=
  RatFunc.liftAlgHom_apply _ _ r

theorem eval_rat_func_X {t : K} (ht : Transcendental k t) : ratFuncEval t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, eval_rat_func_polynomial, aeval_X]

theorem eval_rat_func_mem_adjoin_simple {t : K} (ht : Transcendental k t) (r : RatFunc k) : ratFuncEval t ht r ∈ k⟮t⟯ := by
  have h : ∀ p : k[X], aeval t p ∈ k⟮t⟯ := fun p => by
    rw [← AdjoinSimple.algebraMap_gen k t, aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (AdjoinSimple.gen k t) p).2
  rw [rat_func_eval_eq_aeval_num_div_denom]
  exact div_mem (h _) (h _)

theorem exists_rat_func_preimage {t : K} (ht : Transcendental k t) (c : k⟮t⟯) : ∃ r, ratFuncEval t ht r = c := by
  have h : k⟮t⟯ ≤ (ratFuncEval t ht).fieldRange := adjoin_simple_le_iff.mpr ⟨RatFunc.X, eval_rat_func_X ht⟩
  exact AlgHom.mem_fieldRange.mp (h c.2)

theorem adjoin_simple_smul_eq_mul {t : K} (c : k⟮t⟯) (x : K) : c • x = (c : K) * x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

theorem exists_rat_func_expansion_of_span {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range v) = ⊤) (x : K) : ∃ r : ι → RatFunc k, x = ∑ l, ratFuncEval t ht (r l) * v l := by
  have hx : x ∈ Submodule.span k⟮t⟯ (Set.range v) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mp hx
  choose r hr using fun l => exists_rat_func_preimage ht (c l)
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoin_simple_smul_eq_mul, hr]

theorem rat_func_eq_zero_of_sum_eval_mul_eq_zero {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hi : LinearIndependent k⟮t⟯ v) (r : ι → RatFunc k) (h : ∑ l, ratFuncEval t ht (r l) * v l = 0) : r = 0 := by
  have h0 := Fintype.linearIndependent_iff.mp hi (fun l => ⟨ratFuncEval t ht (r l), eval_rat_func_mem_adjoin_simple ht _⟩) (by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [adjoin_simple_smul_eq_mul])
  funext l
  have h1 := congrArg Subtype.val (h0 l)
  simpa using h1

theorem span_top_of_matrix_expansion {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {u v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range u) = ⊤) (M : Matrix ι ι (RatFunc k))
    (hu : ∀ l, u l = ∑ j, ratFuncEval t ht (M l j) * v j) : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨r, hr⟩ := exists_rat_func_expansion_of_span ht hs x
  obtain ⟨r', -, hr'⟩ := transfer_subring_expansion (ratFuncEval t ht) ⊤ M (fun _ _ => Subring.mem_top _) u v hu x
    ⟨r, fun _ => Subring.mem_top _, hr⟩
  refine (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mpr ⟨fun l => ⟨ratFuncEval t ht (r' l), eval_rat_func_mem_adjoin_simple ht _⟩, ?_⟩
  rw [hr']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoin_simple_smul_eq_mul]

theorem exists_aeval_sum_iff_polynomial_subring {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ polynomialSubring2 k) ∧ x = ∑ l, ratFuncEval t ht (r l) * v l := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => algebraMap _ _ (p l), fun l => mem_polynomial_subring_iff2.mpr ⟨p l, rfl⟩, by simp only [eval_rat_func_polynomial]⟩
  · rintro ⟨r, hr, rfl⟩
    simp only [mem_polynomial_subring_iff2] at hr
    choose p hp using hr
    exact ⟨p, by simp only [← hp, eval_rat_func_polynomial]⟩

theorem mem_infinity_lattice_iff {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ regularAtInfinitySubring k) ∧ x = ∑ l, ratFuncEval t ht (r l) * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    refine ⟨fun l => algebraMap _ _ (a l) / algebraMap _ _ (b l), fun l => ?_, by simp only [eval_rat_func_div_polynomials]⟩
    rw [mem_infinity_iff_int_degree_nonpos]
    by_cases ha : a l = 0
    · simp [ha]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero (hb l)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := hab l
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun l => (r l).num, fun l => (r l).denom, fun l => (r l).denom_ne_zero, fun l => ?_,
      by simp only [rat_func_eval_eq_aeval_num_div_denom]⟩
    have := mem_infinity_iff_int_degree_nonpos.mp (hr l)
    unfold RatFunc.intDegree at this
    show (r l).num.natDegree ≤ (r l).denom.natDegree
    omega

end RationalLatticeBasisTransfer

open RationalLatticeBasisTransfer in
theorem transfer_rational_lattice_bases : RationalLatticeBasisTransfer := by
  intro hB k K _ _ _ _ _ t ht m e f he hLogDeriv heAux14 hf hPairingSub hMapRel
  classical
  choose A hA using fun i => exists_rat_func_expansion_of_span ht hPairingSub (e i)
  have hDetNe : (Matrix.of A).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw0
    apply rat_func_eq_zero_of_sum_eval_mul_eq_zero ht he
    rw [sum_mul_eq_vec_mul_expansion (ratFuncEval t ht) w (Matrix.of A) e f hA, hw]
    simp
  obtain ⟨P, Q, d, hP, hQ, hDiagEq, hDegSpec, hPQ⟩ := hB k m (Matrix.of A) hDetNe
  set φ := ratFuncEval t ht with hφ
  set pRat := P.map (algebraMap k[X] (RatFunc k)) with hPBound
  set pInv := P⁻¹.map (algebraMap k[X] (RatFunc k)) with hPInv
  have hPMulInv : pRat * pInv = 1 := by
    rw [hPBound, hPInv, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hInvMulP : pInv * pRat = 1 := by
    rw [hPBound, hPInv, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ω : Fin m → K := fun i => ∑ j, φ (pInv i j) * e j
  have heExpansion : ∀ i, e i = ∑ j, φ (pRat i j) * ω j := fun i => by
    rw [row_expansion_eq_matrix_mul φ pRat pInv ω e (fun j => rfl) i, hPMulInv, identity_row_expansion]
  have hOmegaExpand : ∀ i, ω i = ∑ j, φ ((Matrix.diagonal (fun l => RatFunc.X ^ d l) * Q : Matrix (Fin m) (Fin m) (RatFunc k)) i j) * f j := by
    intro i
    show ∑ j, φ (pInv i j) * e j = _
    rw [row_expansion_eq_matrix_mul φ pInv (Matrix.of A) e f hA i, hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hInvMulP, Matrix.one_mul]
  have hTNe : t ≠ 0 := by
    rw [← eval_rat_func_X ht]
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  let ω' : Fin m → K := fun i => ω i * t ^ (-d i)
  have hOmegaPrimeEq3 : ∀ i, ω' i = ∑ j, φ (Q i j) * f j := by
    intro i
    simp only [ω', hOmegaExpand i, Matrix.diagonal_mul, map_mul, map_zpow₀, hφ, eval_rat_func_X, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm, mul_assoc, ← zpow_add₀ hTNe, neg_add_cancel, zpow_zero, mul_one]
  have hfExpansion2 : ∀ i, f i = ∑ j, φ (Q⁻¹ i j) * ω' j := fun i => by
    rw [row_expansion_eq_matrix_mul φ Q⁻¹ Q ω' f hOmegaPrimeEq3 i, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hDiagEq), identity_row_expansion]
  have hSpanTop : Submodule.span k⟮t⟯ (Set.range ω) = ⊤ := span_top_of_matrix_expansion ht hLogDeriv pRat heExpansion
  refine ⟨ω, d, ⟨?_, hSpanTop, fun x => ?_, fun x => ?_⟩⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank hSpanTop.ge ?_
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he hLogDeriv.ge)]
  · refine (heAux14 x).trans ((exists_aeval_sum_iff_polynomial_subring ht e x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (exists_aeval_sum_iff_polynomial_subring ht ω x).symm))
    · exact transfer_subring_expansion φ _ pRat (fun i j => mem_polynomial_subring_iff2.mpr ⟨P i j, rfl⟩) e ω heExpansion x h
    · exact transfer_subring_expansion φ _ pInv (fun i j => mem_polynomial_subring_iff2.mpr ⟨P⁻¹ i j, rfl⟩) ω e (fun i => rfl) x h
  · refine (hMapRel x).trans ((mem_infinity_lattice_iff ht f x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (mem_infinity_lattice_iff ht ω' x).symm))
    · exact transfer_subring_expansion φ _ Q⁻¹ (inverse_entry_regular_at_infinity Q hQ hDegSpec) f ω' hfExpansion2 x h
    · exact transfer_subring_expansion φ _ Q hQ ω' f hOmegaPrimeEq3 x h

end ArithmeticCore.HankelDeterminantsAndCurves
