/- Reading edition
Combines height estimates for Lie brackets, eigenvalues and conjugate eigenvectors to
construct root data and bound their associated coordinates and rational subspaces.
-/

import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction
import P.PureShimura.G.GaloisActionOnRationalTori

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.Lie PureShimura2.LT.A PureShimuraBounds2.AlgebraicHeight Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : Top.TriBits} {M : IntSquareMatrix r} {U : RationalSubspace n} {x y : Vec2 n ℂ} {z : ℂ}

theorem b2 (b : ScaleAtLeast65536 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem ack_one_le (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : A 1 R ≤ F R := (monotone_A (by omega) R).trans (g.le R)
theorem self_le (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R ≤ F R := (le_ack_iterate2 1 R).trans (ack_one_le g R)
theorem tensorPow_iterate_le (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (k : ℕ) (h : k ≤ 16384 := by omega) : scale2^[k] R ≤ F R := (iterate_le_A_one_of_large b h).trans (ack_one_le g R)
theorem up (g : MonotoneWithAckermannLowerBound F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (self_le g) h R
theorem vector_bound_mono2 {σ K : Type} [CommRing K] {x : σ → K} (h : IsIrreducibleClosed R x) (l : R ≤ R') : IsIrreducibleClosed R' x := fun i => alg_bound_mono (h i) l
theorem lie_lattice_bound_mono (h : BoxRow R L) (l : R ≤ R') : BoxRow R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem height_bound_map_iff {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : flagWeightsSatisfy R (f x) ↔ flagWeightsSatisfy R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem height_bound_automorphism (σ : IsIntegralAutomorph) (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R (σ z) := (height_bound_map_iff σ.toRingHom σ.injective).2 h
open Polynomial in
theorem weight_I (l : 2 ≤ R) : flagWeightsSatisfy R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem weight_dotProduct {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : IsIrreducibleClosed R u) (h' : IsIrreducibleClosed R v) : flagWeightsSatisfy (scale2^[8] R) (∑ a, u a * v a) :=
  bounded_sum4 (R := scale2^[4] R) (((Finset.card_fin n).trans_le c).trans (ground_le_iterated_scale 4 R)) fun a _ => bounded_mul6 (h a) (h' a) l
theorem bounded_ad (s : BoxRow R L) (h : IsIrreducibleClosed R x) : Condition (scale2^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact weight_dotProduct (b2 s.1) s.2.1 h fun a => of_int_cast_abs_le (s.2.2 a i j) (b2 s.1)
theorem bounded_bracket (s : BoxRow R L) (h : IsIrreducibleClosed R x) (h' : IsIrreducibleClosed R y) : IsIrreducibleClosed (scale2^[16] R) (B L x y) := fun i =>
  weight_dotProduct (R := scale2^[8] R) ((b2 s.1).trans (ground_le_iterated_scale 8 R)) (s.2.1.trans (ground_le_iterated_scale 8 R)) (bounded_ad s h i) (vector_bound_mono2 h' (ground_le_iterated_scale 8 R))
theorem height_bound_of_growth_and_placement (s : BoxRow R L) {W : Submodule ℂ (Vec2 n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | IsIrreducibleClosed (scale2^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | IsIrreducibleClosed (scale2^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, vector_bound_mono2 a.2 (iterated_scale_mono (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | IsIrreducibleClosed (scale2^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | IsIrreducibleClosed (scale2^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact bounded_bracket (lie_lattice_bound_mono s (ground_le_iterated_scale _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem det_ne_zero_of_eligible (c : eligible M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : RationalSlTwoFrame L J E M U)
include P
theorem logHeight_coord_le : r ≤ n := by
  have t := degree_blockSum_ge P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (det_ne_zero_of_eligible P.isActiveSlot.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem eq_zero_of_bracket_conjugates_eq_zero (h : J ∈ periodPoints2 L) (a : x ∈ degreeBlock U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (degreeBlock U) := P.gen.1.1
  have hFamilyProp := fun σ i => galois_mem_rationalSpan σ _ (generated_le_block P (e_mem_generated i))
  refine auxNode h (galois_mem_rationalSpan powAct) (fun w a => (gen P (shiftDerivation s s (permutationTags J)) (fun σ i => ⟨hFamilyProp σ i,
    mem_comap.2 (by rw [third_joint_of_generation_and_bounds]; exact smul_mem _ _ (hFamilyProp σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ degreeBlock U, ∀ y, toBilin' (killingMatrix2 L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', bracket_apply, ← neg_eq_zero, ← killing_ad_mulVec_left, ← bracket_apply, bracket_antisymm,
      show B L x u = 0 from (gen P (shiftDerivation s bracket_mem_bot x) (fun σ i => ⟨hFamilyProp σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := degreeBlock U ⊓ LinearMap.ker (toBilin' (killingMatrix2 L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨hFamilyProp σ i, ?_⟩) c).2
  have := k _ (galois_mem_rationalSpan σ _ (generated_le_block P (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)))) (S σ (P.e i))
  rw [← galoisMap_bracket, (degree_blockSum_ge P).bracket_h_e_self, galoisMap_smul, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem abs_mu_le_one (h : J ∈ periodPoints2 L) (σ : IsIntegralAutomorph) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.norm_charpoly_root_le h (galoisMap_ne_zero ((degree_blockSum_ge P).e0 i)) (third_joint_of_generation_and_bounds P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem bound_f_of_bound_e (s : BoxRow R L) {i : Fin r} (h : IsIrreducibleClosed R (P.e i)) : IsIrreducibleClosed (scale2^[40] R) (P.f i) := fun k => by
  have t := degree_blockSum_ge P
  have l : ∀ j, 2 ≤ scale2^[j] R := fun j => (b2 s.1).trans (ground_le_iterated_scale j R)
  have c : IsIrreducibleClosed R (S powAct (P.e i)) := fun k => height_bound_automorphism powAct (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := bounded_mul6 (bounded_mul6 (alg_bound_mono (bounded_add4 (h j) (h j) (l 0)) (iterated_scale_mono (l := 32) (by omega) R))
    (bounded_inv (bounded_bracket (lie_lattice_bound_mono s (ground_le_iterated_scale 16 R)) (bounded_bracket s h c) (vector_bound_mono2 h (ground_le_iterated_scale 16 R)) j)) (l 32)) (alg_bound_mono (c k) (ground_le_iterated_scale 36 R)) (l 36)
  rw [t.isFormula_set_eq, map_smul, map_smul, LinearMap.smul_apply, t.bracket_h_e_self] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.coe_coeff_ne_zero i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (flagWeightsSatisfy _) e).mpr this
omit P

theorem root_data_bounds_of_linear_estimates (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, hxPolar F R ≤ G R) (lin : BoundedLinearSystemSolutions F) (hSignSq : tripleNormLimit F) : frameCoordinateAndSubspaceBounds G := fun D R J E r M U P s hs2 _ p => by
  have t := degree_blockSum_ge P
  have hp : J ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hs2
  have hIterLe15 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => lie_lattice_bound_mono s (up g R 0 k)
  have isFormula_set_eq : ∀ σ i, IsIrreducibleClosed R (S σ (P.e i)) := fun σ i k => height_bound_automorphism σ ((p.2 i).1 k)
  obtain ⟨k, hkProp, hkSpec⟩ := height_bound_of_growth_and_placement s (W := degreeBlock U) P.gen.1.1
  have hIterateLe : scale2^[16 * k] R ≤ F^[2] R := ((tensor_pow_monotone.iterate _ (self_le g R)).trans (iterate_le_A_one_of_four_mul_le (((mul_assoc 4 16 k).ge.trans
    (val_prod_le_add (b2 s.1) (hkProp.trans s.2.1))).trans (tensorPow_iterate_le g s.1 1)))).trans (ack_one_le g _)
  have sp : degreeBlock U ≤ span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed (F^[2] R) x} := (gen P hkSpec fun σ i => subset_span
    ⟨galois_mem_rationalSpan σ _ (generated_le_block P (e_mem_generated i)), vector_bound_mono2 (isFormula_set_eq σ i) (ground_le_iterated_scale _ R)⟩).trans (span_mono fun _ a => ⟨a.1, vector_bound_mono2 a.2 hIterateLe⟩)
  refine ⟨logHeight_coord_le P, fun i => ?_, le_trans ((hSignSq D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, vector_bound_mono2 a.2 (hIterLe15 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.hAtZero3 i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.isFormula_set_eq i) k).symm]
    exact alg_bound_mono (bounded_mul6 (isFormula_set_eq powAct i k) (bounded_inv ((p.2 i).2 k)) (b2 s.1)) ((tensorPow_iterate_le g s.1 4).trans (hIterLe15 1 (by omega)))
  obtain ⟨u, u1, huSpanEq, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ degreeBlock U | IsIrreducibleClosed (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (huSpanEq.ge (sp (ofReal_mem_rationalSpan_iff.2 hj)))
  have mv : ∀ w (q : IsIntegralAutomorph × Fin r × Fin D.n), (of (fun (q : IsIntegralAutomorph × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : IsIntegralAutomorph × Fin r × Fin D.n => B D.L (permutationTags J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => alg_bound_mono (bounded_bracket (sl 2) (u1 a).2 (vector_bound_mono2 (isFormula_set_eq _ _) (up g R 0 2)) q.2.2) (tensorPow_iterate_le g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [third_joint_of_generation_and_bounds P]
      exact alg_bound_mono (bounded_mul6 (bounded_mul6 (weight_I (b2 s.1)) (of_int_cast_abs_le ((abs_mu_le_one P hp _ _).trans (Int.ofNat_le.2 (b2 s.1 (k := 1)))) (b2 s.1)) (b2 s.1))
        (alg_bound_mono (isFormula_set_eq _ _ _) (ground_le_iterated_scale 4 R)) ((b2 s.1).trans (ground_le_iterated_scale 4 R))) ((tensorPow_iterate_le g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (eq_zero_of_bracket_conjugates_eq_zero P hp (sub_mem (ofReal_mem_rationalSpan_iff.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (height_bound_map_iff ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact alg_bound_mono (weight_dotProduct (b2 (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => alg_bound_mono ((u1 a).2 l) (up g R 2 4))
    ((tensorPow_iterate_le g (sl 4).1 8).trans (hIterLe15 5 (by omega)))

theorem exists_field_for_imaginary_conjugates (b : ScaleAtLeast65536 R) : ∃ E, IsSpecialPoint E ∧ IsBoundedIntegral R E ∧ ∀ l, flagWeightsSatisfy R l → (∀ σ : IsIntegralAutomorph, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, flagWeightsSatisfy R l → (∀ σ : IsIntegralAutomorph, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | flagWeightsSatisfy R l ∧ ∀ σ : IsIntegralAutomorph, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | flagWeightsSatisfy R l ∧ ∀ σ : IsIntegralAutomorph, star (σ l) = -σ l} := (K.everyAtom.kerFixedField R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | flagWeightsSatisfy R l ∧ ∀ σ : IsIntegralAutomorph, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (weight_I (b2 b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (height_bound_automorphism σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData

namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.Lie PureShimura2.LT PureShimuraBounds2.AlgebraicHeight Module
variable {F G : Sc} {R n : ℕ} {L : LieLattice2 n} {y : Vec2 n ℝ} {E : Top.TriBits}
def EigenvalueWeightBound (F : Sc) : Prop := ∀ R n (M : SquareMatrix n ℂ) (l : ℂ) x, ScaleAtLeast65536 R → n ≤ R → Condition R M → x ≠ 0 → M *ᵥ x = l • x → flagWeightsSatisfy (F R) l
variable (L y E) in
def InputCodeIndex (H : Submodule ℂ (Vec2 n ℂ)) (Q : Vec2 n ℂ → Prop) : Prop := permutationTags y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : Vec2 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : Vec2 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem exists_bounded_conjugate_root_vectors (g : MonotoneWithAckermannLowerBound F) (ln : BoundedLinearSystemSolutions F) (ev : EigenvalueWeightBound F) (s : BoxRow R L) (h : y ∈ periodPoints2 L) {a : RationalSubspace n} (a0 : hasBoundedSpanningSet R a) (a1 : y ∈ project2 a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, IsSpecialPoint E ∧ IsBoundedIntegral (F^[2] R) E ∧ InputCodeIndex L y E H (IsIrreducibleClosed (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (hLowBound3 n '' a) ↔ ∀ t ∈ a, ad L ℂ (hLowBound3 n t) *ᵥ x = 0 := fun x =>
    (mem_span_iff_functionals (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((ad_ratToComplex t ▸ linearMap_comp_mulVec_map φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← linearMap_comp_mulVec_map, ← ad_ratToComplex, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (Vec2 n ℚ)) (β : Vec2 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (hLowBound3 n t) *ᵥ z = β (hLowBound3 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (hLowBound3 n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (ad_mul_vec_antisymm x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (ad_mul_vec_antisymm _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (countable_algebraicClosure_rat t) *ᵥ y = 0 := fun t u => ad_mulVec_mem_of_generators (W := ⊥) (fun x v => by
    rw [ad_cast_mulVec_cast, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => fiberPerm (x := x) (l := l) h ((ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← ratToComplex_eq_ofReal] at sk
  have sl := fun k => lie_lattice_bound_mono s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := exists_field_for_imaginary_conjugates (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [ratToComplex_eq_ofReal, ad_complexify, ← complexify_mulVec2, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← galois_ratToComplex σ, ← galois_ad_mulVec, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have hAdMapProp : ∀ t, IsIrreducibleClosed R t → Condition (F R) (ad L ℂ (hLowBound3 n t)) := fun t u i =>
    vector_bound_mono2 (bounded_ad s (fun j => (height_bound_map_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (tensorPow_iterate_le g s.1 8)
  have hbStep : ∀ t ∈ a, IsIrreducibleClosed R t → flagWeightsSatisfy (F^[2] R) (β (hLowBound3 n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (hAdMapProp t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (hLowBound3 n t) + diagonal fun _ => -β (hLowBound3 n t)) *ᵥ w = 0 ↔ ad L ℂ (hLowBound3 n t) *ᵥ w = β (hLowBound3 n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ IsIrreducibleClosed R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (hLowBound3 n q.1) q.2 j + diagonal (fun _ => -β (hLowBound3 n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ IsIrreducibleClosed R t}, ad L ℂ (hLowBound3 n t) *ᵥ w = β (hLowBound3 n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : Condition (F^[3] R) N := fun q j => by
    refine alg_bound_mono (bounded_add4 (R := F^[2] R) (alg_bound_mono (hAdMapProp _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (b2 (sl 2).1)) (tensorPow_iterate_le g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact height_bound_automorphism starRingAut (hbStep _ q.1.2.1 q.1.2.2)
    · exact bounded_zero3 (b2 (sl 2).1)
  have hNMemE : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (ad_entry_mem_field (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (hbStep _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (map_ne_zero3 σ d) (galois_eigenvector σ ?_))
      rw [galois_ratToComplex]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => bounded_zero3 (b2 (sl 3).1)).1
    fun q => ⟨zero_mem E, hNMemE q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, w0⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨w0, hScaleLe4, periodVector3⟩, hWidthBound⟩ := Classical.not_imp.1 w0
  have cube_apply_eq_zero : ∀ t ∈ a, ad L ℂ (hLowBound3 n t) *ᵥ w = β (hLowBound3 n t) • w := fun t u => lin _ β w ((mv w).1 w0) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (hLowBound3 n '' {t | t ∈ a ∧ IsIrreducibleClosed R t})).restrictScalars ℚ).comap (hLowBound3 n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, hWidthBound, periodVector3, hScaleLe4, fun x u => ⟨lin _ β w cube_apply_eq_zero x u, lin _ (-β) _ (fun t v => (galois_eigenvector starRingAut ((galois_ratToComplex _ t).symm ▸ cube_apply_eq_zero t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 hWidthBound (cube_apply_eq_zero t v)))) x u⟩⟩

theorem root_data_of_conjugate_root_vectors (aut : Siegel2.F.domainAutomorphismProperties) (p : y ∈ periodPoints2 L) (hCommutant2 : IsIrreducibleRational L) (cm : IsSpecialPoint E) {H Q} (t : InputCodeIndex L y E H Q) :
    ∃ r A, ∃ P : RationalSlTwoFrame L y E (r := r) A ⊤, (∀ σ, isMinuscule A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, isActiveSlot, g1, g2, hRelProp, hRelSpec, hRelCond⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → Vec2 n ℂ)
      (α : Fin r → Vec2 n ℂ →ₗ[ℂ] ℂ) (s : Set (Vec2 n ℂ)), (eligible A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, LocalChartData3 A v → ∃ y : Vec2 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := hModLoc L ℂ; letI := la L ℂ
    have := isKilling_of_period L ℂ p
    have := Fin.pos_iff_nonempty.1 hCommutant2.1
    exact exists_chevalley_generators (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w hWidthBound periodVector3 hScaleLe4 cube_apply_eq_zero using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (cube_apply_eq_zero i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (cube_apply_eq_zero i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ hWidthBound i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (hWidthBound i))
  have hAdScaledMulVec : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, ad_smul, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have b2 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [hAdScaledMulVec, div_self (s0 i), one_smul]
  have hAdBracketEigen : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have hStarW : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have hConjFamily := fun (σ : ℂ ≃+* ℂ) i => galois_eigenvector σ (cube_apply_eq_zero i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => norm_charpoly_root_le p (map_ne_zero3 σ (hWidthBound i)) (hConjFamily σ i)
  have hbStep : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => hRelSpec W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, isActiveSlot, fun i => ⟨hWidthBound i, fun k => ⟨periodVector3 i k, ?_⟩, hStarW i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (b2 j)).trans (hAdBracketEigen i j), fun d => (hAdScaledMulVec i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ hConjFamily σ i, fun σ i j => h3 _ (h2 σ _ ((b2 i).symm ▸ (g1 i).2.2.1 :)) _ ((b2 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => mem_span_iff_functionals.2 fun _ => trivial, fun _ _ => mem_span_iff_functionals.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, hScaleLe4⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (periodVector3 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hWidthBound i)
    have := div_mem (ad_mulVec_entry_mem_field (L := L) (ad_mulVec_entry_mem_field (L := L) (periodVector3 i) st) (periodVector3 i) j) (add_mem (periodVector3 i j) (periodVector3 i j))
    rw [hStarW, mulVec_smul, b2, ad_smul, smul_mulVec, hAdBracketEigen, isActiveSlot.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [hStarW, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ hbStep ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => galois_smul σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (galois_ad_mulVec σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (hStarW i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := exists_rational_vector_in_galois_stable aut (hWidthBound ⟨0, isActiveSlot.2⟩) (periodVector3 _) (W := V) fun σ => by
      rw [← hs, galois_smul]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((hCommutant2.2 ((V.restrictScalars ℚ).comap (hLowBound3 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change hLowBound3 n (ad L ℚ x *ᵥ z) ∈ V
    rw [ratToComplex_ad_mulVec]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (hLowBound3 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, hRelProp (hLowBound3 n x) v k, by rw [galois_ad_mulVec, galois_ratToComplex]; rfl⟩
  · rw [monoElt, ← hs j, mulVec_smul]
    exact W.smul_mem _ (hbStep W u v (hRelProp _ _ (g1 j).2.1))
  · obtain ⟨z, z0, hZProperty⟩ := hRelCond v k
    obtain ⟨m, m1, hMRelation⟩ := norm_charpoly_root_le p (map_ne_zero3 σ z0) (galois_eigenvector σ (hZProperty _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at hMRelation
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast hMRelation) ▸ m1

theorem root_data_of_eigenvalue_and_torsion (aut : Siegel2.F.domainAutomorphismProperties) (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, hxPolar F R ≤ G R) (ln : BoundedLinearSystemSolutions F) (ev : EigenvalueWeightBound F) (tor : BoundedAbelianLieExtension F) : boundedFullFrameExists G := fun D R s hCommutant2 => by
  have hIterLe15 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => lie_lattice_bound_mono (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, hAProperty, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hAProperty.1
  obtain ⟨H, E, cm, sf, t⟩ := exists_bounded_conjugate_root_vectors g ln ev (sl 1) p a0 hAProperty.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans mem_centralizer_iff2
  obtain ⟨r, M, P, m, q⟩ := root_data_of_conjugate_root_vectors aut p hCommutant2 cm t
  exact ⟨y, hAProperty.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, alg_bound_mono a.2 (hIterLe15 3 (by omega))⟩),
    fun i => ⟨vector_bound_mono2 (q i) (hIterLe15 5 (by omega)), vector_bound_mono2 (bound_f_of_bound_e P (sl 5) (q i)) ((tensorPow_iterate_le g (sl 5).1 40).trans (hIterLe15 6 (by omega)))⟩⟩, vector_bound_mono2 y2 (hIterLe15 1 (by omega))⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData
