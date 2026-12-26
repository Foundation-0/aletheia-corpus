/- Reading edition
Develops idempotent projection pairs compatible with the Killing form and Lie bracket,
their stabilizing automorphisms, rational-to-field transfer, and generalized eigenspace
decompositions from sl2-type triples, assembling an adjoint congruence-span statement.
-/

import P.PureShimura.P.PadicExponentialAndSmallAutomorphisms
import P.PureShimura.R.RegularElementsAndCongruenceSpans
import P.PureShimura.C.ClosedSetsAndOrbitTransport
import P.PureShimura.K.KillingFormJacobsonMorozovTriples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.A
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module
open GeometricPointStabilizers (centralizerSet)
open Transfer4 (queryKey)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {π π' g g' : SquareMatrix n K}

variable (L π π') in
structure IsTranslationBound : Prop where
  id : π * π = π
  haStep : πᵀ * killingMatrix2 L K = killingMatrix2 L K * π
  sub : ∀ x, ad L K (π *ᵥ x) * π = π * ad L K (π *ᵥ x)
  lieCenter : ∀ x, ad L K (π *ᵥ x) * π' = 0
  hCenter : ∀ c, ad L K c * π = 0 → π' *ᵥ c = c
  o : π * π' = 0
variable (π π') in
def hNLeMul3 : NonUnitalSubalgebra K (SquareMatrix n K) where
  carrier := {X | X * π = π * X ∧ X * π' = 0}
  add_mem' a b := ⟨by rw [add_mul, mul_add, a.1, b.1], by rw [add_mul, a.2, b.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' a b := ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], by rw [mul_assoc, b.2, mul_zero]⟩
  smul_mem' c _ a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], by rw [smul_mul_assoc, a.2, smul_zero]⟩
variable (L π π') in
def MixedShimura2 (g : SquareMatrix n K) : Prop := harm L g ∧ g * π = π * g ∧ g * π' = π'
section
omit [CharZero K]
theorem eq_zero_of_killing_nondegenerate (u : (killingMatrix2 L K).det ≠ 0) {y : Vec2 n K} (h : ∀ x, x ⬝ᵥ killingMatrix2 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem compatible_iff_sub_one_mem : MixedShimura2 L π π' g ↔ harm L g ∧ g - 1 ∈ hNLeMul3 π π' := and_congr_right fun _ => by
  show _ ↔ _ ∧ _
  rw [sub_mul, mul_sub, sub_mul, one_mul, mul_one, one_mul, sub_left_inj, sub_eq_zero]
theorem MixedShimura2.mul (a : MixedShimura2 L π π' g) (b : MixedShimura2 L π π' g') : MixedShimura2 L π π' (g * g') :=
  ⟨a.1.mul b.1, by rw [mul_assoc, b.2.1, ← mul_assoc, a.2.1, mul_assoc], by rw [mul_assoc, b.2.2, a.2.2]⟩
theorem MixedShimura2.one2 : MixedShimura2 L π π' 1 := ⟨fun x => by simp, by simp, one_mul _⟩
theorem MixedShimura2.pow (a : MixedShimura2 L π π' g) (k : ℕ) : MixedShimura2 L π π' (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact MixedShimura2.one2
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem MixedShimura2.inv2 (a : MixedShimura2 L π π' g) (i : g * g' = 1) : MixedShimura2 L π π' g' := by
  have i' := mul_eq_one_comm.1 i
  refine ⟨a.1.inv2 i, ?_, ?_⟩
  · rw [← mul_one (g' * π), ← i, ← mul_assoc, mul_assoc g', ← a.2.1, ← mul_assoc, i', one_mul]
  · conv_lhs => rw [← a.2.2, ← mul_assoc, i', one_mul]
theorem MixedShimura2.perm_apply_eq_of_fixes_torsion (a : MixedShimura2 L π π' g) {c : Vec2 n K} (h : π' *ᵥ c = c) : g *ᵥ c = c := by rw [← h, mulVec_mulVec, a.2.2]
variable (r : IsTranslationBound L π π')
include r
theorem IsTranslationBound.pp (x : Vec2 n K) : π *ᵥ π *ᵥ x = π *ᵥ x := by rw [mulVec_mulVec, r.id]
theorem IsTranslationBound.ad_mem_of_fixed {x : Vec2 n K} (h : π *ᵥ x = x) : ad L K x ∈ hNLeMul3 π π' := h ▸ ⟨r.sub x, r.lieCenter x⟩
theorem IsTranslationBound.monoElt {x y : Vec2 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : π *ᵥ ad L K y *ᵥ x = ad L K y *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, m]
theorem IsTranslationBound.act2 {y : Vec2 n K} (h : ad L K y * π = π * ad L K y) : ad L K (y - π *ᵥ y) * π = 0 := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ad_sub, sub_mulVec, ad_mul_vec_antisymm (π *ᵥ y), mulVec_mulVec y, r.sub, ← mulVec_mulVec, ad_mul_vec_antisymm (π *ᵥ x), mulVec_neg,
    neg_neg, r.monoElt h (r.pp x), sub_self, zero_mulVec]
theorem IsTranslationBound.act' {x y : Vec2 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : ad L K (π *ᵥ y) *ᵥ x = ad L K y *ᵥ x := by
  have := congrArg (· *ᵥ x) (r.act2 h)
  simp only [← mulVec_mulVec, m, ad_sub, sub_mulVec, zero_mulVec] at this
  exact (sub_eq_zero.1 this).symm
theorem IsTranslationBound.bounded_generated_field_properties (x y : Vec2 n K) : (π *ᵥ x) ⬝ᵥ killingMatrix2 L K *ᵥ y = x ⬝ᵥ killingMatrix2 L K *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, r.haStep]
theorem IsTranslationBound.mem_hom_iff_intertwines {x : Vec2 n K} : x ∈ LinearMap.range π.mulVecLin ↔ π *ᵥ x = x := ⟨fun ⟨y, e⟩ => e ▸ r.pp y, fun h => ⟨x, h⟩⟩
theorem IsTranslationBound.uniform_points_of_bounds : Lie.Sub L (LinearMap.range π.mulVecLin) := fun _ a _ b => r.mem_hom_iff_intertwines.2 (r.monoElt (r.ad_mem_of_fixed (r.mem_hom_iff_intertwines.1 a)).1 (r.mem_hom_iff_intertwines.1 b))
theorem IsTranslationBound.left_combined_of_linear_input (u : (killingMatrix2 L K).det ≠ 0) {y : Vec2 n K} (h : ∀ x, π *ᵥ ad L K y *ᵥ π *ᵥ x = ad L K y *ᵥ π *ᵥ x) :
    ad L K y * π = π * ad L K y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact eq_zero_of_killing_nondegenerate u fun w => by
    rw [← r.bounded_generated_field_properties, ← neg_eq_zero, ← killing_ad_mulVec_left, ← h, r.bounded_generated_field_properties, mulVec_sub π, r.pp, sub_self, mulVec_zero, dotProduct_zero]
theorem IsTranslationBound.ad_proj_mul_proj_eq_zero (u : (killingMatrix2 L K).det ≠ 0) (x : Vec2 n K) : ad L K (π' *ᵥ x) * π = 0 ∧ π * ad L K (π' *ᵥ x) = 0 := by
  have k : ∀ y, ad L K (π' *ᵥ x) *ᵥ π *ᵥ y = 0 := fun y => by rw [ad_mul_vec_antisymm, mulVec_mulVec, r.lieCenter, zero_mulVec, neg_zero]
  exact ⟨ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, k, zero_mulVec], ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact eq_zero_of_killing_nondegenerate u fun z => by rw [← r.bounded_generated_field_properties, ← neg_eq_zero, ← killing_ad_mulVec_left, k, zero_dotProduct]⟩
end

theorem dual_comp_cast_mulVec (φ : K →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (y : Vec2 n K) : φ ∘ (ratMatrixCastHom K A *ᵥ y) = A *ᵥ (φ ∘ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem cast_ad_eq (x : Vec2 n ℚ) : ratMatrixCastHom K (ad L ℚ x) = ad L K fun i => (x i : K) := ad_map_ringHom _ x
theorem cast_mulVec_cast (A : SquareMatrix n ℚ) (x : Vec2 n ℚ) : (ratMatrixCastHom K A *ᵥ fun i => (x i : K)) = fun i => ((A *ᵥ x) i : K) := mapMatrix_mulVec _ A x
theorem IsTranslationBound.map {π π' : SquareMatrix n ℚ} (r : IsTranslationBound L π π') (K : Type) [Field K] [CharZero K] : IsTranslationBound L (ratMatrixCastHom K π) (ratMatrixCastHom K π') := by
  have k : ∀ x, ad L K (ratMatrixCastHom K π *ᵥ x) ∈ hNLeMul3 (ratMatrixCastHom K π) (ratMatrixCastHom K π') := fun x =>
    (Submodule.span_le (p := (hNLeMul3 (ratMatrixCastHom K π) (ratMatrixCastHom K π')).toSubmodule.comap (adLinear L K ∘ₗ (ratMatrixCastHom K π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad L K (ratMatrixCastHom K π *ᵥ _) ∈ hNLeMul3 _ _
      rw [cast_mulVec_cast, ← cast_ad_eq]
      exact ⟨by rw [← map_mul, r.sub, map_mul], by rw [← map_mul, r.lieCenter, map_zero]⟩) ((mem_span_iff_functionals (U := ⊤)).2 fun _ => trivial)
  refine ⟨by rw [← map_mul, r.id], by rw [← killingMatrix_mapMatrix (Rat.castHom K), ← ratCast_transpose2, ← map_mul, r.haStep, map_mul], fun x => (k x).1,
    fun x => (k x).2, fun c h => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_),
    by rw [← map_mul, r.o, map_zero]⟩
  rw [map_sub, sub_eq_zero]
  refine congrFun ((dual_comp_cast_mulVec φ π' c).trans (r.hCenter _ (ext_iff_mulVec.2 fun x => ?_))) i
  rw [← mulVec_mulVec, ad_mul_vec_antisymm, ← dual_comp_cast_mulVec, cast_ad_eq, ← cast_mulVec_cast, ad_mul_vec_antisymm, mulVec_mulVec, h, zero_mulVec, zero_mulVec, neg_zero, neg_eq_zero]
  exact funext fun _ => φ.map_zero
theorem MixedShimura2.map {π π' g : SquareMatrix n ℚ} (a : MixedShimura2 L π π' g) (K : Type) [Field K] [CharZero K] : MixedShimura2 L (ratMatrixCastHom K π) (ratMatrixCastHom K π') (ratMatrixCastHom K g) :=
  ⟨isAut_map_ringHom _ a.1, by rw [← map_mul, a.2.1, map_mul], by rw [← map_mul, a.2.2]⟩

theorem exists_projection_pair (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) {D : Datum2} {U y} (t : D.IsMinimalLie U y) : ∃ π π', IsTranslationBound D.L π π' ∧ (∀ x, x ∈ U ↔ π *ᵥ x = x) ∧
    ∀ x, x ∈ D.lieCenter U ↔ π' *ᵥ x = x := by
  have u := killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨N, hNSpec, hN⟩ := (overflow_le_bucket_capacity D U _ t.1).1
  choose b b1 b2 using fun j => hN (Pi.single j 1)
  have N' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hNSpec.ne'
  obtain ⟨π, m, k⟩ : ∃ π : SquareMatrix D.n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ x ∈ U, killingMatrix2 D.L ℚ *ᵥ x = πᵀ *ᵥ killingMatrix2 D.L ℚ *ᵥ x :=
    ⟨of fun i j => (N : ℚ)⁻¹ * matrixCentralizer (b j) i, fun x => by
      rw [mulVec_eq_sum]; exact sum_mem fun j _ => U.smul_of_tower_mem _ (U.smul_mem (N : ℚ)⁻¹ (b1 j)), fun x a => funext fun j => by
      have := b2 j x a
      rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show matrixCentralizer (Pi.single j 1) = Pi.single j 1 from funext fun i => by
        simp [matrixCentralizer, Pi.single_apply], single_one_dotProduct] at this
      show _ = ((N : ℚ)⁻¹ • matrixCentralizer (b j)) ⬝ᵥ _
      rw [smul_dotProduct, ← this, inv_smul_smul₀ N']⟩
  have e : killingMatrix2 D.L ℚ * π = πᵀ * killingMatrix2 D.L ℚ * π := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using k _ (m x)
  have haStep : πᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * π := by
    have := congrArg transpose e
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, killing_matrix_transpose, ← mul_assoc, ← e] at this
  have kf : ∀ x y, (π *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ y = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, haStep]
  have f : ∀ x ∈ U, π *ᵥ x = x := fun x a => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero u (by
    rw [mulVec_sub, k x a, mulVec_mulVec, mulVec_mulVec, haStep, sub_self]))
  obtain ⟨p, hp⟩ := (D.lieCenter U).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π', m', f'⟩ : ∃ π' : SquareMatrix D.n ℚ, (∀ x, π' *ᵥ x ∈ D.lieCenter U) ∧ ∀ x ∈ D.lieCenter U, π' *ᵥ x = x :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ p), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (p z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨z, hz⟩)⟩
  refine ⟨π, π', ⟨ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, f _ (m x)], haStep, fun x => ext_iff_mulVec.2 fun z => ?_,
    fun x => ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, mem_centralizer_iff2.1 (m' z) _ (m x), zero_mulVec], fun c h => f' c (mem_centralizer_iff2.2
      fun x a => by rw [ad_mul_vec_antisymm, ← f x a, mulVec_mulVec, h, zero_mulVec, neg_zero]), ext_iff_mulVec.2 fun z => ?_⟩,
    fun x => ⟨f x, fun h => h ▸ m x⟩, fun x => ⟨f' x, fun h => h ▸ m' x⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← f _ (t.1.2.1 _ (m x) _ (m z)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact eq_zero_of_killing_nondegenerate u fun w => by
      rw [← kf, ← neg_eq_zero, ← killing_ad_mulVec_left, ← f _ (t.1.2.1 _ (m x) _ (m w)), kf, mulVec_sub π, f _ (m z), sub_self, mulVec_zero,
        dotProduct_zero]
  · rw [← mulVec_mulVec, zero_mulVec]
    refine eq_zero_of_killing_nondegenerate u fun w => ?_
    rw [← kf]
    have a := ((minLie D U y).2 t).2.1.ge (m w)
    generalize π *ᵥ w = v at a
    induction a using Submodule.span_induction with
    | mem v a => obtain ⟨x, a, x', -, rfl⟩ := a; rw [killing_ad_mulVec_left, mem_centralizer_iff2.1 (m' z) x a, mulVec_zero, dotProduct_zero, neg_zero]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

omit [CharZero K] in
theorem compatible_of_preserves_range (r : IsTranslationBound L π π') (u : (killingMatrix2 L K).det ≠ 0) (a : harm L g) (i : g * g' = 1) (h : ∀ x, π *ᵥ x = x → π *ᵥ g *ᵥ x = g *ᵥ x)
    (h' : ∀ x, π *ᵥ x = x → ∃ y, π *ᵥ y = y ∧ g *ᵥ y = x) (c : g * π' = π') : MixedShimura2 L π π' g :=
  ⟨a, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h _ (r.pp x), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine eq_zero_of_killing_nondegenerate u fun w => ?_
    obtain ⟨y, e, e'⟩ := h' _ (r.pp w)
    rw [← r.bounded_generated_field_properties, ← e', ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a.killingMatrix2 i, ← e, r.bounded_generated_field_properties, mulVec_sub π, r.pp,
      sub_self, mulVec_zero, dotProduct_zero], c⟩

theorem exists_int_multiple_integral2 (A : SquareMatrix n ℚ) : ∃ (d : ℤ) (P : SquareMatrix n ℤ), d ≠ 0 ∧ domainActionMatrix ℚ P = (d : ℚ) • A := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => A p.1 p.2
  choose T hT using hd
  exact ⟨d, of fun i j => T (i, j), nonZeroDivisors.ne_zero d0, Matrix.ext fun i j => by simpa using hT (i, j)⟩
theorem eq_of_forall_congruent (f : SquareMatrix n ℚ →ₗ[ℚ] ℚ) {A : SquareMatrix n ℤ} (h : ∀ N : ℕ, 0 < N → ∃ B, sameValueAt N A B ∧ f (domainActionMatrix ℚ B) = 0) : f (domainActionMatrix ℚ A) = 0 := by
  obtain ⟨d, P, d0, e⟩ := exists_int_multiple_integral2 (of fun i j => f (single i j 1))
  have k : ∀ B : SquareMatrix n ℤ, d * f (domainActionMatrix ℚ B) = (∑ i, ∑ j, B i j * P i j : ℤ) := fun B => by
    rw [matrix_eq_sum_single (domainActionMatrix ℚ B)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (P i j : ℚ) = d * f (single i j 1) from congrFun (congrFun e i) j, mul_left_comm, ← smul_eq_mul (B i j : ℚ), ← map_smul,
      smul_single, smul_eq_mul, mul_one]
    rfl
  refine (mul_eq_zero.1 ((k A).trans (Int.cast_eq_zero.2 ?_))).resolve_left (Int.cast_ne_zero.2 d0)
  obtain ⟨B, c, z⟩ := h _ (Nat.succ_pos (∑ i, ∑ j, A i j * P i j).natAbs)
  have e1 := k (A - B)
  rw [map_sub, map_sub, z, sub_zero, k, Int.cast_inj] at e1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.dvd.trans (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    (c i j).mul_right (P i j)) e1.symm.dvd) (Nat.lt_succ_self _)

def adInCongruenceSpan : Prop := ∀ (D : Datum2) U y π π', D.IsMinimalLie U y → IsTranslationBound D.L π π' → (∀ x, x ∈ U ↔ π *ᵥ x = x) → (∀ x, x ∈ D.lieCenter U ↔ π' *ᵥ x = x) →
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.level2 3, MixedShimura2 D.L π π' (hgZero2 ℚ γ) ∧ A = hgZero2 ℚ γ - 1}
open LinearGroup LinearGroup.UniformStatement PureShimura2.PrimeFiltrationFamily in
theorem ad_in_congruence_span_holds (S : Scheme2) (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (hInput30 : PrimeFiltrationFamily) (alg : ThetaAlgebraicityFromTorsion) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hFieldInput7 : F.GeneralPositionDensity) (fieldInput2 : F.LocalFinitenessAndTranslateLifting)
    (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (c1 : PointMorphisms) (c2 : F.hTwoLeC) (slotLabels : DiagonalAbsoluteValueEstimates) : adInCongruenceSpan := by
  intro D U y π π' ht r mU hYMem
  have u := killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  have hAlg := (alg U y ht.1).1
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, baseIndicator⟩, hCastVal, hTorsionEval, invLambdaPow, mono⟩ := hInput30 D 3 _ θ 𝒯 three_pos dvd_rfl b _ hAlg
  obtain ⟨⟨T, s1, s2⟩, hTSpec⟩ := (hPrimeCase D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 (zero_set_closed hh)
  obtain ⟨f, f1, z, hzMem2, hfzNe⟩ : ∃ f ∈ T, ∃ z ∈ D.subspaceSlice U y, f z ≠ 0 := by
    by_contra! k
    exact baseIndicator (hTSpec.subset (orbit_hull_mono (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) hw)).2
  obtain ⟨O, hOOpen, hPreimage⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := hFieldInput7 D U y O ht.1 hOOpen ⟨z, (hPreimage.subset ⟨hfzNe, hzMem2.1⟩).1, hzMem2⟩
  obtain ⟨ε, a, x', hx', ex⟩ := hCastVal x (subset_arithmetic_saturation _ _ hg.1) fun h0 => (hPreimage.symm.subset ⟨x1, hg.1.1⟩).1 ((s2.subset ⟨hg.1.1, h0⟩).2 f f1)
  have hBLe := hB.trans (closed_subset hAlg.1)
  have m₂ := ((S.C D).one x' (hBLe hx') x fun _ => ε.1).2 ⟨ε, a, ex, fun _ _ => congr_refl2⟩
  obtain ⟨δ, a', ⟨t, t1, t2⟩, hDeltaSpec⟩ := slotLabels D (correspondenceOfDatum (S.C D)) _ x' x _ U y B (c1 D _) m₂ ht.1 hx' hBLe hTorsionEval fun b k =>
    ⟨b, hB k, conj_level_three_of_matching (T := correspondenceOfDatum (S.C D)) (N := 3) (v := fun _ => 1) m₂ ⟨fun _ => 1, ((S.C D).one b (hBLe k) b _).2
      ⟨1, one_mem _, (PrimeFiltrationFamily.arithmeticAction_one_apply b).symm, fun _ _ => congr_refl2⟩, congr_refl2⟩⟩
  rw [image_eq_of_inv_image (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, action_inv_action3]))] at hDeltaSpec
  have key : ∀ v ∈ U'.map (castMap2 ε).mulVecLin, ad D.L ℚ v ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.level2 3, MixedShimura2 D.L π π' (hgZero2 ℚ γ) ∧ A = hgZero2 ℚ γ - 1} := by
    rintro _ ⟨v, mv, rfl⟩
    obtain ⟨_, c, γ, hγ, e⟩ := mono v mv
    refine (ad_mul_vec_eq_conjugate (isAut_unipotent_real a) v).symm ▸ ?_
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun i _ => ?_
    have m := mul_mem (mul_mem a (hγ i).1) (inv_mem a)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, (cast_integral_matrix_inv_products ε).1, ← cast_integral_matrix_mul, ← cast_integral_matrix_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m, compatible_iff_sub_one_mem.2 ⟨cast_matrix_intertwines_ad (isAut_unipotent_real m), ?_⟩, rfl⟩)
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (hNLeMul3 π π').toSubmodule _).1 fun φ hφ => ?_
    have := eq_of_forall_congruent φ (A := (ε * γ i * ε⁻¹).1 - 1) fun N p => by
      obtain ⟨_, hMemSpec, v, m₁, c⟩ := hDeltaSpec N p _ ((hγ i).2 x' hx')
      obtain ⟨β, hBetaMem12, rfl, c'⟩ := ((S.C D).one _ (hBLe ((hγ i).2 x' hx')) _ v).1 m₁
      have m' := mul_mem (mul_mem hBetaMem12 (hγ i).1) (inv_mem a)
      obtain ⟨g1, g2⟩ := c2 D U y _ m' ht (hg.2 _ m' (by rwa [ex, PrimeFiltrationFamily.arithmeticAction_mul_apply, action_inv_action3, PrimeFiltrationFamily.arithmeticAction_mul_apply]))
      refine ⟨(β * γ i * ε⁻¹).1 - 1, fun p' q => ?_, (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_⟩
      · rw [sub_sub_sub_cancel_right]
        exact sameValueAt_mul2 (sameValueAt_mul2 (sameValueAt_trans (sameValueAt_symm c) (c' N p)) congr_refl2) congr_refl2 p' q
      · rw [map_sub, map_one]
        exact (compatible_iff_sub_one_mem.1 (compatible_of_preserves_range r u (cast_matrix_intertwines_ad (isAut_unipotent_real m')) (cast_integral_matrix_inv_products _).1 (fun x m => (mU _).1 (g1.le ⟨x, (mU x).2 m, rfl⟩))
          (fun x m => (g1.ge ((mU x).2 m)).imp fun _ k => ⟨(mU _).1 k.1, k.2⟩) (ext_iff_mulVec.2 fun x => by
            rw [← mulVec_mulVec]; exact g2 _ ((hYMem _).2 (r.hCenter _ (r.ad_proj_mul_proj_eq_zero u x).1))))).2
    rwa [map_sub, map_one] at this
  have iso := fun γ (m : γ ∈ D.level2 3) => map_arithmeticAction2 D D _ U' x' ((canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real m)) (invLambdaPow x' hx').1.1
  have li : ∀ v ∈ U'.map (castMap2 ε).mulVecLin, ad D.L ℚ v ∈ hNLeMul3 π π' := fun v m =>
    (Submodule.span_le (p := (hNLeMul3 π π').toSubmodule)).2 (by rintro _ ⟨γ, -, k, rfl⟩; exact (compatible_iff_sub_one_mem.1 k).2) (key v m)
  have le : U'.map (castMap2 ε).mulVecLin ≤ U := ((minLie D _ _).2 ((iso ε a).2.2.2.2 (invLambdaPow x' hx').1)).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨v, m, v', m', rfl⟩
    have e := congrArg (· *ᵥ (v' - π *ᵥ v')) (li v m).2
    simp only [← mulVec_mulVec, r.hCenter _ (r.act2 (li v' m').1), zero_mulVec] at e
    rw [mulVec_sub, sub_eq_zero] at e
    exact (mU _).2 (by rw [e]; exact r.monoElt (li v m).1 (r.pp v'))))
  obtain ⟨γ, m, s⟩ := (fieldInput2 D U' x' (invLambdaPow x' hx').1.1).2 3 U y ht.1 ((subset_arithmetic_saturation _ _).trans ((hAlg.2.2 _ _ (alg U' x' (invLambdaPow x' hx').1.1).1.1
    (zero_set_closed hh) fun t a => (em (h t = 0)).elim (fun z => .inr ⟨closed_subset hAlg.1 a, z⟩)
      fun z => .inl (orbit_hull_mono (invLambdaPow x' hx').2 (hCastVal t a z))).resolve_right fun s => baseIndicator (s hw).2))
  have q : realMatrix (castMap2 γ) = hgZero2 ℝ γ := E.LevelThreeApproximation.ratCast_intCast_eq_cast γ
  have := Submodule.finrank_mono (((minLie D U y).2 ht).2.2 _ _ (iso γ m).1 (by rw [← (iso γ m).2.1, q]; exact s))
  rw [finrank_map_gl, ← finrank_map_gl ε U'] at this
  exact Submodule.eq_of_le_of_finrank_le le this ▸ key

inductive GenEigenReachable (H : SquareMatrix n K) : Vec2 n K → Prop
  | z : GenEigenReachable H 0
  | s (k : ℤ) (v : Vec2 n K) : GenEigenReachable H (H *ᵥ v - (k : K) • v) → GenEigenReachable H v
theorem gen_eigen_reachable_of_sl2 {E F H : SquareMatrix n K} (h1 : E * F - F * E = H) (h2 : H * E - E * H = (2 : K) • E) (nil : IsNilpotent E) (v : Vec2 n K) :
    GenEigenReachable H v := by
  obtain ⟨m, e⟩ := nil
  have hCommEH : E * H = H * E - (2 : K) • E := by rw [← h2, sub_sub_cancel]
  have sh : ∀ (c : K) v, E *ᵥ (H *ᵥ v - c • v) = H *ᵥ E *ᵥ v - (c + 2) • E *ᵥ v := fun c v => by
    rw [mulVec_sub, mulVec_mulVec, hCommEH, sub_mulVec, smul_mulVec, mulVec_smul, add_smul, ← mulVec_mulVec]; abel
  have hPowComm : ∀ (i : ℕ) u, E ^ (i + 1) *ᵥ F *ᵥ u = F *ᵥ E *ᵥ E ^ i *ᵥ u + ((i : K) + 1) • (H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u) :=
    fun i u => by
    have b : ∀ w, E *ᵥ F *ᵥ w = F *ᵥ E *ᵥ w + H *ᵥ w := fun w => by
      rw [← h1, sub_mulVec, mulVec_mulVec, mulVec_mulVec, add_sub_cancel]
    induction i with
    | zero => simpa only [zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, one_smul, zero_smul, sub_zero] using b u
    | succ i ih =>
      rw [pow_succ' E (i + 1), ← mulVec_mulVec, ih, mulVec_add, b, mulVec_smul, sh, pow_succ' E i, ← mulVec_mulVec, Nat.cast_succ]
      module
  have hEigenInduct : ∀ j i, i + j = m → ∀ u, E *ᵥ E ^ i *ᵥ u = 0 → GenEigenReachable H (E ^ i *ᵥ u) := fun j => by
    induction j with
    | zero => rintro i rfl u -; rw [show E ^ i = 0 from e, zero_mulVec]; exact .z
    | succ j ih =>
      intro i hi u z
      have e1 : E ^ (i + 1) *ᵥ (((i : K) + 1)⁻¹ • F *ᵥ u) = H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u := by
        rw [mulVec_smul, hPowComm, z, mulVec_zero, zero_add, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)]
      refine .s i _ ?_
      rw [Int.cast_natCast, ← e1]
      exact ih _ (by omega) _ (by rw [e1, sh, z, mulVec_zero, smul_zero, sub_zero])
  have hEigenBack : ∀ w, GenEigenReachable H w → ∀ v, E *ᵥ v = w → GenEigenReachable H v := fun w a => by
    induction a with
    | z => exact fun v z => by simpa using hEigenInduct m 0 (zero_add m) v (by simpa using z)
    | s k w _ ih => rintro v rfl; exact .s (k - 2) v (ih _ (by rw [sh]; push_cast; rw [sub_add_cancel]))
  have hNilEigen : ∀ (j : ℕ) v, E ^ j *ᵥ v = 0 → GenEigenReachable H v := fun j => by
    induction j with
    | zero => exact fun v z => by rw [pow_zero, one_mulVec] at z; exact z ▸ .z
    | succ j ih => exact fun v z => hEigenBack _ (ih _ (by rwa [mulVec_mulVec, ← pow_succ])) v rfl
  exact hNilEigen m v (by rw [e, zero_mulVec])
omit [CharZero K] in
theorem mem_gen_eigenspace_sup_of_reachable {H : SquareMatrix n K} {v : Vec2 n K} (h : GenEigenReachable H v) : v ∈ ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := by
  induction h with
  | z => exact zero_mem _
  | s k v _ ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : End K (Vec2 n K), f = toLin' H - (k : K) • 1 := ⟨_, rfl⟩
    have st : S.map f ≤ S := by
      rw [hS, Submodule.map_iSup]
      exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 (End.mapsTo_maxGenEigenspace_of_comm
        (hf ▸ (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) _)
    obtain ⟨_, ⟨j, rfl⟩, hMin5⟩ := (wellFounded_lt (α := centralizerSet n K)).has_min (Set.range fun j : ℕ => S.map (f ^ j)) ⟨_, 0, rfl⟩
    obtain ⟨u, mu, e⟩ := (eq_of_le_of_not_lt (show S.map (f ^ (j + 1)) ≤ S.map (f ^ j) by
      rw [pow_succ, End.mul_eq_comp, Submodule.map_comp]; exact Submodule.map_mono st) (hMin5 _ ⟨j + 1, rfl⟩)).ge
      ⟨f v, by rw [hS, hf]; exact ih, rfl⟩
    rw [← sub_add_cancel v u]
    exact add_mem (Submodule.mem_iSup_of_mem k ((End.mem_maxGenEigenspace _ _ _).2 ⟨j + 1, by
      rw [← hf, map_sub, e, pow_succ, End.mul_apply, sub_self]⟩)) (hS ▸ mu)

theorem exists_grading_element_of_nilpotent {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) (r : IsTranslationBound L π π') {Z : Vec2 n K} (m : π *ᵥ Z = Z) (nil : IsNilpotent (ad L K Z)) :
    ∃ h, ad L K h ∈ hNLeMul3 π π' ∧ ⨆ k, LaurentPoly (ad L K h) k = ⊤ ∧ Z ∈ LaurentPoly (ad L K h) 2 := by
  classical
  obtain ⟨z, hz⟩ := FiniteGrowthAlgebra.evalSup.exists_ad_sq_preimage_of_nilpotent (killing_det_ne_zero hIndexJ) nil
  obtain ⟨h, hh⟩ : ∃ h, h = ad L K Z *ᵥ ((-2 : K) • π *ᵥ z) := ⟨_, rfl⟩
  have c := (r.ad_mem_of_fixed m).1
  have hAdEigen : ad L K h *ᵥ Z = (2 : K) • Z := by
    rw [ad_mul_vec_antisymm, hh, mulVec_smul, mulVec_smul, mulVec_mulVec z, c, mulVec_mulVec, ← mul_assoc, c, mul_assoc, ← mulVec_mulVec, hz, m,
      neg_smul, neg_neg]
  have li := r.ad_mem_of_fixed (x := h) (hh ▸ r.monoElt c (by rw [mulVec_smul, r.pp]))
  obtain ⟨W, hW⟩ : ∃ W : ℤ → centralizerSet n K, W = fun k : ℤ => End.maxGenEigenspace (toLin' (ad L K h)) k := ⟨_, rfl⟩
  have top : ⨆ k, W k = ⊤ := eq_top_iff.2 fun v _ => hW ▸ mem_gen_eigenspace_sup_of_reachable (gen_eigen_reachable_of_sl2 ((ad_bracket_eq_commutator _ _).symm.trans (congrArg _ hh.symm))
    (by rw [← ad_bracket_eq_commutator, hAdEigen, ad_smul]) nil v)
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hW ▸ (End.independent_maxGenEigenspace _).comp Int.cast_injective) top
  obtain ⟨S, hS⟩ : ∃ S : SquareMatrix n K, ∀ k, ∀ w ∈ W k, S *ᵥ w = (k : K) • w :=
    ⟨LinearMap.toMatrix' (DirectSum.toModule K ℤ _ (fun k => (k : K) • (W k).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int).symm.toLinearMap), fun k w m => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
        (show w = _ from (DirectSum.coeLinearMap_lof W k ⟨w, m⟩).symm), DirectSum.toModule_lof]
      rfl⟩
  have ex : ∀ B C : SquareMatrix n K, (∀ k, ∀ w ∈ W k, B *ᵥ w = C *ᵥ w) → B = C := fun B C e => ext_iff_mulVec.2 fun w =>
    (top.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial
  have monoElt : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ad L K x *ᵥ y ∈ W (i + j) := fun i j x a y b => by
    letI := LT.hModLoc L K; letI := LT.la L K
    rw [hW] at a b ⊢
    simp only [Int.cast_add]
    exact LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (x := h) a b
  have ev : ∀ (k : ℤ) w, ad L K h *ᵥ w = (k : K) • w → w ∈ W k := fun k w e => hW ▸ (End.mem_maxGenEigenspace _ _ _).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 e⟩
  obtain ⟨y, rfl⟩ := exists_ad_of_derivation hIndexJ (δ := S) fun x => ex _ _ fun j w b => by
    have := ex (ad L K w * S) (S * ad L K w - (j : K) • ad L K w) fun i x a => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ a, hS _ _ (monoElt j i w b x a), mulVec_smul, smul_mulVec, Int.cast_add,
        add_smul, add_sub_cancel_left]
    rw [ad_mul_vec_antisymm, mulVec_mulVec, this, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ b, ad_mul_vec_antisymm w,
      mulVec_smul, smul_mulVec, ad_mul_vec_antisymm w, mulVec_neg, smul_neg]
    abel
  refine ⟨y, ⟨ex _ _ fun k w a => ?_, ext_iff_mulVec.2 fun x => ?_⟩, eq_top_iff.2 (top.ge.trans (iSup_mono fun k w a =>
    mem_eigenspace_iff3.2 (hS k w a))), mem_eigenspace_iff3.2 (hS 2 Z (ev 2 Z (by rw [hAdEigen, Int.cast_ofNat])))⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hS k w a, mulVec_smul]
    refine hS k _ ?_
    rw [hW] at a ⊢
    exact End.mapsTo_maxGenEigenspace_of_comm (g := toLin' π) (LinearMap.ext fun x => by
      simp only [End.mul_apply, toLin'_apply, mulVec_mulVec, li.1]) _ a
  · rw [← mulVec_mulVec, hS 0 _ (ev 0 _ (by rw [mulVec_mulVec, li.2]; simp))]
    simp

open LieAlgebra LieSubalgebra LieModule in
theorem exists_regular_element_of_traceForm {𝔤 M : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M]
    [LieModule K 𝔤 M] [FiniteDimensional K M] (nd : ∀ y : 𝔤, (∀ z, traceForm K 𝔤 M y z = 0) → y = 0) (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, hMin5⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : LieRing.IsNilpotent (engel K x) := isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, hzMem, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (hMin5 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩
  have hTraceZero : ∀ (k : ℕ) y z, (LieAlgebra.ad K 𝔤 x ^ k) y = 0 → traceForm K 𝔤 M y ((LieAlgebra.ad K 𝔤 x ^ k) z) = 0 := fun k => by
    induction k with
    | zero => intro y z e; rw [show y = 0 from e]; simp
    | succ k ih =>
      intro y z e
      rw [pow_succ', End.mul_apply, LieAlgebra.ad_apply, ← neg_eq_zero, ← traceForm_apply_lie_apply']
      exact ih _ _ (by rwa [pow_succ] at e)
  haveI : IsLieAbelian (engel K x) := isLieAbelian_of_ker_traceForm_eq_bot K (engel K x) M (eq_bot_iff.2 fun y hy =>
    Subtype.ext (nd y.1 fun z => by
      obtain ⟨k, hk⟩ := (mem_engel_iff _ _ _).1 y.2
      obtain ⟨j, c, le⟩ := ((LieAlgebra.ad K 𝔤 x).eventually_codisjoint_ker_pow_range_pow.and (Filter.eventually_ge_atTop k)).exists
      obtain ⟨p, mp, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.top_le (Submodule.mem_top (x := z)))
      rw [map_add, hTraceZero j _ _ (End.pow_map_zero_of_le le hk), add_zero]
      exact LinearMap.congr_fun hy ⟨p, (mem_engel_iff _ _ _).2 ⟨j, mp⟩⟩))
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

theorem exists_regular_element_of_nondegenerate {V : centralizerSet n K} (s : Lie.Sub L V) (nd : ∀ y ∈ V, (∀ z ∈ V, y ⬝ᵥ killingMatrix2 L K *ᵥ z = 0) → y = 0) {h : Vec2 n K} (m : h ∈ V) :
    ∃ a ∈ V, ∀ b ∈ V, (ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧ (ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧
      ∀ b' ∈ V, ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0) := by
  letI := LT.hModLoc L K; letI := LT.la L K
  let A : LieSubalgebra K (Vec2 n K) := ⟨V, fun a b => s _ a _ b⟩
  obtain ⟨a, k, k'⟩ := exists_regular_element_of_traceForm (K := K) (𝔤 := A) (M := Vec2 n K)
    (fun y e => Subtype.ext (nd y.1 y.2 fun z a => (LT.killingForm_eq_killingMatrix L K y.1 z).symm.trans (e ⟨z, a⟩))) ⟨h, m⟩
  have e : ∀ (j : ℕ) (b : A), ((LieAlgebra.ad K A ⟨h, m⟩ ^ j) b).1 = ad L K h ^ j *ᵥ b.1 := fun j b => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  exact ⟨a.1, a.2, fun b hBetaMem12 => ⟨fun z => congrArg Subtype.val (k ⟨b, hBetaMem12⟩ (Subtype.ext z)), fun z =>
    ⟨(k' ⟨b, hBetaMem12⟩ (Subtype.ext z)).1.imp fun j hj => (e j ⟨b, hBetaMem12⟩).symm.trans (congrArg Subtype.val hj),
      fun b' mb' z' => congrArg Subtype.val ((k' ⟨b, hBetaMem12⟩ (Subtype.ext z)).2 ⟨b', mb'⟩ (Subtype.ext z'))⟩⟩⟩

end PureShimura2.EffectiveLieBound.A
