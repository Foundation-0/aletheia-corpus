/- Reading edition
Defines the adjoint matrix map of a structure-constant Lie algebra, proves its bracket
identities, and studies eigenvectors of the complex adjoint at domain points with
truncated exponentials.
-/

import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.negStep
open Matrix Complex PureShimura2.Datum2

section
variable {n : ℕ} (L : LieLattice2 n) {R S : Type} [CommRing R] [CommRing S]
def adLinear (R : Type) [CommRing R] : Vec2 n R →ₗ[R] SquareMatrix n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem ad_add (x y : Vec2 n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (adLinear L R) x y
theorem ad_sub (x y : Vec2 n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (adLinear L R) x y
theorem ad_smul (c : R) (x : Vec2 n R) : ad L R (c • x) = c • ad L R x := map_smul (adLinear L R) c x
theorem eq_zero_of_ad_eq_zero : ad L R 0 = 0 := map_zero (adLinear L R)
theorem ad_map_ringHom (φ : R →+* S) (x : Vec2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_ad_mulVec (φ : R →+* S) (x y : Vec2 n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← ad_map_ringHom]; exact (φ.map_mulVec _ _ i).symm
theorem ad_mulVec_antisymm2 (x y : Vec2 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem base_scale_input (x y : Vec2 n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : Vec2 n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem bracket_mem_reduce {U U' : RationalSubspace n} {W : Submodule ℝ (Vec2 n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', countable_algebraicClosure_rat (ad L ℚ a *ᵥ b) ∈ W) {x y : Vec2 n ℝ}
    (hx : x ∈ project2 U) (hy : y ∈ project2 U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (countable_algebraicClosure_rat a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (countable_algebraicClosure_rat a) *ᵥ countable_algebraicClosure_rat b = countable_algebraicClosure_rat (ad L ℚ a *ᵥ b) := map_ad_mulVec L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [eq_zero_of_ad_eq_zero, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [ad_add, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [ad_smul, smul_mulVec]; exact W.smul_mem _ a
theorem lie_image_span_mono {U U' : RationalSubspace n} (h : U ≤ U') : project2 U ≤ project2 U' := Submodule.span_mono (Set.image_mono h)
theorem cast_mem_realSpan {U : RationalSubspace n} {x : Vec2 n ℚ} (h : x ∈ U) : countable_algebraicClosure_rat x ∈ project2 U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {u ξ η : Vec2 D.n ℂ} {a b : ℂ} {N : ℕ} {v : SquareMatrix D.n ℤ}

theorem bilin_reduction (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem torsionCompat_of_admissible (h : D.IsAdmissibleExtension U y) : D.TorsionMatrixCompatibility U y :=
  ⟨h.1, h.2.1, fun _ hx => bracket_mem_reduce D.L (fun a u b w => cast_mem_realSpan (h.2.1 a u b w)) h.2.2 (cast_mem_realSpan hx)⟩
theorem ad_mulVec_mem_reduce (h : D.TorsionMatrixCompatibility U y) (hx : x ∈ project2 U) : ad D.L ℝ y *ᵥ x ∈ project2 U :=
  (Submodule.span_le (p := (project2 U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem mem_lie_domain_iff_admissible (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (h : D.IsAdmissibleExtension U y) (hx : D.TorsionMatrixCompatibility U x) : x ∈ D.subspaceSlice U y := by
  have n1 := torsionCompat_of_admissible h
  have hOverflowBound := (overflow_le_bucket_capacity D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.lieCenter U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : project2 (U ⊔ D.lieCenter U) ≤ project2 U ⊔ project2 (D.lieCenter U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, cartanForm_map_one, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, cast_mem_realSpan p1, _, cast_mem_realSpan cartanForm_map_one, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((energyBounds D U y n1).2.1 (U ⊔ D.lieCenter U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, lie_image_span_mono le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, cartanForm_map_one, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', complement_mul_add, rfl⟩ := Submodule.mem_sup.1 w'
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, z p p1 q' complement_mul_add, ad_mulVec_antisymm2 _ q p', z p' p2 q cartanForm_map_one, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (hOverflowBound.2.1 q cartanForm_map_one q' complement_mul_add)
  · obtain ⟨p, p1, q, cartanForm_map_one, e⟩ := Submodule.mem_sup.1 (s (cast_mem_realSpan w))
    rw [← e, mulVec_add]
    exact add_mem (lie_image_span_mono le_sup_left (ad_mulVec_mem_reduce n1 p1)) (lie_image_span_mono le_sup_right (ad_mulVec_mem_reduce hOverflowBound cartanForm_map_one))
  · obtain ⟨p, p1, q, cartanForm_map_one, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have complement_mul_add : ad D.L ℝ y *ᵥ q = 0 := bracket_mem_reduce D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 cartanForm_map_one
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, complement_mul_add, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (bilin_reduction h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ ad_mulVec_mem_reduce n1 (ad_mulVec_mem_reduce n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (lie_image_span_mono le_sup_right a2) (lie_image_span_mono le_sup_left (sub_mem a1 h.2.2))

def liftToGenericFiber (N : ℕ) (v : SquareMatrix D.n ℂ) : SquareMatrix D.n ℂ := (N : ℂ) • 1 - v

theorem intMatrix_mulVec_eq_sum (v : SquareMatrix D.n ℤ) {R : Type} [CommRing R] (x : Vec2 D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem mem_degreeBlock_of_kernel (h : D.IsCellProjection U N v) (e : liftToGenericFiber N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ degreeBlock U := by
  rw [liftToGenericFiber, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, intMatrix_mulVec_eq_sum] at e
  rw [← (degreeBlock U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]⟩)

theorem lift_mulVec_tags_eq_zero (h : D.IsCellProjection U N v) (hy : D.TorsionMatrixCompatibility U y) (hx : x ∈ project2 U) : liftToGenericFiber N (v.map Int.cast) *ᵥ permutationTags x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ project2 U := by
    rw [hr, intMatrix_mulVec_eq_sum]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]⟩))
  have r2 : ∀ z ∈ project2 U, r ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (killingMatrix2 D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (Pi.single j 1) - matrixCentralizer (v *ᵥ Pi.single j 1)) := by
        rw [hr, intMatrix_mulVec_eq_sum]; ext i; simp [countable_algebraicClosure_rat, matrixCentralizer, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • matrixCentralizer (Pi.single j 1) - matrixCentralizer (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, countable_algebraicClosure_rat, killingMatrix2, of_apply] at this ⊢
      exact_mod_cast this) hz
  have hRZero : r = 0 := by_contra fun e => ((bilin_reduction hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (ad_mulVec_mem_reduce hy (ad_mulVec_mem_reduce hy r1))))
  rw [liftToGenericFiber, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans hRZero) i
  simp only [mulVec, dotProduct, permutationTags, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem ad_ofReal_eq_map (y : Vec2 D.n ℝ) : D.complexAdjoint y = ofRealHom.mapMatrix (ad D.L ℝ y) := (ad_map_ringHom D.L ofRealHom y).symm

theorem lift_commutes_adjoint (idealUnit : PureShimura2.N.domainAutomorphismProperties) (hx : x ∈ D.X) (h : D.PreservesPeriodFlag (v.map Int.cast) x) :
    liftToGenericFiber N (v.map Int.cast) * D.complexAdjoint x = D.complexAdjoint x * liftToGenericFiber N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((idealUnit D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.PreservesPeriodFlag · x) e).mpr h))
  rw [map_mul, map_mul, e, ← ad_ofReal_eq_map] at this
  rw [liftToGenericFiber, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def LaurentPoly (y : Vec2 D.n ℝ) (a : ℂ) (u : Vec2 D.n ℂ) : Prop := D.complexAdjoint y *ᵥ u = a • u

theorem ResidueVector (h : y ∈ D.X) : D.complexAdjoint y * (D.complexAdjoint y * D.complexAdjoint y) = -D.complexAdjoint y := by
  rw [← pow_three, ad_ofReal_eq_map, ← map_pow, (bilin_reduction h).1, map_neg]
theorem adjoint_mul_projections (h : y ∈ D.X) : D.complexAdjoint y * D.pm y = -I • D.pm y ∧ D.pm y * D.complexAdjoint y = -I • D.pm y ∧
    D.complexAdjoint y * D.bracket2 y = I • D.bracket2 y := by
  simp only [pm, bracket2, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, ResidueVector h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem pm_mulVec_eigen_neg_I (h : y ∈ D.X) (u : Vec2 D.n ℂ) : LaurentPoly y (-I) (D.pm y *ᵥ u) := by
  rw [LaurentPoly, mulVec_mulVec, (adjoint_mul_projections h).1, smul_mulVec]
theorem proj_mulVec_eigen_I (h : y ∈ D.X) (u : Vec2 D.n ℂ) : LaurentPoly y I (D.bracket2 y *ᵥ u) := by
  rw [LaurentPoly, mulVec_mulVec, (adjoint_mul_projections h).2.2, smul_mulVec]
theorem LaurentPoly.smul (h : LaurentPoly y a u) (c : ℂ) : LaurentPoly y a (c • u) := by rw [LaurentPoly, mulVec_smul, h, smul_comm]
theorem LaurentPoly.neg2 (h : LaurentPoly y a u) : LaurentPoly y a (-u) := by rw [LaurentPoly, mulVec_neg, h, smul_neg]
theorem LaurentPoly.pm (h : LaurentPoly y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem LaurentPoly.shift (h : LaurentPoly y a ξ) : D.complexAdjoint y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.complexAdjoint y + a • ad D.L ℂ ξ := by
  rw [← ad_smul, ← h, complexAdjoint, base_scale_input, add_sub_cancel]
theorem LaurentPoly.monoElt (h : LaurentPoly y a ξ) (h' : LaurentPoly y b u) : LaurentPoly y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [LaurentPoly, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem LaurentPoly.eq_zero_of_laurent_int_mul_I (hy : y ∈ D.X) (k : ℤ) (h : LaurentPoly y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (ResidueVector hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.complexAdjoint y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem eigen_zero_self (y : Vec2 D.n ℝ) : LaurentPoly y 0 (permutationTags y) :=
  (self_eq_neg.1 (ad_mulVec_antisymm2 D.L (permutationTags y) (permutationTags y))).trans (zero_smul ℂ (permutationTags y)).symm

theorem degree_blockSum_ge (hy : y ∈ D.X) {ζ : Vec2 D.n ℂ} (h1 : LaurentPoly y (-I) ξ) (h2 : LaurentPoly y (-I) η) (h3 : LaurentPoly y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : LaurentPoly y 0 ((1 + D.complexAdjoint y * D.complexAdjoint y) *ᵥ u) := by
    rw [LaurentPoly, mulVec_mulVec, mul_add, ResidueVector hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.complexAdjoint y * D.complexAdjoint y) *ᵥ u + D.pm y *ᵥ u + D.bracket2 y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.complexAdjoint y * D.complexAdjoint y + D.pm y + D.bracket2 y = 1 by rw [Datum2.pm, bracket2, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.monoElt (h2.monoElt (h3.monoElt h0))).eq_zero_of_laurent_int_mul_I hy (-3) (by push_cast; ring) (by norm_num),
    (h1.monoElt (h2.monoElt (h3.monoElt (pm_mulVec_eigen_neg_I hy u)))).eq_zero_of_laurent_int_mul_I hy (-4) (by push_cast; ring) (by norm_num),
    (h1.monoElt (h2.monoElt (h3.monoElt (proj_mulVec_eigen_I hy u)))).eq_zero_of_laurent_int_mul_I hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem exp_add_of_eigen (hy : y ∈ D.X) (h1 : LaurentPoly y (-I) ξ) (h2 : LaurentPoly y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := base_scale_input D.L η ξ
  rw [(h2.monoElt h1).eq_zero_of_laurent_int_mul_I hy (-2) (by push_cast; ring) (by norm_num), eq_zero_of_ad_eq_zero, eq_comm, sub_eq_zero] at c
  simp only [e2, ad_add, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    degree_blockSum_ge hy h1 h1 h2, degree_blockSum_ge hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem e2_neg_mul_self (hy : y ∈ D.X) (h : LaurentPoly y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← exp_add_of_eigen hy h.neg2 h, ← exp_add_of_eigen hy h h.neg2, neg_add_cancel, add_neg_cancel]
  simp [e2, eq_zero_of_ad_eq_zero]
theorem exp_mulVec_expand (ξ u : Vec2 D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem exp_mulVec_self (h : LaurentPoly y (-I) ξ) : D.e2 ξ *ᵥ permutationTags y = permutationTags y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ permutationTags y = I • ξ := (ad_mulVec_antisymm2 _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [exp_mulVec_expand, e, mulVec_smul, self_eq_neg.1 (ad_mulVec_antisymm2 D.L ξ ξ), smul_zero, smul_zero, add_zero]

end PureShimura2.negStep
