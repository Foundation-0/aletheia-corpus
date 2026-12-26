/- Reading edition
Studies a representation extended to real and complex spans, proving injectivity,
commutation and bracket identities with the theta matrix, and bounding field extensions
where Galois actions become trivial at a level.
-/

import P.PureShimura.D.DomainConstantAssembly
import P.PureShimura.F.FieldDegreeBoundsForGaloisOrbits
import P.PureShimura.R.RationalRepresentationsOfComplexBlocks
import P.PureShimura.C.CongruenceReductionOfIntegerMatrices
import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis
import P.PureShimura.I.InvariantPolynomialsUnderSymmetries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.Ab
open Matrix PureShimura2.L PureShimura2.HasPermutationExpansion
open Siegel2 (MatrixFamily toR intToRat hcLe2)
open E (ComplexSubfield)
open AdicBranch (IsIntegralAutomorph)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} {i : MatrixFamily g ℚ}

lemma rep_map_linearFunctional {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : Vec2 D.n K) : (guardedPhi ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma rep_injOn_complexSpan (h : Set.InjOn ρ U) : Set.InjOn (guardedPhi ρ ℂ) (degreeBlock U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (mem_rationalSpan_iff_forall_functional.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← rep_map_linearFunctional, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma realSpan_map_rat_mem {W : Siegel2.Lie g} {Y : MatrixFamily g ℝ} (h : Y ∈ Siegel2.project2 W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma commute_map_rat {Y : MatrixFamily g ℝ} {w : MatrixFamily g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma toR_mul7 (a b : MatrixFamily g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma commute_realRep {w : MatrixFamily g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ project2 U) : Commute (toR w) (guardedPhi ρ ℝ x) :=
  (realSpan_le_iff (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ guardedPhi ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ guardedPhi ρ ℝ))).2 (fun u a => by
    change toR w * guardedPhi ρ ℝ _ = guardedPhi ρ ℝ _ * toR w
    rw [linearExtension_real_ratCast, ← toR, ← toR_mul7, ← toR_mul7, h u a]) m
def imageLieSubalgebra (r : Real D U ρ y τ) : Siegel2.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma realRep_mem_endoRange (r : Real D U ρ y τ) {x} (m : x ∈ project2 U) : guardedPhi ρ ℝ x ∈ Siegel2.project2 (imageLieSubalgebra r) :=
  (realSpan_le_iff (W := (Siegel2.project2 (imageLieSubalgebra r)).comap (guardedPhi ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (linearExtension_real_ratCast ρ u).symm⟩) m
lemma theta_bracket_realRep (r : Real D U ρ y τ) {x} (m : x ∈ project2 U) : hcLe2 τ * guardedPhi ρ ℝ x - guardedPhi ρ ℝ x * hcLe2 τ = (2 : ℝ) • guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = guardedPhi ρ ℝ := LinearMap.ext fun x => (realSpan_le_iff (W := LinearMap.eqLocus s (guardedPhi ρ ℝ))).2
    (fun u _ => (s1 u).trans (linearExtension_real_ratCast ρ u).symm) mem_realSpan_top
  exact s2 x m
lemma endoRange_isFlat (l1 : Siegel2.coefficientNorm2) (r : Real D U ρ y τ) : Siegel2.IsMinimalLie (imageLieSubalgebra r) τ := by
  have hFact := ad_mulVec_mem_of_generators r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← linearExtension_real_ratCast, theta_bracket_realRep r (cast_mem_realSpan p)]
    exact Submodule.smul_mem _ _ (realRep_mem_endoRange r (hFact _ (cast_mem_realSpan p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 m.1 φ, show ρ _ ∈ W from
      rep_map_linearFunctional φ x ▸ realSpan_map_rat_mem (h ⟨realRep_mem_endoRange r m.1, ?_⟩) φ⟩) p).2
  have e1 := theta_bracket_realRep r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (theta_bracket_realRep r (hFact _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (hcLe2 τ), ← e1, ad_sq_on_pp_eq_neg r.1.1.1 m.2, map_neg] at e2
  change hcLe2 τ * guardedPhi ρ ℝ x + guardedPhi ρ ℝ x * hcLe2 τ = 0
  generalize hcLe2 τ = J, guardedPhi ρ ℝ x = X at j e2
  have e3 : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) e3, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma endoRange_le_partner (overflow_le_bucket_capacity : F.SpecialLieStructure) (h : UniformResiduesBelowDepth y U ρ τ i) (d : D.shiftDerivation U = U) (m : U ≤ D.partner y) : imageLieSubalgebra h.re ≤ Siegel2.partner τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, hOverflow, -⟩ := overflow_le_bucket_capacity D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (MatrixFamily g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • hcLe2 τ - guardedPhi ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.hcLe2 a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [commute_realRep p a1, (toR_mul7 _ _).symm.trans ((congrArg toR q.symm).trans (toR_mul7 _ _))])).smul_right _).sub_right (commute_realRep p a1)
  have hBracketMem : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, hzMem, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', hZPrimeMem, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (hZPrimeMem.2 z hzMem.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (hZPrimeMem.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (hzMem.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ project2 (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← rep_map_linearFunctional, ← sub_sub_cancel ((2⁻¹ : ℝ) • hcLe2 τ) (guardedPhi ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (realSpan_map_rat_mem (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      commute_map_rat (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact commute_map_rat (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine commute_map_rat (sub_eq_zero.1 ?_) φ
    have e1 := theta_bracket_realRep r (cast_mem_realSpan q)
    have e2 : guardedPhi ρ ℝ (ad D.L ℝ a *ᵥ countable_algebraicClosure_rat u) = guardedPhi ρ ℝ a * toR (ρ u) - toR (ρ u) * guardedPhi ρ ℝ a :=
      (realSpan_le_iff (W := LinearMap.eqLocus (guardedPhi ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (countable_algebraicClosure_rat u) ∘ₗ adLinear D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ guardedPhi ρ ℝ))).2 (fun v p => by
          change guardedPhi ρ ℝ (ad D.L ℝ _ *ᵥ _) = guardedPhi ρ ℝ _ * _ - _ * guardedPhi ρ ℝ _
          rw [ad_cast_mulVec_cast, linearExtension_real_ratCast, linearExtension_real_ratCast, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← toR_mul7, ← toR_mul7]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, ad_add, add_mulVec, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 a2 _ (cast_mem_realSpan q), neg_zero, zero_add, e2, linearExtension_real_ratCast, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.lieCenter U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, mem_centralizer_iff2.1 c2 u u1.1, ad_mul_vec_antisymm c v, mem_centralizer_iff2.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (hBracketMem u u1 v v1)⟩ (hOverflow.2.1 c c1 c' c2), by
      rw [realSpan_sup, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, mem_centralizer_iff2.1 c2 x p, add_zero, ← e, ad_add, add_mulVec, ad_mul_vec_antisymm c v, mem_centralizer_iff2.1 c1 v v1.1, neg_zero, add_zero]
  exact hBracketMem u u1 v v1

lemma hom_isSaturated {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def intCastVec (R : Type) [CommRing R] (a : Vec2 n ℤ) : Vec2 n R := Int.castRingHom R ∘ a
lemma ringHom_comp_intCast {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Vec2 n ℤ) : f ∘ intCastVec R a = intCastVec R' a :=
  funext fun _ => map_intCast f _
lemma ratCast_intVector_eq (a : Vec2 n ℤ) : permutationTags (countable_algebraicClosure_rat (matrixCentralizer a)) = intCastVec ℂ a := funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, intCastVec]
lemma complexSpan_le_iff {U : RationalSubspace n} {W : Submodule ℂ (Vec2 n ℂ)} : degreeBlock U ≤ W ↔ ∀ a, matrixCentralizer a ∈ U → intCastVec ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, ratCast_intVector_eq a⟩), fun h => span_le_of_real_mem fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← ratCast_intVector_eq, e, show permutationTags (countable_algebraicClosure_rat ((d : ℚ) • x)) = (d : ℂ) • permutationTags (countable_algebraicClosure_rat x) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def hgLe2 (k : ComplexSubfield) : Subgroup IsIntegralAutomorph := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def CutOutInWeight2 {k : ComplexSubfield} (H : Subgroup (hgLe2 k)) (k' : ComplexSubfield) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : hgLe2 k, σ.1 ∈ hgLe2 k' → σ ∈ H
open Polynomial in
lemma exists_bounded_cutoff_field (f1 : ThetaMatrixArithmetic.pairedRowProduct) {k k₁ : ComplexSubfield} [FiniteDimensional ℚ k] {H : Subgroup (hgLe2 k)} (h0 : H.index ≠ 0) (c : CutOutInWeight2 H k₁) :
    ∃ k', k ≤ k' ∧ CutOutInWeight2 H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : IsIntegralAutomorph, σ a = a → σ ∈ hgLe2 k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : hgLe2 k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : hgLe2 k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open Siegel2 Siegel2.ThetaAndLieBounds
variable (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) {σ : IsIntegralAutomorph} {v w : ℕ → MatrixFamily g ℤ}
include l1 routing_lower_bound
lemma reductions_agree_of_same_action (m : GaloisCompatibleData σ τ τ v) (m' : GaloisCompatibleData σ τ τ w) (c : CongruentMod 3 (v 3) 1) (c' : CongruentMod 3 (w 3) 1) {N : ℕ} (hPos13 : 0 < N) :
    gatherAt N (w N) = gatherAt N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := GaloisActionOnDomainPoints.galois_symplectic_action_transport l1 routing_lower_bound g σ τ τ τ v w 1 (one_mem _) m (by rwa [((routing_lower_bound g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (GaloisActionOnDomainPoints.galois_inverse_and_commutant l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := GaloisActionOnDomainPoints.intToRat_injective (by rw [hA, GaloisActionOnDomainPoints.intToRat_smul, intToRat, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → gatherAt N (u N) * gatherAt N (v N) = 1 := fun N p => by rw [← map_mul, congr_iff_reduce_eq.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => LinearGroup.IntegralAdjointCasts.hom_isSaturated (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => congr_iff_reduce_eq.2 (by
    rw [map_mul, map_mul, congr_iff_reduce_eq.1 (m'.action_entry_compatible N N' p q), congr_iff_reduce_eq.1 (m₁.action_entry_compatible N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (congr_iff_reduce_eq (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, congr_iff_reduce_eq.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have e3 : ∀ N, 0 < N → gatherAt N (w N) = gatherAt N (of B') * gatherAt N (v N) := fun N p => by
    rw [← (congr_iff_reduce_eq (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have hDualBound := e3 3 three_pos
  rw [congr_iff_reduce_eq.1 c, congr_iff_reduce_eq.1 c', ← map_mul, mul_one] at hDualBound
  choose T hT using congr_iff_reduce_eq.2 hDualBound.symm
  obtain rfl : β = intToRat (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg intToRat (Matrix.ext e1)).trans (GaloisActionOnDomainPoints.intToRat_smul d (of B'))))
  have hToREq : toR (intToRat (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.Siegel4.HasPermutationExpansion.eq_zero_of_unipotent_finite_order ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (GaloisActionOnDomainPoints.periodComplexStructure_action routing_lower_bound b m.src).2
    rw [toR_mul7, toR_mul7, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← hToREq, Siegel2.extendModuli, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * hcLe2 τ)) k)
  rw [e3 N hPos13, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma exists_field_trivial_level (base : Siegel2.ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hThetaAux24 : ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {k : E.ComplexSubfield} (o : Over k τ) {N : ℕ} (hPos13 : 0 < N) :
    ∃ k' : E.ComplexSubfield, FiniteDimensional ℚ k' ∧ ∀ σ ∈ hgLe2 k', ∃ v, GaloisCompatibleData σ τ τ v ∧ CongruentMod 3 (v 3) 1 ∧ CongruentMod N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := frobeniusData_and2 (base g 1 one_pos) (frobenius_bounded routing_lower_bound base a1 (GaloisActionOnDomainPoints.galois_composition_and_level_four l1 routing_lower_bound) hThetaAux24 c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, hSpec⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, hCBound⟩ := exists_field_ext_bound_of_finite_orbit routing_lower_bound hThetaAux24 f1 b hM
  have := adjoin.finiteDimensional (((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := hCBound τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(routing_lower_bound g).1]; exact (congrArg (rationalSymplecticAction · τ) (Matrix.map_one _ rfl rfl)).trans ((routing_lower_bound g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (hSpec τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => congr_iff_reduce_eq.2 ((congr_iff_reduce_eq.1 (x.1.action_entry_compatible N M hM d)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end PureShimura2.BinaryPolynomial2.Ab
