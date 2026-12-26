/- Reading edition
Defines the quadratic residue u·κπu attached to the Killing form, proving Galois
equivariance, valuation bounds, conjugation formulas, invariance under commuting elements
and p-adic bounds used for a Frobenius filtration.
-/

import P.PureShimura.R.RootIdempotentEigenvalueFacts
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ShiftedBaseIndex
open Matrix NumberField Instances3
open L (harm twistMatrix ad_mul_vec_antisymm ad_smul ad_sub ad_add ad_sum ad_zero killing_symm ad_transpose_killing)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8 hPolar)
open W (reindexRat)

section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {T : Submodule ℂ (Vec2 n ℂ)} (R : RootDecomposition L T) {e ε π : SquareMatrix n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : IsLieEmbedding L L₁ J J' ε) {Y : Vec2 m ℂ} {u : Vec2 n ℂ}
def residue_partition_sum_mem (L : LieLattice2 n) (π : SquareMatrix n ℂ) (u : Vec2 n ℂ) : ℂ := u ⬝ᵥ killingMatrix2 L ℂ *ᵥ π *ᵥ u
theorem residue_aut_apply (σ : ℂ ≃+* ℂ) : σ (residue_partition_sum_mem L π u) = residue_partition_sum_mem L (π.map σ) (σ ∘ u) := by simp [residue_partition_sum_mem, dotProduct, mulVec, killingMatrix2, map_sum]
theorem selectByKeyOrder (k : Fin R.m) (a b : Vec2 n ℂ) : (R.π (R.conjIndex2 k) *ᵥ a) ⬝ᵥ killingMatrix2 L ℂ *ᵥ b = a ⬝ᵥ killingMatrix2 L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← proj_opposite_transpose_killing, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem residue_val_bound (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (v : Val ℂ) {b r : ℝ} (exists_injective_family_of_distinct_fibers : 0 ≤ b) (hrZeroCond : 0 ≤ r) (h : RationalPeriodMap v b π) (q : logT v r u) :
    v.ν (residue_partition_sum_mem L π u) ≤ r * (1 * (b * r)) := nu_sum_le Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (A := killingMatrix2 L ℂ) (fun _ _ => (main_statement_of_inputs4 2).2.1 v _ (isIntegral_intCast _)) (h.mul_vec_eq_of_cm_fixed_torsion q exists_injective_family_of_distinct_fibers hrZeroCond) one_pos.le (by positivity) i) (v.ν.nonneg _) hrZeroCond)
theorem ad_commute_proj (d : (killingMatrix2 L ℂ).det ≠ 0) {x : Vec2 n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : residue_partition_sum_mem L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => ext_of_mulVec2 fun y => by
    obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, ad_mul_vec_antisymm, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← proj_opposite_transpose_killing, mul_assoc, ← neg_neg (killingMatrix2 L ℂ * _), ← ad_transpose_killing, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [residue_partition_sum_mem, ← selectByKeyOrder, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), ad_add, add_mul, mul_add, b, ad_mul_proj_eq_smul_proj R k t, proj_mul_ad_eq_smul_proj R k t,
    a k fun w => o (by rw [residue_partition_sum_mem, w, mulVec_zero, dotProduct_zero])]
include p
theorem residue_conj_inclusion_eq : residue_partition_sum_mem L π (J' *ᵥ Y) = Y ⬝ᵥ killingMatrix2 L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [killing_symm, hBlockEnd p, killing_symm, residue_partition_sum_mem]
theorem mul_eq_idempotent {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem residue_invariant_of_commuting {x : Vec2 m ℂ} {t : GL (Fin m) ℂ} (h : harm L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : residue_partition_sum_mem L π (J' *ᵥ t.1 *ᵥ Y) = residue_partition_sum_mem L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (ext_of_mulVec2 fun y => by
    simp only [← mulVec_mulVec]; rw [inv_embed_ad_mulVec_eq_ad_mulVec p, ad_mulVec_embed_eq_embed_ad_pullback p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [residue_conj_inclusion_eq p, residue_conj_inclusion_eq p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.killingMatrix2 t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : Vec2 n ℂ} {c : ℂ} (w0 : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [ad_mul_vec_antisymm, ← incl_ad_conj_mulVec p, z, ad_zero, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right w0
  · exact empty2 h z (by rw [ad_mulVec_embed_eq_embed_ad_pullback p, q, mulVec_smul])
theorem ad_mul_eq_zero_of_nilpotent (z : PreservesToralSplit R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [ad_mul_vec_antisymm, mulVec_neg, mulVec_neg, incl_ad_conj_mulVec p, proj_mulVec_ad_mulVec_eq_smul R t, eq_zero_of_zsmul_eq_zero, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [ad_sub, ad_sum, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := exists_proj_eq_smul_rootVector R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, ad_zero, zero_mul]
    · rw [← w, ad_smul, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ ext_of_mulVec2 fun y => (mulVec_mulVec _ _ _).symm.trans ((idempotent_mulVec_mem R z (LinearMap.ker (mulVecLin _)) (R.norm_charpoly_root_le _ t).1
    (fun k w => (((R.norm_charpoly_root_le _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.consequence_of_common_and_shared k).1 (this.symm.trans ((R.norm_charpoly_root_le _ t).2 k).1), zero_smul]
theorem norm_residue_le_quadratic {x r : Vec2 m ℝ} (hx : x ∈ periodPoints2 L₁) (t : J' *ᵥ permutationTags x ∈ T) (a : J.map powAct = J) (a' : J'.map powAct = J') (k : Fin R.m)
    (c : (R.π k).map powAct = R.π (R.conjIndex2 k)) : ‖residue_partition_sum_mem L (R.π k) (J' *ᵥ permutationTags r)‖ ≤ r ⬝ᵥ (-(killingMatrix2 L₁ ℝ * twistMatrix L₁ x)) *ᵥ r ∧
      (residue_partition_sum_mem L (R.π k) (J' *ᵥ permutationTags r) = 0 → R.π k *ᵥ J' *ᵥ permutationTags r = 0) := by
  have s : star (permutationTags r) = permutationTags r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ permutationTags r = R.π k *ᵥ J' *ᵥ permutationTags r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, proj_mul_central_mul_proj R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(killingMatrix2 L₁ ℝ * twistMatrix L₁ x)).map Complex.ofReal = -(killingMatrix2 L₁ ℂ * twistMatrix L₁ (permutationTags x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [twistMatrix, twistMatrix, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, PureShimura2.L.killing_complexify, PureShimura2.L.ad_complexify]; rfl
  rw [residue_conj_inclusion_eq p]
  have b := ad_mulVec_embed_eq_embed_ad_pullback p (permutationTags x) (R.π k *ᵥ J' *ᵥ permutationTags r)
  have o : star (permutationTags r - J *ᵥ R.π k *ᵥ J' *ᵥ permutationTags r) ⬝ᵥ killingMatrix2 L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ permutationTags r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from comp_mulVec_eq_map_mulVec powAct _ _, comp_mulVec_eq_map_mulVec, comp_mulVec_eq_map_mulVec, show powAct ∘ permutationTags r = _ from s, s, a, a', c, sub_dotProduct,
      hBlockEnd p, selectByKeyOrder, i, ← residue_conj_inclusion_eq p, residue_partition_sum_mem, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), ad_mul_proj_eq_smul_proj R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ permutationTags r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, killingMatrix2 L₁ ℂ *ᵥ w = μ • (-(killingMatrix2 L₁ ℂ * twistMatrix L₁ (permutationTags x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | w0 := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, twistMatrix L₁ (permutationTags x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ permutationTags x) * R.α k (J' *ᵥ permutationTags x), by
      rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ w0 (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, PureShimura2.L.involution_mul_self (PureShimura2.L.ad_complex_cube hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := polynomial_matrix_degree_bounds (r := r ⬝ᵥ (-(killingMatrix2 L₁ ℝ * twistMatrix L₁ x)) *ᵥ r) (PureShimura2.L.pos_coeff hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← PureShimura2.L.complexify_mulVec2]; simp only [dotProduct, permutationTags, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem eq_zero_of_conj_vanish {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) {w : Vec2 D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [map_mul8, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
theorem rowSchedule (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (v : Val ℂ) {r : ℝ} (hrZeroCond : 0 ≤ r) {U : Vec2 κ.D₁.n ℂ} (h : logT v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have exists_injective_family_of_distinct_fibers := inv_nonneg.2 (v.ν.nonneg q₁)
  (residue_val_bound main_statement_of_inputs4 v exists_injective_family_of_distinct_fibers (mul_nonneg exists_injective_family_of_distinct_fibers hrZeroCond) (bounded_map_of_scaled_integral (.refl ℂ) main_statement_of_inputs4 v (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.1 κ.num.1 κ.b.quarterMin.2.1)
    ((bounded_map_of_scaled_integral σ main_statement_of_inputs4 v κ.b.rat.2.2.2.1 dvd_rfl κ.b.quarterMin.2.1).mul_vec_eq_of_cm_fixed_torsion h exists_injective_family_of_distinct_fibers hrZeroCond)).trans_eq (by ring)
theorem residue_padic_val_bound (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) {l : pairConsistencyIndicator} (m : l ∈ τ.𝓛) {y : Vec2 κ.D₁.n ℚ_[l]} {r : ℝ} (hrZeroCond : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → logT (padicVal l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have hOnCondition := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have hMapJEq : ∀ σ ρ, IsRelated2 i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := rowSchedule κ main_statement_of_inputs4 v.toVal hrZeroCond (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (ext_of_mulVec2 fun w => CellAssignment.comp_injective4 v.κ (by
    rw [zero_mulVec, CellAssignment.valuation_pointX_nonneg_of_torsion]
    refine eq_zero_of_conj_vanish κ.b fun σ => ?_
    by_cases hFixes4 : ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 i.F σ ρ
    · obtain ⟨ρ, hFixes4, a⟩ := hFixes4
      rw [hMapJEq σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => hFixes4 _, ← comp_mulVec_eq_map_mulVec, comp_mulVec_eq_map_mulVec v.κ, map_mul8, ad_map_eq_ad_comp, mulVec_mulVec,
        ← Matrix.mul_assoc, p.retract_mul_ad_eq, Matrix.mul_assoc, hOnCondition.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, CellAssignment.valuation_pointX_nonneg_of_torsion]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, comp_mulVec_eq_map_mulVec, mulVec_mulVec, (hOnCondition.off σ hFixes4).1,
        zero_mulVec])) k)
  obtain ⟨t, hTCondition, t1, t2⟩ := CellAssignment.tor ((CellAssignment.boundedWeights_map_iff v.κ).2 d.ty.1.isBounded_iff2.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := CellAssignment.weight_induction_of_bounded d.ty.1.isBounded_iff2.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, CellAssignment.valuation_pointX_nonneg_of_torsion, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, CellAssignment.comp_add2, CellAssignment.comp_add2, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((CellAssignment.mem_weightSpace_map_iff v.κ).2 a), d.tt.2.2 k y a, CellAssignment.comp_smul4, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases hFixes4 : ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 i.F σ ρ
  · obtain ⟨ρ, hFixes4, a⟩ := hFixes4
    obtain ⟨k, hk⟩ := (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [hMapJEq σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => hFixes4 _, ← comp_mulVec_eq_map_mulVec,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← residue_aut_apply, v.iso ρ hFixes4]
    by_cases o : residue_partition_sum_mem D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, residue_invariant_of_commuting p (CellAssignment.mem_G_iff.1 hTCondition).1 t2 (ad_commute_proj s.R' (L.killing_det_ne_zero D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [hOnCondition.on.2.2.2]
    obtain w | w := τ.htPos2.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.proj2.2.1) s.proj2.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, residue_invariant_of_commuting (p.map σ) (CellAssignment.mem_G_iff.1 hTCondition).1 t2 (by
      rw [← d.cut.2.2.2.1, comp_mulVec_eq_map_mulVec, mulVec_mulVec, (hOnCondition.off σ hFixes4).1, zero_mulVec, ad_zero, zero_mul, mul_zero])]
    exact U σ j

theorem projective_filtration_of_diagonalization (exists_iterated_contraction : BoundedSymplecticDiagonalization) (rational_norm_bound_holds : productFormulaBound) (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (structProps : structureProperties) : FrobeniusProjectiveFiltration := by
  intro c c₁
  refine (exists_iterated_contraction c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e hAdNilpotent pa hScaleChain
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := finiteDimensional_sup_sup s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have q0 := κ.b.quarterMin.2.1
  have hMapAd : hMem8 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (permutationTags (countable_algebraicClosure_rat y')) := ad_map_eq_ad_comp (Rat.castHom ℂ) y'
  have hComplexAdNilpotent : IsNilpotent (ad κ.D₁.L ℂ (permutationTags (countable_algebraicClosure_rat y'))) := hMapAd ▸ hAdNilpotent.map (Rat.castHom ℂ).mapMatrix
  have ce := ad_mul_eq_zero_of_nilpotent s.R' p (preservesToralSplit_of_structure s structProps) hComplexAdNilpotent (hMapAd ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')) = κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y') := fun σ =>
    (comp_mulVec_eq_map_mulVec σ _ (permutationTags (countable_algebraicClosure_rat y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => norm_residue_le_quadratic s.R' (p.map σ) (r := countable_algebraicClosure_rat y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.quarterMin.2.2.1.2.2.2.1 _ s.mem_roots_map_of_eval_eq_zero.2.1.pt.1.1)) (by
      rw [LiftedCellData.x', reindexRat, L.complexify_mulVec2, show Matrix.map _ Complex.ofReal = (height_mul2 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [height_mul2],
        mulVec_mulVec, ← map_mul8, mul_eq_idempotent p κ.b.conj_mul_eq2.2.2.2.1]
      exact mulVec_mem_toral_of_mem_center s.R' (p.map σ).e (L.mem_rationalSpan_iff_forall_functional.2 fun φ =>
        L.mem_real_span_iff_rho_add_central.1 s.mem_roots_map_of_eval_eq_zero.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (withTensor s κ.b.rat.1 σ) (withTensor s κ.b.rat.2.1 σ) k (s.mem_roots_map_of_eval_eq_zero.2.1.pr k).2.2.2.2.1
  have hValuationBound : ∀ (l : pairConsistencyIndicator) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [CellAssignment.inv_nu_eq_pow _ h]; exact one_le_pow₀ (one_le_prime l)
    have hPadicNormLeOne : logT (padicVal l) 1 (Rat.castHom ℚ_[l] ∘ matrixCentralizer y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have hCastYEq : Rat.castHom ℚ_[l] ∘ y' = (shiftedCoordEval l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ matrixCentralizer y) := e ▸ comp_mulVec_eq_map_mulVec _ _ _
    rw [show permutationTags (countable_algebraicClosure_rat y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, hKCondition, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine residue_padic_val_bound κ main_statement_of_inputs4 m (by positivity) ce (fun z => mono45 (sp l m k ((κ.on l m).2.2.1 ▸ hKCondition) _ z ?_) ?_) σ j
      · rw [hCastYEq, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion kK.1.2.1.1 hPadicNormLeOne one_pos.le one_pos.le
      · rw [pow_mul', ← CellAssignment.inv_nu_eq_pow (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine rowSchedule κ main_statement_of_inputs4 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [hCastYEq]
      refine (RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion ((tr.2.2 l).1 m).1 hPadicNormLeOne (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← valuation_natCast_eq_padicNorm (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have hMulVecMemSup : ∀ k, (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      inv2 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (hMulVecMemSup k)
        (inv2 (A := killingMatrix2 D.L ℂ) (fun _ _ => intCast_mem _ _) (inv2 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.1 a b)) hMulVecMemSup) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * residue_partition_sum_mem D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y')) := fun φ => by
      obtain ⟨σ, h⟩ := GeometricPointStabilizers.HasBoundedProjectiveCoords.exists_complex_auto_extending (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [residue_aut_apply, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := rational_norm_bound_holds _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (hValuationBound ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) hScaleChain Module.finrank_pos.ne').not_ge this)
  have t := mem_hom_iff_intertwines s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y') = 0 := L.eq_zero_of_ad_eq_zero D.mem (ext_of_toral_and_roots s.R' (fun b w => by rw [zero_mulVec, (s.R'.norm_charpoly_root_le _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.norm_charpoly_root_le _ t).2 k).1, nil' p hComplexAdNilpotent (s.R'.consequence_of_common_and_shared k).1 ((s.R'.norm_charpoly_root_le _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (eq_zero_of_conj_vanish κ.b fun σ => by rw [← sY, u, CellAssignment.valuation_pointX_nonneg_of_torsion]) k))
  have : matrixCentralizer y = 0 := by rw [← one_mulVec (matrixCentralizer y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura2.PadicLevelBounds.ShiftedBaseIndex
