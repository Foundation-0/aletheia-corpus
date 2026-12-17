/- Reading edition
Restates in the core context that bounded quotient families, nilpotent exponential
estimates and good reduction bounds together yield the weight one orbit count.
-/

import P.PureShimura.W.WeightOneOrbitCount
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements
import P.PureShimura.W.WeightProjectorAndExponentialCores

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
open Matrix Finset PureShimura2.L CellAssignment ModularImageIndex
theorem weight_one_orbit_count_core [PureShimuraBounds2.T.Sc] (de : PureShimura2.PadicLevelBounds.T.boundedQuotientFamily) (hCompat69 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (intervalGrading : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) : PureShimura2.PadicLevelBounds.T.WeightOneCaseOrbitCount := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨firstConst, hRest16⟩ := exp_congruence_core hCompat69 c
  obtain ⟨sameValueAt, hSameValue⟩ := weight_projectors_core intervalGrading c
  refine ⟨C₀ + 2 * (firstConst + sameValueAt + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨firstConst + C + 4 + sameValueAt, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨auxiliaryData, hRest16⟩ := hRest16 d.ok.1
  obtain ⟨π, p1, p2⟩ := hSameValue d
  obtain ⟨s, j₀, e1, e2⟩ := exists_normalized_scaling2 (padicVal l) d.ty.1.mem.2.2.2.2.2
  have hSmulFixed : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have hHSmulMem := (wt L d.h 0).smul_mem s d.ty.1.isBounded_iff2.2.2.2.1
  have hXSmulMem := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 hSmulFixed hHSmulMem hXSmulMem
  obtain ⟨X, hX⟩ := exists_exp_oneParameter (ad_nilpotent_of_nonzero_weight d.ty.1.isBounded_iff2.2.1 hXSmulMem one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ integerLogHeight 1
  have hLPowNonneg : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, hRowLast⟩ := d.rowSchedule
  have K' : ∀ g ∈ ProductExpansionNormBounds L l, g ∈ vecStabilizer d.h' → g ∈ d.K' := fun g m f => ⟨m, mem_filtered_of_congruence_fixed (norm_nonneg _) m f⟩
  have hXMem : ∀ j : ℕ, X (j * l ^ (firstConst * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, hVSpec⟩ := exponent_mem_centralizers d (hX (j * l ^ (firstConst * β + C * β))).1 (by rw [mulVec_smul, hSmulFixed])
    have := hRest16 _ _ (C * β) (hX (j * l ^ (firstConst * β + C * β))).1 (mul_one ((l : ℝ) ^ (firstConst * β + C * β))⁻¹ ▸ bounded_smul2 (by
      rw [map_mul, ← zpow_natCast, padicVal_zpow, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (val_natCast_le_one3 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, mem_filtered_of_congruence_fixed (by positivity) this (hVSpec (Submodule.smul_mem _ _ hHSmulMem)).1⟩, mem_filtered_of_congruence_fixed (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have hIdempotent : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.main_of_bounds.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := mem_weightSpace_iff2.2 (by
    rw [mulVec_mulVec, ← idempotent_commute_ad, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, Int.cast_zero, zero_smul])
  have hShift : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [ad_smul, smul_mulVec, mulVec_mulVec, (d.ty.1.main_of_bounds.2.2 E hSmulFixed).1, ← mulVec_mulVec, ad_mul_vec_antisymm, mem_weightSpace_iff2.1 hXSmulMem, Int.cast_one, one_smul,
        mulVec_neg, hSmulFixed, smul_neg]
    rw [exp_mulVec_of_ad_sq_zero (hX s).1 (by rw [this, mulVec_neg, ad_mulVec_self, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (firstConst + C + 4 + sameValueAt) * β)), ∀ j' ∈ range (l ^ (a - (firstConst + C + 4 + sameValueAt) * β)), ∀ g : padicGL n l,
      g.1 * d.e = d.e → (X (j' * l ^ (firstConst * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (firstConst * β + C * β)) * t) ∈ ProductExpansionNormBounds L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (mul26 (mul26 hRowLast ((mem_width_iff (norm_nonneg _)).1 k).2.1 hLPowNonneg one_pos.le) ⟨hRowLast.2, hRowLast.1⟩ (by positivity) hLPowNonneg).1.mul_vec_eq_of_cm_fixed_torsion
      (be.mul_vec_eq_of_cm_fixed_torsion (hb d.x (by simp)) hLPowNonneg hLPowNonneg) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : padicGL n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [hShift, ← hSmulFixed, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, hShift,
      mulVec_sub, mulVec_smul, inv_torus_mulVec_weight d x0, inv_torus_mulVec_weight d hXSmulMem, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (bounded_mono242 (be.mul_vec_eq_of_cm_fixed_torsion (hb d.x (by simp)) hLPowNonneg hLPowNonneg) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact integerLogHeight _))).add (bounded_neg9 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), padicVal_zpow, padicVal_zpow, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact eq_of_padic_close (mem_range.1 m) (mem_range.1 m') (p := (firstConst + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : SquareMatrix n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → RationalPeriodMap (padicVal l) (l ^ (2 * a) * l ^ (sameValueAt * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine nu_sum_le _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from ext_of_mulVec2 fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact bounded_smul2 (x := π q i) (by rw [padicVal_zpow, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have hTtData := mem_stabilizers_of_centralizer d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (firstConst + C + 4 + sameValueAt) * β), ⟨⟨inf_le_left, fun g m => hLower8 d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨hLower8 d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, mem_filtered_of_congruence (by positivity)
      (width_mono2 (by positivity) (prime_pow_inv_anti (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : padicGL n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (mem_stabilizers_of_centralizer d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (firstConst * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨hXMem j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := mul26 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => inv_torus_mulVec_weight d⟩ hRowLast (by positivity) hLPowNonneg
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact LiftedCellExistence.isLinearApproach_mono2 this (pow_le_pow_of_le4 (by nlinarith only [Nat.zero_le ((firstConst + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, hDeSpec⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, hYMem⟩, y2, hYTwoSpec⟩ := hs g q
    rw [neg_neg] at hYMem
    change d.e *ᵥ y ∈ _ at hYMem
    have hEIdem : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.main_of_bounds.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (hLower8 d le_rfl (hRest16 _ _ β (auxiliaryData _ g t d.tt.1.1 hYTwoSpec) (by
      have : logT (padicVal l) (1 * (l ^ (sameValueAt * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine nu_sum_le _ (by positivity) fun q _ => ?_
        rw [inv_torus_mulVec_weight d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact bounded_smul2 (by rw [padicVal_zpow]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.mul_vec_eq_of_cm_fixed_torsion y2 (by positivity) (by positivity)) i
        · rw [← hEIdem, weightSup_induction (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, hRSpec⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.binaryValuation _ j q (r2 (hEIdem y)) (hRSpec j (mulVec_mem_weightSpace_of_intertwine (d.ty.1.main_of_bounds.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) hYMem]
          simp; positivity
      have := hRowLast.2.mul_vec_eq_of_cm_fixed_torsion this hLPowNonneg (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine bounded_mono242 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le4 (by nlinarith only [Nat.mul_le_mul_right β (by omega : firstConst + sameValueAt + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem hTtData.2) (exponent_mem_centralizers d hYTwoSpec (hEIdem y)).2.2.1) hTtData.2)
    simpa using this
  have := mul_mem this hDeSpec
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
