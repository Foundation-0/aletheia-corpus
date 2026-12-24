/- Reading edition
Shows that when an arithmetic theta system fails to separate fibers at an even level, a
compatible projection exists whose factorial multiple represents every Galois-fixed class
by rational characteristics.
-/

import P.Periods.R.RationalizationSubgroupsOfThetaSections
import P.Periods.I.IteratedTorsionBoundSpecification
import P.Periods.T.ThetaVanishingSubgroupIndexBound

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Torsion5 Matrix

theorem ArithmeticThetaSystem.exists_projection_of_not_separates {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.VanishingOnFixedImpliesZero r) :
    ∃ p, X.CompatibleProjection p (relationSquareBound t).factorial ∧
      ∀ y ∈ X.fix_target_keys, ∃ a, (relationSquareBound t).factorial • y = (p a : RatCharSpace (Fin g)) := by
  unfold relationSquareBound
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.realVanishingSubgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.realVanishingSubgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.realVanishingSubgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := theta_vanishing_subgroup_near_rational g (2 * (r * k)) X.Ω H
    {G | IsWeightedAutomorphic _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.siegelProof
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.isSection2 hF).scale_transfer_props r₀).exists_halfShift_section X.siegelProof (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show relationDegree2 g (2 * (r * k)) ^ 2 ≤
      relationDegree2 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold relationDegree2
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (relationDegree2 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (relationDegree2 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.fixedRationalPoints) : a ∈ X.vanishingSubgroup2 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.vanishingSubgroup2 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.vanishingSubgroup2 (r ^ 2)) : ∃ l, (c : ℝ) • (withTensor a - e (withTensor a)) = (k : ℝ) • localShiftPoint l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.mem_real_vanishing_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, latticePoint_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_rat_linear_of_rat_on_lattice (e := e) fun l => by
    obtain ⟨a, ha⟩ := RationalLattice.exists_rational_preimage (isRat_latticePoint l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ha⟩)))
    rw [show withTensor (k • a) = k • withTensor a from map_nsmul ratToRealLinear k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.vanishingSubgroup2 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := RationalLattice.exists_rational_preimage (isRat_latticePoint l)
    convert X.exponent b (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, hb⟩) using 1
    refine RationalLattice.rational_to_real_injective ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul ratToRealLinear c _).trans (((congrArg _ (map_sub ratToRealLinear _ _)).trans hl).trans
      (map_nsmul ratToRealLinear k b).symm)
  replace range (a) : p a ∈ X.vanishingSubgroup2 (r ^ 2) := by
    rw [← X.mem_real_vanishing_iff, ← mem, hp, ← map_smul]
    exact range _
  have hSymTensor (a b : RatCharSpace (Fin g)) : sym (withTensor a) (withTensor b) = hyPolar a b := by simp [sym, hyPolar, withTensor, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => RationalLattice.rational_to_real_injective ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← hSymTensor, ← hSymTensor, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanish_on_rational_points X.siegelProof hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.action_mem_rationalization r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end PeriodLatticeRealization
