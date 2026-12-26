/- Reading edition
States that the core foundations together with the good-reduction height bound, the
finiteness statement, and the remaining imported hypotheses yield the imported general
case.
-/

import P.Varieties.F.FinitenessReductionRoadmap
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C ProjectiveVarieties2.K.GeneralPosition2

namespace ProjectiveVarieties2.L

theorem general_case_of_specialization_inputs : CoreFoundations → goodReductionHeightBound → BoundedComponentCount → F.GoodReductionAwayFromS → G.LocalRingInclusion → G.SurfaceLocalRingInclusion → G.CanonicalImpliesGeneral → G.BirationalRepresentativeSelection →
    GeneralCaseStatement.ImportedGeneralCase := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, hOffdiagBound⟩ hAbsSumLe am hSurfaceLocalRing ge selectByKey
  refine ⟨fun σ => f σ + g σ, ((o.addClosure _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces2.EffectiveCase2.logConductorSize S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * SmoothHypersurfaces2.EffectiveCase2.logConductorSize S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * SmoothHypersurfaces2.EffectiveCase2.logConductorSize S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have hIdealImp : ∀ I : Ideal (Poly2 N K), FieldCase2.ImportedIsGeneral n d I → FieldCase2.GoodOutside2 n S I → BirationalCase2.IsAdmissibleVariety n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, hAbsSumLe N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := hOffdiagBound _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.rigid_implies_general_and_sameModel am hSurfaceLocalRing ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := selectByKey N K {I | GeneralTypeCase2.ImportedIsRigid n d I ∧ FieldCase2.GoodOutside2 n S I} T fun I k => h I (hIdealImp I (gen I k.1) k.2)
  refine ⟨fun I i k => SizeBound2.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (hIdealImp I i k)), ⟨T, c', fun I i k => h I (hIdealImp I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end ProjectiveVarieties2.L
