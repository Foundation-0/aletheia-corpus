/- Reading edition
Combines a linear change of coordinates normalizing generators with the integral model
height relation to prove bounded height relations controlled by the bad primes and
discriminant.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B IntermediateField Matrix
namespace ProjectiveVarieties2.C
theorem IteratedBounds2.isFunctionField_mulVec_of_move2 (o : CoreFoundations) {N : ℕ} {L R : Type} [Field L] [Field R] [Algebra L R] {J : Ideal (Poly2 N L)} {g : GL (Fin N) L} {x : Fin N → R}
    (h : BirationalCase2.IsHomogeneousGenericPoint (move g J) x) : BirationalCase2.IsHomogeneousGenericPoint J (g.val.map (algebraMap L R) *ᵥ x) := by
  refine ⟨fun f m q => ((o.move N L J g).2.1 f).symm.trans ((h.1 _ m ((o.subst N L f).2.2.1 _ m q)).trans ?_), top_le_iff.1 (h.2.ge.trans (adjoin_le_iff.2 ?_))⟩
  · rw [SmoothHypersurfaces2.subst, comp_aeval_apply]
    simp only [map_sum, map_mul, aeval_C, aeval_X]
    rfl
  have e : x = g⁻¹.val.map (algebraMap L R) *ᵥ g.val.map (algebraMap L R) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  generalize g.val.map (algebraMap L R) *ᵥ x = y at e
  rintro _ ⟨i, j, rfl⟩
  by_cases z : y = 0
  · rw [e, z, mulVec_zero, Pi.zero_apply, zero_div]
    exact zero_mem _
  obtain ⟨l, n⟩ := Function.ne_iff.1 z
  have m : ∀ i, x i / y l ∈ adjoin L {w | ∃ i j, w = y i / y j} := fun i => by
    rw [e, mulVec, dotProduct, Finset.sum_div]
    exact sum_mem fun k _ => mul_div_assoc _ (y k) (y l) ▸ mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin _ _ ⟨k, l, rfl⟩)
  exact div_div_div_cancel_right₀ n (x i) (x j) ▸ div_mem (m i) (m j)
theorem bounded_relation_with_support : CoreFoundations → IntegralModelHeightRelation → NormalizedIntegralGenerators → BoundedRelationWithSupport := by
  rintro o ⟨f, hf, ge⟩ ⟨g, hg, hGGe⟩
  have k := fun {f g} a b => (o.addClosure f g).2 a b
  refine ⟨fun σ => f (σ + g σ + g σ) * ((σ + σ) ^ (g σ + 1) + 1), (k (hf.comp (k (k .id hg).1 hg).1) (k (k (k .id .id).1 (k hg (.const 1)).1).2.2.1 (.const 1)).1).2.1,
    fun σ N n d K _ _ S sz I hI => ?_⟩
  obtain ⟨D, l, γ, t, G, t0, t1, e, m, gt, go⟩ := hGGe σ N n d K S I (by omega) hI
  have nz : ∀ w ∈ S, Ideal.absNorm w.asIdeal ≠ 0 := fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, a1, a2, a3, hRelationNeZero, hRelationVanishes, hRelationDegree, a7⟩ := ge (σ + g σ + g σ) N n D _ _ K G (by omega)
    (Nat.mul_pos t0 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 nz))) (e.symm ▸ m) gt go
  rw [e, (o.move N K I γ).2.2.2.2.2.1] at a2
  have c := Nat.le_mul_of_pos_right (f (σ + g σ + g σ)) (Nat.succ_pos ((σ + σ) ^ (g σ + 1)))
  refine ⟨L, R, _, ‹_›, _, _, _, _, u, χ, a1.trans c, IteratedBounds2.isFunctionField_mulVec_of_move2 o a2, a3, hRelationNeZero, hRelationVanishes, hRelationDegree.trans c, fun α => (a7 α).trans ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have b := o.heightBound19 (g σ) 0 (finrank ℚ K) 0 0 _ 0 r1 D1
  have s0 := Finset.sum_nonneg fun w (_ : w ∈ S) => Real.log_natCast_nonneg (Ideal.absNorm w.asIdeal)
  have p : ((2 * finrank ℚ K : ℝ)) ^ (g σ + 1) ≤ ((σ + σ : ℕ) : ℝ) ^ (g σ + 1) := by exact_mod_cast Nat.pow_le_pow_left (by omega) _
  have q := ((Real.log_le_log (Nat.cast_pos.2 t0) t1).trans (le_mul_of_one_le_left (Real.log_nonneg (D1.trans b.1)) (Nat.one_le_cast.2 r1))).trans
    (b.2.2.2.2.2.2.2.2.trans (mul_le_mul p (add_le_add_left (le_add_of_nonneg_right s0) _) (add_nonneg zero_le_one (Real.log_nonneg D1)) (by positivity)))
  rw [Nat.cast_mul (f _), mul_assoc, Nat.cast_mul, Nat.cast_prod, Real.log_mul (Nat.cast_ne_zero.2 t0.ne') (Finset.prod_ne_zero_iff.2 fun w m => Nat.cast_ne_zero.2 (nz w m)),
    Real.log_prod fun w m => Nat.cast_ne_zero.2 (nz w m), Nat.cast_succ, Nat.cast_pow, add_one_mul, SmoothHypersurfaces2.EffectiveCase2.logConductorSize]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
end ProjectiveVarieties2.C
