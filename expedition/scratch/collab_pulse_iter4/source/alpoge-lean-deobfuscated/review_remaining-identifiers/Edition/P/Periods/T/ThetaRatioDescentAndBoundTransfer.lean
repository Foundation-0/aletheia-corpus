/- Reading edition
Finds a bounded number field extension over which automorphisms fixing a point preserve
theta ratios, then transfers a lower length bound to levels divisible by eight.
-/

import P.Periods.D.DenseCyclicThetaOrbitBounds
import P.Periods.T.ThetaAdditionFormulas
import P.Periods.T.ThetaOrbitHeightAndLengthBounds
import P.Periods.D.DensePointPolynomialVanishing
import P.Periods.G.GaloisActionOnThetaValues

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 diagonalEqualizer diagonalEqualizer.stepFiber FieldOfDefinitionBounds Matrix Module CategoryTheory

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ KernelTestBounds A e}

theorem exists_extension_fixing_theta_ratios (t : ExplicitRepresentation A Ω j) (principal : ∀ l, j (localShiftPoint l) = 0) (N₀ : N ≠ 0) (hNormOne10 : 8 ∣ N) :
    ∃ (L : ComplexSubfield) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → specMap2 (τ : ℂ →+* ℂ) ≫ (j a).schemeHom = (j a).schemeHom → ∀ b c,
        τ (thetaLevel N Ω (remaining_condition Ω a) c / thetaLevel N Ω (remaining_condition Ω a) b) = thetaLevel N Ω (remaining_condition Ω a) c / thetaLevel N Ω (remaining_condition Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A n₀
  obtain ⟨M, _, le, deg, fix⟩ := exists_torsion_field_degree_bound (DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)) fin
    (t.dim ▸ (Torsion5.geometric_divisibility_and_torsion _ A _ n₀).2.le) (GeometricPointStabilizers.exists_common_finite_support fin)
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, hLSpec, -⟩ := exists_root_of_unity_field (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← ex_int_mul]
      exact (congrArg ex (by norm_num)).trans (ex_two_mul_int 1)))
  refine ⟨L, ‹_›, le.trans le', hLSpec.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := exists_restriction_to_algebraic e hσ
  obtain ⟨d, hd⟩ := (galois_action_theta_conjugate (hσ := hσ) t principal N₀ hNormOne10 (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := exists_geometric_torsion_lift (torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl n₀ o
    exact ((FixingAutomorphisms.map_map_of_comp_eq2 rfl _ _ (comp_embedding_eq_of_fixes hσ) Q).trans (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (map_injective_of_field A e rfl (((CoordinateFamily.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (Hypotheses.CoordinateFamily.ext q)
  have d₀ : d ≠ 0 := fun o => (theta_level_projective_immersion t.sg (even_iff_two_dvd.2 (.trans (by decide) hNormOne10)) N₀).2
    (remaining_condition Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem LogHeightBoundedByThetaHeight.denseThetaOrbitBound_of_lower {d c D : ℕ} (hc : LogHeightBoundedByThetaHeight g N D c fun _ => True) (N₀ : N ≠ 0) (hNormOne10 : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : DenseThetaOrbitBound g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : IsNormalizedExponential (X := model5 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.exists_differential_equiv_rat
  let j : V (Fin g) →+ KernelTestBounds (model5 A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ remaining_condition Ω a) := by rw [← hR]; rfl
  have principal (l) : j (localShiftPoint l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_int_eq_fromCols_mulVec Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := exists_extension_fixing_theta_ratios (A := model5 A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_int_eq_fromCols_mulVec, ← hR] at q
    exact mem_lattice_iff_eq_integral_shift.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_eq_integral_shift.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ hNormOne10
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := theta_level_projective_immersion s (even_iff_two_dvd.2 (.trans (by decide) hNormOne10)) N₀
  have mor (n : ℕ) : (j (n • a)).schemeHom = specMap2 (e.comp (algebraMap K AlgNumbers)) ≫ (n • P).schemeHom := by
    rw [map_nsmul, hj]
    exact congrArg AbelianVarietyGalois.CoordinateFamily.schemeHom ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ trivialAbelianVariety N Ω (N • b) = κ • thetaLevel N Ω (remaining_condition Ω b) := ⟨_, PiIExponential.ex_ne_zero _, by
    rw [← s.shifted_eq_exp_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => theta_const_eq_translate s _ c⟩
  have rep (n : ℕ) : ∃ y, LatticeDescription (e.comp (algebraMap L AlgNumbers)) y (trivialAbelianVariety N Ω (n • N • a)) := by
    obtain ⟨κ, hKappaNe6, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (remaining_condition Ω (n • a)))
    choose _ y hy using fun c => Transcendence.K.mem_base_of_galois_fixed 1 (e.comp (algebraMap L AlgNumbers)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, PointMorphisms.specMap_comp, comp_embedding_eq_of_fixes fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero hKappaNe6 hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : DenseThetaOrbit g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← nsmul_inv_cast_smul N₀ b, q, eval_smul_of_isHomogeneous hQ, ← W.symm_apply_apply (remaining_condition Ω _)]
    refine mul_eq_zero_of_right _ (homogeneous_vanishing_of_dense_points (A := model5 A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L AlgNumbers)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (remaining_condition Ω (n • a))) (fun n => (congrArg CoordinateFamily.schemeHom (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, hKappaNe6, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, eval_smul_of_isHomogeneous hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hKappaNe6)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.exists_root_datum N₀ (.trans (by decide) hNormOne10), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.nonneg2)⟩

theorem exists_bound_of_lower_length_input : DenseThetaOrbitBoundOfMatrixHeight := fun hInput g N _ g₀ hN hNormOne10 =>
  ((conditional_theta_length_bounds g N _ g₀ hN (.trans (by decide) hNormOne10)).1 hInput).elim fun _ hc =>
    ⟨_, hc.denseThetaOrbitBound_of_lower (lt_of_lt_of_le (by unfold reductionConstant; positivity) hN).ne' hNormOne10 rfl⟩

end PeriodLatticeRealization
